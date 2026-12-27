//! The only resource rule here is regrouping a separating product along
//! a proved singleton decomposition. Its parameters are universally bound:
//! no enumeration of the residual set occurs in replay.
use crate::predicate_logic::{
    LogicBudget, LogicError as E,
    sets::{Arena, Bindings, Checked, Fact, Object, Rule, Set, Step, Term},
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    Insert,
    Take,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Responsibility {
    Pool(Set),
    Own(Object),
}
/// Local introduction/elimination rules for the separating product.
/// Operands are consumed from the end of the current linear context.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Regroup {
    Pack(Set),
    Unpack,
    Join {
        formed: usize,
    },
    Split {
        formed: usize,
    },
    /// Replace Pool(right) by Pool(left) along a proved left = right.
    Rewrite {
        equality: usize,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    pub steps: Vec<Step>,
    pub linear: Vec<Regroup>,
    pub inputs: Vec<Responsibility>,
    pub outputs: Vec<Responsibility>,
    pub apart: usize,
    pub member: usize,
    pub subset: usize,
    pub count: usize,
    pub recovery: usize,
}

/// The statement, including its premise, is fixed separately from the
/// editable derivation. The element type and binder namespace never change.
#[derive(Debug)]
pub struct Law<T> {
    graph: Arena<T>,
    direction: Direction,
    premise: [Fact; 1],
    x: Object,
    one: Set,
    rest: Set,
    whole: Set,
    recovery: Fact,
}
impl<T> Law<T> {
    pub fn propose(
        element: T,
        direction: Direction,
        b: &mut LogicBudget,
    ) -> Result<(Self, Derivation), E> {
        let statement = Self::statement(element, direction, b)?;
        let candidate = statement.derive(b)?;
        Ok((statement, candidate))
    }

    fn statement(element: T, direction: Direction, b: &mut LogicBudget) -> Result<Self, E> {
        use Fact::*;
        let mut graph = Arena::new(element)?;
        let x = graph.input(0, b)?;
        let one = graph.intern(Term::Singleton(x), b)?;
        let parameter = graph.intern(Term::Variable(0), b)?;
        let (rest, whole, condition, recovery) = match direction {
            Direction::Insert => {
                let sum = graph.intern(Term::Union(parameter, one), b)?;
                let removed = graph.intern(Term::Without(sum, x), b)?;
                (
                    parameter,
                    sum,
                    Disjoint(parameter, one),
                    Equal(removed, parameter),
                )
            }
            Direction::Take => {
                let removed = graph.intern(Term::Without(parameter, x), b)?;
                let sum = graph.intern(Term::Union(removed, one), b)?;
                (
                    removed,
                    parameter,
                    Member(x, parameter),
                    Equal(sum, parameter),
                )
            }
        };
        Ok(Self {
            graph,
            direction,
            premise: [condition],
            x,
            one,
            rest,
            whole,
            recovery,
        })
    }

    fn derive(&self, b: &mut LogicBudget) -> Result<Derivation, E> {
        use Fact::*;
        use Responsibility::*;
        let (r, s, x, one) = (self.rest, self.whole, self.x, self.one);
        let Equal(inverse, _) = self.recovery else {
            return Err(E::InvalidNode);
        };
        let condition = self.premise();
        let mut steps = vec![];
        let mut push = |rule, fact, b: &mut LogicBudget| {
            b.charge(1)?;
            let i = steps.len();
            steps.push(Step { rule, fact });
            Ok::<_, E>(i)
        };
        let (apart, member, subset, count, recovery, linear) = match self.direction {
            Direction::Insert => {
                let apart = push(Rule::Given(0), condition, b)?;
                let union = push(Rule::Union { disjoint: apart }, Formed(s), b)?;
                let single = push(Rule::Singleton, Member(x, one), b)?;
                let right = push(Rule::Part { union }, Subset(one, s), b)?;
                let member = push(
                    Rule::Lift {
                        member: single,
                        subset: right,
                    },
                    Member(x, s),
                    b,
                )?;
                let subset = push(Rule::Part { union }, Subset(r, s), b)?;
                let count = push(
                    Rule::Count { union },
                    Cardinality {
                        total: s,
                        left: r,
                        right: one,
                    },
                    b,
                )?;
                let without = push(Rule::Without { member }, Formed(inverse), b)?;
                let recovery = push(Rule::Cancel { union, without }, self.recovery, b)?;
                (
                    apart,
                    member,
                    subset,
                    count,
                    recovery,
                    vec![Regroup::Pack(one), Regroup::Join { formed: union }],
                )
            }
            Direction::Take => {
                let sum = inverse;
                let member = push(Rule::Given(0), condition, b)?;
                let without = push(Rule::Without { member }, Formed(r), b)?;
                let apart = push(Rule::Remainder { without }, Disjoint(r, one), b)?;
                let subset = push(Rule::Remainder { without }, Subset(r, s), b)?;
                let union = push(Rule::Union { disjoint: apart }, Formed(sum), b)?;
                let recovery = push(Rule::Recompose { union, without }, Equal(sum, s), b)?;
                let size = push(
                    Rule::Count { union },
                    Cardinality {
                        total: sum,
                        left: r,
                        right: one,
                    },
                    b,
                )?;
                let count = push(
                    Rule::SubstituteCount {
                        equality: recovery,
                        count: size,
                    },
                    Cardinality {
                        total: s,
                        left: r,
                        right: one,
                    },
                    b,
                )?;
                (
                    apart,
                    member,
                    subset,
                    count,
                    recovery,
                    vec![
                        Regroup::Rewrite { equality: recovery },
                        Regroup::Split { formed: union },
                        Regroup::Unpack,
                    ],
                )
            }
        };
        b.charge(linear.len())?;
        let (mut inputs, mut outputs) = (vec![Pool(r), Own(x)], vec![Pool(s)]);
        if self.direction == Direction::Take {
            std::mem::swap(&mut inputs, &mut outputs)
        }
        Ok(Derivation {
            steps,
            linear,
            inputs,
            outputs,
            apart,
            member,
            subset,
            count,
            recovery,
        })
    }
    pub fn premise(&self) -> Fact {
        self.premise[0]
    }
    pub fn element(&self) -> &T {
        self.graph.element()
    }
    pub fn replay<'a>(
        &'a self,
        d: &'a Derivation,
        b: &mut LogicBudget,
    ) -> Result<Theorem<'a, T>, E> {
        use Fact::*;
        use Responsibility::*;
        b.charge(d.inputs.len())?;
        b.charge(d.outputs.len())?;
        let (open, closed) = match self.direction {
            Direction::Insert => (&d.inputs, &d.outputs),
            Direction::Take => (&d.outputs, &d.inputs),
        };
        // Linear context: the independent owner must be present exactly
        // once, and neither a set nor a membership fact can stand for it.
        if open.as_slice() != [Pool(self.rest), Own(self.x)]
            || closed.as_slice() != [Pool(self.whole)]
        {
            return Err(E::MissingWitness);
        }
        let pure = self.graph.replay(&self.premise, &d.steps, b)?;
        for (at, required) in [
            (d.apart, Disjoint(self.rest, self.one)),
            (d.member, Member(self.x, self.whole)),
            (d.subset, Subset(self.rest, self.whole)),
            (
                d.count,
                Cardinality {
                    total: self.whole,
                    left: self.rest,
                    right: self.one,
                },
            ),
            (d.recovery, self.recovery),
        ] {
            b.charge(1)?;
            if pure.fact(at)? != required {
                return Err(E::Unproved);
            }
        }
        let mut context = d.inputs.clone();
        for &op in &d.linear {
            b.charge(1)?;
            op.apply(&self.graph, &pure, &mut context)?;
        }
        if context != d.outputs {
            return Err(E::MissingWitness);
        }
        Ok(Theorem { law: self, pure })
    }
}

impl Regroup {
    fn apply<T>(
        self,
        graph: &Arena<T>,
        proof: &Checked<'_, T>,
        context: &mut Vec<Responsibility>,
    ) -> Result<(), E> {
        use Responsibility::*;
        let top = context.pop().ok_or(E::MissingWitness)?;
        match self {
            Self::Pack(s) => {
                let Term::Singleton(x) = graph.term(s)? else {
                    return Err(E::TypeMismatch);
                };
                if top != Own(x) {
                    return Err(E::MissingWitness);
                }
                context.push(Pool(s));
            }
            Self::Unpack => {
                let Pool(s) = top else {
                    return Err(E::MissingWitness);
                };
                let Term::Singleton(x) = graph.term(s)? else {
                    return Err(E::TypeMismatch);
                };
                context.push(Own(x));
            }
            Self::Join { formed } | Self::Split { formed } => {
                let Fact::Formed(s) = proof.fact(formed)? else {
                    return Err(E::Unproved);
                };
                let Term::Union(l, r) = graph.term(s)? else {
                    return Err(E::TypeMismatch);
                };
                if matches!(self, Self::Join { .. }) {
                    if top != Pool(r) || context.pop() != Some(Pool(l)) {
                        return Err(E::MissingWitness);
                    }
                    context.push(Pool(s));
                } else {
                    if top != Pool(s) {
                        return Err(E::MissingWitness);
                    }
                    context.extend([Pool(l), Pool(r)]);
                }
            }
            Self::Rewrite { equality } => {
                let Fact::Equal(l, r) = proof.fact(equality)? else {
                    return Err(E::Unproved);
                };
                if top != Pool(r) {
                    return Err(E::MissingWitness);
                }
                context.push(Pool(l));
            }
        }
        Ok(())
    }
}

/// A pure, conditional result. Only the partition adapter can match the
/// linear premises to current SSA tokens. No API accepts a theorem as one.
#[derive(Debug)]
pub struct Theorem<'a, T> {
    law: &'a Law<T>,
    pure: Checked<'a, T>,
}
impl<T> Theorem<'_, T> {
    /// Check both endpoints of a finite instance, not just their sizes.
    pub fn compare<V: Copy + Ord>(
        &self,
        rest: &BTreeSet<V>,
        x: V,
        whole: &BTreeSet<V>,
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        let l = self.law;
        let (var, values) = match l.direction {
            Direction::Insert => (l.rest, rest),
            Direction::Take => (l.whole, whole),
        };
        b.charge(values.len())?;
        let bindings = Bindings {
            objects: [(l.x, x)].into(),
            variables: [(var, values.clone())].into(),
        };
        let model = self.pure.instantiate(&bindings, b)?;
        b.charge(rest.len())?;
        b.charge(whole.len())?;
        if model.value(l.rest)? != rest || model.value(l.whole)? != whole {
            return Err(E::Unproved);
        }
        Ok(())
    }
}
