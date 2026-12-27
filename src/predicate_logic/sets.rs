//! Finite sets of objects of one nominal type. A checked derivation is a
//! *conditional* pure statement, not a permission or an allocation oracle.
//! Compound terms denote partial operations: a disjoint union or removal
//! cannot be used until its own formation premise has been checked.
use super::{BTreeMap, BTreeSet, LogicBudget, LogicError as E, MAX_EXPRESSION_NODES};
use std::sync::Mutex;
mod model;
pub use model::{Bindings, Model};
#[cfg(test)]
mod tests;

/// Ephemeral namespace only, never stored in a summary or used as a proof
/// of inequality of object values. Two arenas cannot exchange witnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Scope(u64);
impl Scope {
    pub(crate) fn new() -> Result<Self, E> {
        static NEXT: Mutex<u64> = Mutex::new(0);
        let mut next = NEXT.lock().map_err(|_| E::Overflow)?;
        *next = next.checked_add(1).ok_or(E::Overflow)?;
        Ok(Self(*next))
    }
}

/// A universally bound input variable. Different names can alias.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Object(Scope, u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Set(Scope, usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Empty,
    Variable(u32),
    Singleton(Object),
    Union(Set, Set),
    Without(Set, Object),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fact {
    Formed(Set),
    Member(Object, Set),
    Disjoint(Set, Set),
    Subset(Set, Set),
    Equal(Set, Set),
    /// Mathematical cardinalities: |total| = |left| + |right|.
    Cardinality {
        total: Set,
        left: Set,
        right: Set,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// Index into the caller's premise list, not an axiom.
    Given(usize),
    Empty,
    Singleton,
    Union {
        disjoint: usize,
    },
    Part {
        union: usize,
    },
    Lift {
        member: usize,
        subset: usize,
    },
    Without {
        member: usize,
    },
    Remainder {
        without: usize,
    },
    Recompose {
        union: usize,
        without: usize,
    },
    Cancel {
        union: usize,
        without: usize,
    },
    Count {
        union: usize,
    },
    SubstituteCount {
        equality: usize,
        count: usize,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub rule: Rule,
    pub fact: Fact,
}

/// Interned in construction order. Children must be older nodes of this
/// same arena. There is no normalization that can discard a duplicate leaf.
#[derive(Debug)]
pub struct Arena<T> {
    scope: Scope,
    element: T,
    objects: BTreeSet<Object>,
    nodes: Vec<Term>,
    index: BTreeMap<Term, Set>,
}
impl<T> Arena<T> {
    pub fn new(element: T) -> Result<Self, E> {
        Ok(Self {
            scope: Scope::new()?,
            element,
            objects: BTreeSet::new(),
            nodes: vec![],
            index: BTreeMap::new(),
        })
    }
    pub fn element(&self) -> &T {
        &self.element
    }
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }
    pub fn input(&mut self, name: u32, b: &mut LogicBudget) -> Result<Object, E> {
        b.charge(1)?;
        let x = Object(self.scope, name);
        if !self.objects.contains(&x)
            && self.objects.len() + self.nodes.len() >= MAX_EXPRESSION_NODES
        {
            return Err(E::Budget);
        }
        self.objects.insert(x);
        Ok(x)
    }
    pub(super) fn object(&self, x: Object) -> Result<(), E> {
        if self.objects.contains(&x) {
            Ok(())
        } else {
            Err(E::StaleInstance)
        }
    }
    pub fn term(&self, s: Set) -> Result<Term, E> {
        if self.scope != s.0 {
            return Err(E::StaleInstance);
        }
        self.nodes.get(s.1).copied().ok_or(E::InvalidNode)
    }
    pub fn intern(&mut self, t: Term, b: &mut LogicBudget) -> Result<Set, E> {
        b.charge(1)?;
        if let Some(&s) = self.index.get(&t) {
            return Ok(s);
        }
        match t {
            Term::Empty | Term::Variable(_) => {}
            Term::Singleton(x) => self.object(x)?,
            Term::Union(l, r) => {
                self.term(l)?;
                self.term(r)?;
            }
            Term::Without(s, x) => {
                self.term(s)?;
                self.object(x)?;
            }
        }
        if self.objects.len() + self.nodes.len() >= MAX_EXPRESSION_NODES {
            return Err(E::Budget);
        }
        let s = Set(self.scope, self.nodes.len());
        self.nodes.push(t);
        self.index.insert(t, s);
        Ok(s)
    }
    fn defined(&self, s: Set, formed: &BTreeSet<Set>) -> Result<(), E> {
        match self.term(s)? {
            Term::Union(..) | Term::Without(..) if !formed.contains(&s) => Err(E::Unproved),
            _ => Ok(()),
        }
    }
    fn operands(&self, f: Fact, formed: &BTreeSet<Set>) -> Result<(), E> {
        let check = |s| self.defined(s, formed);
        match f {
            Fact::Formed(s) => {
                self.term(s)?;
                Ok(())
            }
            Fact::Member(x, s) => {
                self.object(x)?;
                check(s)
            }
            Fact::Disjoint(l, r) | Fact::Equal(l, r) | Fact::Subset(l, r) => {
                check(l)?;
                check(r)
            }
            Fact::Cardinality { total, left, right } => {
                check(total)?;
                check(left)?;
                check(right)
            }
        }
    }

    /// Reconstruct the conclusions from earlier evidence. A later step,
    /// including one with the same conclusion, cannot justify a premise.
    pub fn replay<'a>(
        &'a self,
        premises: &'a [Fact],
        steps: &'a [Step],
        b: &mut LogicBudget,
    ) -> Result<Checked<'a, T>, E> {
        b.charge(premises.len())?;
        let mut formed = BTreeSet::new();
        for &p in premises {
            self.operands(p, &formed)?;
            match p {
                Fact::Member(_, s) if self.term(s)? != Term::Empty => {}
                Fact::Disjoint(l, r) if l != r || !matches!(self.term(l)?, Term::Singleton(_)) => {}
                _ => return Err(E::Unproved),
            }
        }
        for (i, &step) in steps.iter().enumerate() {
            b.charge(1)?;
            self.operands(step.fact, &formed)?;
            if !self.valid(premises, &steps[..i], step)? {
                return Err(E::Unproved);
            }
            if let Fact::Formed(s) = step.fact {
                formed.insert(s);
            }
        }
        Ok(Checked {
            arena: self,
            premises,
            steps,
        })
    }
    fn valid(&self, premises: &[Fact], earlier: &[Step], step: Step) -> Result<bool, E> {
        use Fact::*;
        let at = |n: usize| earlier.get(n).map(|s| s.fact).ok_or(E::InvalidNode);
        let formed = |n| match at(n)? {
            Formed(s) => Ok(s),
            _ => Err(E::Unproved),
        };
        let parts = |n| match self.term(formed(n)?)? {
            Term::Union(l, r) => Ok((l, r)),
            _ => Err(E::Unproved),
        };
        let removed = |n| match self.term(formed(n)?)? {
            Term::Without(s, x) => Ok((s, x)),
            _ => Err(E::Unproved),
        };
        Ok(match (step.rule, step.fact) {
            (Rule::Given(n), f) => premises.get(n) == Some(&f),
            (Rule::Empty, Disjoint(l, r)) => {
                self.term(l)? == Term::Empty || self.term(r)? == Term::Empty
            }
            (Rule::Empty, Subset(l, _)) => self.term(l)? == Term::Empty,
            (Rule::Singleton, Member(x, s)) => self.term(s)? == Term::Singleton(x),
            (Rule::Union { disjoint }, Formed(s)) => {
                matches!(self.term(s)?, Term::Union(l, r) if at(disjoint)? == Disjoint(l, r))
            }
            (Rule::Part { union }, Subset(part, s)) => {
                let (l, r) = parts(union)?;
                s == formed(union)? && (part == l || part == r)
            }
            (Rule::Lift { member, subset }, Member(x, s)) => {
                matches!(at(member)?, Member(y, t) if x == y && at(subset)? == Subset(t, s))
            }
            (Rule::Without { member }, Formed(d)) => {
                matches!(self.term(d)?, Term::Without(s, x) if at(member)? == Member(x, s))
            }
            (Rule::Remainder { without }, Disjoint(d, one)) => {
                let (_, x) = removed(without)?;
                formed(without)? == d && self.term(one)? == Term::Singleton(x)
            }
            (Rule::Remainder { without }, Subset(d, s)) => {
                formed(without)? == d && removed(without)?.0 == s
            }
            (Rule::Recompose { union, without }, Equal(sum, whole)) => {
                let (s, x) = removed(without)?;
                let (l, r) = parts(union)?;
                sum == formed(union)?
                    && whole == s
                    && l == formed(without)?
                    && self.term(r)? == Term::Singleton(x)
            }
            (Rule::Cancel { union, without }, Equal(d, rest)) => {
                let (s, x) = removed(without)?;
                let (l, r) = parts(union)?;
                s == formed(union)?
                    && d == formed(without)?
                    && rest == l
                    && self.term(r)? == Term::Singleton(x)
            }
            (Rule::Count { union }, Cardinality { total, left, right }) => {
                total == formed(union)? && (left, right) == parts(union)?
            }
            (Rule::SubstituteCount { equality, count }, Cardinality { total, left, right }) => {
                matches!(at(equality)?, Equal(s, t) if total == t && at(count)? == Cardinality { total: s, left, right })
            }
            _ => false,
        })
    }
}

#[derive(Debug)]
pub struct Checked<'a, T> {
    arena: &'a Arena<T>,
    premises: &'a [Fact],
    steps: &'a [Step],
}
impl<T> Checked<'_, T> {
    pub fn fact(&self, index: usize) -> Result<Fact, E> {
        self.steps.get(index).map(|s| s.fact).ok_or(E::InvalidNode)
    }
}
