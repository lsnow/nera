//! Associativity is proved on arbitrary lists. Only then may a client erase
//! parentheses around opaque words. Order and multiplicity are never erased.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Path {
    First,
    Second,
    Tail,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variable {
    X,
    Y,
    Z,
    Tail,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Nil,
    Cons,
    /// `(x ++ y) ++ z = x ++ (y ++ z)` on the current strict child.
    Induct([Variable; 3]),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub side: Side,
    pub at: Vec<Path>,
    pub rule: Rule,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proof {
    pub base: Vec<Rewrite>,
    pub step: Vec<Rewrite>,
}

// Internal expressions only: the external proof cannot provide its own goal,
// constructor, equality, or recursive call. The sole head is an arbitrary h.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Expr {
    Nil,
    Var(Variable),
    Cons(Box<Self>),
    Append(Box<Self>, Box<Self>),
}
fn plus(a: Expr, b: Expr) -> Expr {
    Expr::Append(Box::new(a), Box::new(b))
}
fn equation([x, y, z]: [Expr; 3]) -> [Expr; 2] {
    [
        plus(plus(x.clone(), y.clone()), z.clone()),
        plus(x, plus(y, z)),
    ]
}

/// Only checked derivations can supply the law. No user-supplied axiom.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Associative(());
impl Associative {
    /// Eliminate a previously proved equation at three arbitrary sequence
    /// binders. No assumptions, no finite instantiation or proof generator.
    pub(crate) fn from_prefix(
        prefix: &crate::predicate_logic::lemmas::Prefix<'_>,
        application: &crate::predicate_logic::lemmas::Apply,
        b: &mut LogicBudget,
    ) -> Result<Self, E> {
        use crate::predicate_logic::lemmas::{
            Conclusion,
            Op::{Append, Var},
            Sort,
        };
        let claim = prefix.unconditional(application, &[Sort::Seq; 3], b)?;
        if claim
            != Conclusion::Equal([
                vec![Var(0), Var(1), Append, Var(2), Append],
                vec![Var(0), Var(1), Var(2), Append, Append],
            ])
        {
            return Err(E::Unproved);
        }
        Ok(Self(()))
    }
}
impl Proof {
    pub fn propose() -> Self {
        use Rule::*;
        use Side::*;
        let rewrite = |side, at, rule| Rewrite { side, at, rule };
        Self {
            base: vec![
                rewrite(Left, vec![Path::First], Nil),
                rewrite(Right, vec![], Nil),
            ],
            step: vec![
                rewrite(Left, vec![Path::First], Cons),
                rewrite(Left, vec![], Cons),
                rewrite(
                    Left,
                    vec![Path::Tail],
                    Induct([Variable::Tail, Variable::Y, Variable::Z]),
                ),
                rewrite(Right, vec![], Cons),
            ],
        }
    }
    pub fn replay(&self, b: &mut LogicBudget) -> Result<Associative, E> {
        use Expr::*;
        use Variable::{Tail, Y, Z};
        for (step, steps) in [(false, &self.base), (true, &self.step)] {
            b.charge(1)?;
            let x = if step { Cons(Box::new(Var(Tail))) } else { Nil };
            let mut goal = equation([x, Var(Y), Var(Z)]);
            for rewrite in steps {
                b.charge(1 + rewrite.at.len())?;
                let mut focus = &mut goal[usize::from(rewrite.side == Side::Right)];
                for edge in &rewrite.at {
                    focus = match (edge, focus) {
                        (Path::First, Append(l, _)) => l,
                        (Path::Second, Append(_, r)) => r,
                        (Path::Tail, Cons(t)) => t,
                        _ => return Err(E::InvalidNode),
                    };
                }
                *focus = match (rewrite.rule, &*focus) {
                    (Rule::Nil, Append(l, r)) if **l == Nil => *r.clone(),
                    (Rule::Cons, Append(l, r)) => {
                        let Cons(t) = l.as_ref() else {
                            return Err(E::Unproved);
                        };
                        Cons(Box::new(Append(t.clone(), r.clone())))
                    }
                    (Rule::Induct(args), term) if step && args == [Tail, Y, Z] => {
                        let [before, after] = equation(args.map(Var));
                        if *term != before {
                            return Err(E::Unproved);
                        }
                        after
                    }
                    _ => return Err(E::Unproved),
                };
            }
            if goal[0] != goal[1] {
                return Err(E::Unproved);
            }
        }
        Ok(Associative(()))
    }
}

/// One identity vs a whole (possibly empty) sequence variable. Symbolic
/// inequality is NOT evidence of inequality after substitution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Piece<T> {
    One(T),
    Many(T),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Seq<T>(Vec<Piece<T>>);
impl<T: Copy> Seq<T> {
    pub fn empty() -> Self {
        Self(Vec::new())
    }
    pub fn piece(p: Piece<T>) -> Self {
        Self(vec![p])
    }
    pub fn pieces(&self) -> &[Piece<T>] {
        &self.0
    }
    /// Right-associated normal form. A right word is appended past the
    /// left word's parentheses using the universal theorem, not commutation.
    pub fn concat(&self, rhs: &Self, _law: Associative, b: &mut LogicBudget) -> Result<Self, E> {
        let size = self.0.len() + rhs.0.len();
        b.charge(size + 1)?;
        if size > MAX_EXPRESSION_NODES {
            return Err(E::Budget);
        }
        let mut out = Vec::with_capacity(size);
        out.extend_from_slice(&self.0);
        out.extend_from_slice(&rhs.0);
        Ok(Self(out))
    }
}

/// `units + sum(length(t) for t in spans)` retains all occurrences, even
/// when the same symbolic word is used twice. No machine-size assumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Length<T> {
    pub units: Nat,
    pub spans: Vec<T>,
}
impl<T: Ord> Length<T> {
    pub fn evaluate(&self, lengths: &BTreeMap<T, Nat>, b: &mut LogicBudget) -> Result<Nat, E> {
        self.spans.iter().try_fold(self.units, |n, t| {
            n.apply(Operation::Add, *lengths.get(t).ok_or(E::Unbound)?, b)
        })
    }
}
impl<T: Copy + Eq> Seq<T> {
    pub fn length(&self, b: &mut LogicBudget) -> Result<Length<T>, E> {
        b.charge(self.0.len() + 1)?;
        let spans: Vec<_> = self
            .0
            .iter()
            .filter_map(|p| match p {
                Piece::Many(t) => Some(*t),
                _ => None,
            })
            .collect();
        Ok(Length {
            units: Nat((self.0.len() - spans.len()) as u128),
            spans,
        })
    }
    /// A positive singleton occurrence proves membership for every
    /// substitution. Failure says nothing about aliases or opaque spans.
    pub fn occurrence(&self, index: usize, x: T, b: &mut LogicBudget) -> Result<(), E> {
        b.charge(1)?;
        if self.0.get(index) != Some(&Piece::One(x)) {
            return Err(E::MissingWitness);
        }
        Ok(())
    }
}

/// A pure one-hole word equation. The claimed old middle must fit the
/// *original* word exactly; the same two sides surround its replacement.
/// Unlike a resource context, this cannot discharge an ownership duty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Context<T> {
    pub left: Seq<T>,
    pub right: Seq<T>,
}
impl<T: Copy + Eq> Context<T> {
    pub fn replace(
        &self,
        original: &Seq<T>,
        old: &Seq<T>,
        new: &Seq<T>,
        law: Associative,
        b: &mut LogicBudget,
    ) -> Result<Seq<T>, E> {
        let before = self.left.concat(old, law, b)?.concat(&self.right, law, b)?;
        if &before != original {
            return Err(E::Unproved);
        }
        self.left.concat(&new.concat(&self.right, law, b)?, law, b)
    }
}

/// Finite interpretation is separate from the universal derivation. All
/// occurrences of a binder use the same input; missing is not empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Value<V>(Vec<V>);
impl<T: Ord> Seq<T> {
    pub fn instantiate<V: Copy>(
        &self,
        objects: &BTreeMap<T, V>,
        words: &BTreeMap<T, Vec<V>>,
        b: &mut LogicBudget,
    ) -> Result<Value<V>, E> {
        b.charge(self.0.len() + 1)?;
        let mut out = vec![];
        for piece in &self.0 {
            match piece {
                Piece::One(x) => out.push(*objects.get(x).ok_or(E::Unbound)?),
                Piece::Many(w) => {
                    let elements = words.get(w).ok_or(E::Unbound)?;
                    b.charge(elements.len())?;
                    out.extend_from_slice(elements);
                }
            }
        }
        Ok(Value(out))
    }
}
impl<V: Ord + Copy> Value<V> {
    pub fn elements(&self) -> &[V] {
        &self.0
    }
    pub fn length(&self) -> Nat {
        Nat(self.0.len() as u128)
    }
    pub fn member(&self, x: V, b: &mut LogicBudget) -> Result<bool, E> {
        b.charge(self.0.len())?;
        Ok(self.0.contains(&x))
    }
    pub fn identities(&self, b: &mut LogicBudget) -> Result<BTreeSet<V>, E> {
        b.charge(self.0.len())?;
        let ids = self.0.iter().copied().collect::<BTreeSet<_>>();
        if ids.len() != self.0.len() {
            return Err(E::DuplicateName);
        }
        Ok(ids)
    }
}
