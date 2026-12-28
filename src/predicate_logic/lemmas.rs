//! First-order lemma interfaces. Substitution never traverses an unbounded
//! term or captures a constructor-local witness. No program state lives here.
use super::{LogicBudget, LogicError as E, MAX_EXPRESSION_NODES};
mod equations;
/// The checked prefix cannot be constructed from a list of statements alone.
/// Spatial entries are opaque here: `Use` can import only an equation.
pub(crate) struct Prefix<'a> {
    library: &'a [Statement],
    checked: usize,
}
impl<'a> Prefix<'a> {
    pub(crate) fn new(library: &'a [Statement]) -> Self {
        Self {
            library,
            checked: 0,
        }
    }
    pub(crate) fn advance(&mut self, proof: Option<&Proof>, b: &mut LogicBudget) -> Result<(), E> {
        let d = self.library.get(self.checked).ok_or(E::InvalidNode)?;
        match (&d.conclusion, proof) {
            (Conclusion::Equal(_), Some(p)) => {
                d.validate(b)?;
                equations::check_equation(&self.library[..self.checked], d, p, b)?;
            }
            (Conclusion::Product { .. }, None) => (),
            _ => return Err(E::TypeMismatch),
        }
        self.checked += 1;
        Ok(())
    }
    pub(super) fn unconditional(
        &self,
        a: &Apply,
        env: &[Sort],
        b: &mut LogicBudget,
    ) -> Result<Conclusion, E> {
        a.bind(&self.library[..self.checked], env, &[], b)
    }
}
pub use equations::{Proof, Rewrite, Rule};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Object,
    Set,
    Key,
    Value,
    Map,
    Option,
    Seq,
    Tree,
    Word,
    Nat,
    Address(u32),
}

/// Postfix model terms. A variable indexes a *typed* environment. Constructor
/// locals are appended only while replaying the corresponding branch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Var(usize),
    Nil,
    Cons,
    Append,
    Tip,
    Fork,
    Mirror,
    Insert,
    Remove,
    Put,
    Read,
    SomeValue,
    Add,
    Lift,
    WordAdd,
}
pub type Expr = Vec<Op>;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Guard {
    Member(usize, usize),
    Apart(usize, usize),
    Different(usize, usize),
    Fits(usize, usize),
    Outside {
        root: usize,
        end: usize,
        address: usize,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Package {
    pub root: usize,
    pub end: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Conclusion {
    Equal([Expr; 2]),
    Product {
        consume: Vec<Package>,
        produce: Vec<Package>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    pub parameters: Vec<Sort>,
    pub requires: Vec<Guard>,
    pub conclusion: Conclusion,
}
/// An index into a previously checked prefix. `evidence` addresses the
/// caller's established hypotheses, never the proposed conclusions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Apply {
    pub lemma: usize,
    pub arguments: Vec<usize>,
    pub evidence: Vec<usize>,
}

impl Op {
    fn signature(self, env: &[Sort]) -> Result<(&'static [Sort], Sort), E> {
        use Op::*;
        use Sort::*;
        Ok(match self {
            Var(i) => (&[], *env.get(i).ok_or(E::Unbound)?),
            Nil => (&[], Seq),
            Cons => (&[Object, Seq], Seq),
            Append => (&[Seq, Seq], Seq),
            Tip => (&[], Tree),
            Fork => (&[Object, Tree, Tree], Tree),
            Mirror => (&[Tree], Tree),
            Insert | Remove => (&[Set, Object], Set),
            Put => (&[Map, Key, Value], Map),
            Read => (&[Map, Key], Option),
            SomeValue => (&[Value], Option),
            Add => (&[Nat, Nat], Nat),
            Lift => (&[Word], Nat),
            WordAdd => (&[Word, Word], Word),
        })
    }
}
pub(crate) fn sort(expr: &[Op], env: &[Sort], b: &mut LogicBudget) -> Result<Sort, E> {
    b.charge(expr.len())?;
    if expr.len() > MAX_EXPRESSION_NODES {
        return Err(E::Budget);
    }
    let mut stack = Vec::new();
    for op in expr {
        let (args, ty) = op.signature(env)?;
        if !stack.ends_with(args) {
            return Err(E::TypeMismatch);
        }
        stack.truncate(stack.len() - args.len());
        stack.push(ty);
    }
    match stack.as_slice() {
        [ty] => Ok(*ty),
        _ => Err(E::InvalidNode),
    }
}
impl Guard {
    pub(crate) fn rename(self, f: impl Fn(usize) -> Result<usize, E>) -> Result<Self, E> {
        use Guard::*;
        Ok(match self {
            Member(x, y) => Member(f(x)?, f(y)?),
            Apart(x, y) => Apart(f(x)?, f(y)?),
            Different(x, y) => Different(f(x)?, f(y)?),
            Fits(x, y) => Fits(f(x)?, f(y)?),
            Outside { root, end, address } => Outside {
                root: f(root)?,
                end: f(end)?,
                address: f(address)?,
            },
        })
    }
    fn valid(self, env: &[Sort]) -> bool {
        use Guard::*;
        use Sort::*;
        let pair = |x: usize, y: usize, a, c| env.get(x) == Some(&a) && env.get(y) == Some(&c);
        match self {
            Member(x, y) | Apart(x, y) => pair(x, y, Object, Set),
            Different(x, y) => x != y && pair(x, y, Key, Key),
            Fits(x, y) => pair(x, y, Word, Word),
            Outside { root, end, address } => {
                matches!(env.get(root), Some(Address(_)))
                    && env.get(root) == env.get(end)
                    && env.get(root) == env.get(address)
            }
        }
    }
}
// These operations are partial, even on the two sides of a reflexive
// equation. A singleton insertion supplies membership for its own inverse;
// removal supplies disjointness. No other nesting in the first profile.
fn formation(expr: &[Op], guards: &[Guard]) -> Result<(), E> {
    use Op::*;
    let guard = match expr {
        [Var(_)] => return Ok(()),
        [Var(s), Var(x), Insert] => Guard::Apart(*x, *s),
        [Var(s), Var(x), Remove] => Guard::Member(*x, *s),
        [Var(s), Var(x), Insert, Var(y), Remove] if x == y => Guard::Apart(*x, *s),
        [Var(s), Var(x), Remove, Var(y), Insert] if x == y => Guard::Member(*x, *s),
        _ => return Err(E::Unproved),
    };
    if !guards.contains(&guard) {
        return Err(E::MissingWitness);
    }
    Ok(())
}
impl Statement {
    pub fn validate(&self, b: &mut LogicBudget) -> Result<(), E> {
        b.charge(1 + self.parameters.len() + self.requires.len())?;
        if self.parameters.len() > super::MAX_LOGIC_PARAMETERS
            || self.requires.iter().any(|h| !h.valid(&self.parameters))
        {
            return Err(E::TypeMismatch);
        }
        match &self.conclusion {
            Conclusion::Equal([l, r]) => {
                let ty = sort(l, &self.parameters, b)?;
                if ty != sort(r, &self.parameters, b)? {
                    return Err(E::TypeMismatch);
                }
                if ty == Sort::Set {
                    formation(l, &self.requires)?;
                    formation(r, &self.requires)?;
                }
            }
            Conclusion::Product { consume, produce } => {
                b.charge(consume.len() + produce.len())?;
                for p in consume.iter().chain(produce) {
                    let ty = self.parameters.get(p.root);
                    if !matches!(ty, Some(Sort::Address(_))) || ty != self.parameters.get(p.end) {
                        return Err(E::TypeMismatch);
                    }
                }
            }
        }
        Ok(())
    }
}
impl Apply {
    /// Substitution is deliberately first order. The verifier supplies the
    /// checked prefix, actual environment and the source of each guard.
    pub(crate) fn bind(
        &self,
        prefix: &[Statement],
        env: &[Sort],
        facts: &[Guard],
        b: &mut LogicBudget,
    ) -> Result<Conclusion, E> {
        b.charge(1 + self.arguments.len() + self.evidence.len())?;
        let d = prefix.get(self.lemma).ok_or(E::InvalidNode)?;
        if self.arguments.len() != d.parameters.len()
            || self
                .arguments
                .iter()
                .zip(&d.parameters)
                .any(|(&a, t)| env.get(a) != Some(t))
        {
            return Err(E::TypeMismatch);
        }
        if self.evidence.len() != d.requires.len() {
            return Err(E::MissingWitness);
        }
        let get = |i: usize| self.arguments.get(i).copied().ok_or(E::Unbound);
        for (h, &n) in d.requires.iter().zip(&self.evidence) {
            if facts.get(n) != Some(&h.rename(get)?) {
                return Err(E::MissingWitness);
            }
        }
        Ok(match &d.conclusion {
            Conclusion::Equal(words) => {
                b.charge(words[0].len() + words[1].len())?;
                let mut out = words.clone();
                for op in out.iter_mut().flatten() {
                    if let Op::Var(i) = op {
                        *i = get(*i)?;
                    }
                }
                Conclusion::Equal(out)
            }
            Conclusion::Product { consume, produce } => {
                b.charge(consume.len() + produce.len())?;
                let part = |p: &Package| {
                    Ok(Package {
                        root: get(p.root)?,
                        end: get(p.end)?,
                    })
                };
                Conclusion::Product {
                    consume: consume.iter().map(part).collect::<Result<_, E>>()?,
                    produce: produce.iter().map(part).collect::<Result<_, E>>()?,
                }
            }
        })
    }
}
