//! Explicit contextual equational reasoning. Constructor locals are fresh
//! indices. The only recursive rewrite is the goal on a direct child.
use super::*;
use crate::predicate_logic::{models::maps, sets::Arena};
use Op::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    Direct(Vec<Rewrite>),
    Induct {
        parameter: usize,
        base: Vec<Rewrite>,
        step: Vec<Rewrite>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub side: usize,
    /// End of the selected postfix subterm (exclusive).
    pub end: usize,
    pub rule: Rule,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    Compute,
    Guarded(usize),
    Child(usize),
    Use(Apply),
}
fn substitute(
    words: &[Expr; 2],
    index: usize,
    value: &[Op],
    b: &mut LogicBudget,
) -> Result<[Expr; 2], E> {
    let mut out = [vec![], vec![]];
    for (src, dst) in words.iter().zip(&mut out) {
        for op in src {
            let part = if *op == Var(index) {
                value
            } else {
                std::slice::from_ref(op)
            };
            b.charge(part.len())?;
            if dst.len() + part.len() > MAX_EXPRESSION_NODES {
                return Err(E::Budget);
            }
            dst.extend_from_slice(part);
        }
    }
    Ok(out)
}
struct Branch<'a> {
    prefix: &'a [Statement],
    env: Vec<Sort>,
    guards: &'a [Guard],
    children: Vec<[Expr; 2]>,
}
impl Branch<'_> {
    fn replay(
        &self,
        mut words: [Expr; 2],
        proof: &[Rewrite],
        b: &mut LogicBudget,
    ) -> Result<(), E> {
        b.charge(1 + proof.len())?;
        for rewrite in proof {
            let expr = words.get_mut(rewrite.side).ok_or(E::InvalidNode)?;
            let part = expr.get(..rewrite.end).ok_or(E::InvalidNode)?;
            let (start, result) = match &rewrite.rule {
                Rule::Child(_) | Rule::Use(_) => {
                    let [left, right] = match &rewrite.rule {
                        Rule::Child(i) => self.children.get(*i).ok_or(E::MissingWitness)?.clone(),
                        Rule::Use(a) => {
                            let Conclusion::Equal(eq) =
                                a.bind(self.prefix, &self.env, self.guards, b)?
                            else {
                                return Err(E::TypeMismatch);
                            };
                            eq
                        }
                        _ => return Err(E::InvalidNode),
                    };
                    (
                        part.strip_suffix(left.as_slice()).ok_or(E::Unproved)?.len(),
                        right,
                    )
                }
                Rule::Compute => self.compute(part, None, b)?,
                Rule::Guarded(n) => self.compute(
                    part,
                    Some(*self.guards.get(*n).ok_or(E::MissingWitness)?),
                    b,
                )?,
            };
            let size = expr.len() - (rewrite.end - start) + result.len();
            if size > MAX_EXPRESSION_NODES {
                return Err(E::Budget);
            }
            expr.splice(start..rewrite.end, result);
            if sort(expr, &self.env, b)? == Sort::Set {
                formation(expr, self.guards)?;
            }
        }
        if words[0] != words[1] {
            return Err(E::Unproved);
        }
        Ok(())
    }
    fn compute(
        &self,
        part: &[Op],
        guard: Option<Guard>,
        b: &mut LogicBudget,
    ) -> Result<(usize, Expr), E> {
        // The focus is always a complete typed subterm, never an arbitrary slice.
        let (prefix, word) = binary(part, &self.env, b)?;
        let out = match (word, guard) {
            ([.., Var(s), Var(x), Insert, Var(y), Remove], Some(Guard::Apart(a, r)))
            | ([.., Var(s), Var(x), Remove, Var(y), Insert], Some(Guard::Member(a, r)))
                if x == y && *x == a && *s == r =>
            {
                return Ok((part.len() - 5, vec![Var(r)]));
            }
            ([.., Var(x), Var(y), WordAdd, Lift], Some(Guard::Fits(a, c)))
                if (*x, *y) == (a, c) =>
            {
                return Ok((part.len() - 4, vec![Var(a), Lift, Var(c), Lift, Add]));
            }
            ([.., Var(m), Var(k), Var(v), Put, Var(q), Read], g) => {
                let mut keys = Arena::new(Sort::Key)?;
                let mut vals = Arena::new(Sort::Value)?;
                let key = keys.input(*k as u32, b)?;
                let query = keys.input(*q as u32, b)?;
                let value = vals.input(*v as u32, b)?;
                let (distinct, rules, answer, result) = match g {
                    None => (
                        vec![],
                        vec![maps::Rule::Same],
                        maps::Answer::Value(value),
                        vec![Var(*v), SomeValue],
                    ),
                    Some(Guard::Different(a, c)) => (
                        vec![(keys.input(a as u32, b)?, keys.input(c as u32, b)?)],
                        vec![maps::Rule::Other(0), maps::Rule::Base],
                        maps::Answer::Original(query),
                        vec![Var(*m), Var(*q), Read],
                    ),
                    _ => return Err(E::Unproved),
                };
                maps::Query {
                    key: query,
                    edits: vec![maps::Edit::Put(key, value)],
                    distinct,
                }
                .replay(&keys, &vals, &maps::Proof { answer, rules }, b)?;
                return Ok((part.len() - 6, result));
            }
            ([.., Append], None) => {
                let (left, right) = binary(&word[..word.len() - 1], &self.env, b)?;
                match left {
                    [Nil] => right.to_vec(),
                    [body @ .., Cons] => [body, right, &[Append, Cons]].concat(),
                    _ => return Err(E::Unproved),
                }
            }
            ([.., Tip, Mirror], None) => return Ok((part.len() - 2, vec![Tip])),
            ([.., Fork, Mirror], None) => {
                let (rest, right) = binary(&word[..word.len() - 2], &self.env, b)?;
                let (head, left) = binary(rest, &self.env, b)?;
                [head, right, &[Mirror], left, &[Mirror, Fork]].concat()
            }
            _ => return Err(E::Unproved),
        };
        Ok((prefix.len(), out))
    }
}

fn binary<'a>(
    words: &'a [Op],
    env: &[Sort],
    b: &mut LogicBudget,
) -> Result<(&'a [Op], &'a [Op]), E> {
    let mut need = 1;
    for (i, op) in words.iter().enumerate().rev() {
        b.charge(1)?;
        need = need - 1 + op.signature(env)?.0.len();
        if need == 0 {
            return Ok(words.split_at(i));
        }
    }
    Err(E::InvalidNode)
}

/// `prefix` is private to the library checker. Every earlier declaration,
/// including unused declarations, was proved before it became visible.
pub(super) fn check_equation(
    prefix: &[Statement],
    d: &Statement,
    proof: &Proof,
    b: &mut LogicBudget,
) -> Result<(), E> {
    let Conclusion::Equal(eq) = &d.conclusion else {
        return Err(E::TypeMismatch);
    };
    let mut branch = Branch {
        prefix,
        env: d.parameters.clone(),
        guards: &d.requires,
        children: vec![],
    };
    match proof {
        Proof::Direct(p) => branch.replay(eq.clone(), p, b),
        Proof::Induct {
            parameter,
            base,
            step,
        } => {
            if !d.requires.is_empty() {
                return Err(E::Unproved);
            }
            let n = branch.env.len();
            let (empty, head, arity) = match branch.env.get(*parameter) {
                Some(Sort::Seq) => (Nil, Cons, 1),
                Some(Sort::Tree) => (Tip, Fork, 2),
                _ => return Err(E::TypeMismatch),
            };
            branch.replay(substitute(eq, *parameter, &[empty], b)?, base, b)?;
            branch.env.push(Sort::Object);
            let mut constructor = vec![Var(n)];
            for i in 1..=arity {
                branch.env.push(branch.env[*parameter]);
                constructor.push(Var(n + i));
                branch
                    .children
                    .push(substitute(eq, *parameter, &[Var(n + i)], b)?);
            }
            constructor.push(head);
            branch.replay(substitute(eq, *parameter, &constructor, b)?, step, b)
        }
    }
}
