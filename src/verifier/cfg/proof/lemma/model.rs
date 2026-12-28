use super::*;
mod tree;
use crate::predicate_logic::sets::{Arena, Bindings, Fact, Term};

// Only the actual all-case WordAdd audit can discharge this guard.
pub(super) fn addition() -> Statement {
    use Op::*;
    Statement {
        parameters: vec![Sort::Word; 2],
        requires: vec![Guard::Fits(0, 1)],
        conclusion: Conclusion::Equal([
            vec![Var(0), Var(1), WordAdd, Lift],
            vec![Var(0), Lift, Var(1), Lift, Add],
        ]),
    }
}

pub(super) fn question(m: &Model, b: &mut LogicBudget) -> Result<Statement, LogicError> {
    b.charge(m.arguments.len() + m.guards.len() + m.equation[0].len() + m.equation[1].len())?;
    let parameters = m
        .arguments
        .iter()
        .map(|v| {
            Ok(match v {
                Value::Object(_) => Sort::Object,
                Value::Set(s) => {
                    b.charge(s.len())?;
                    Sort::Set
                }
                Value::Key(_) => Sort::Key,
                Value::Value => Sort::Value,
                Value::Map => Sort::Map,
                Value::Tree(code) => {
                    tree::decode(code, b)?;
                    Sort::Tree
                }
                Value::Seq => Sort::Seq,
            })
        })
        .collect::<Result<_, LogicError>>()?;
    let q = Statement {
        parameters,
        requires: m.guards.clone(),
        conclusion: Conclusion::Equal(m.equation.clone()),
    };
    q.validate(b)?;
    if lemmas::sort(&m.equation[0], &q.parameters, b)? == Sort::Tree {
        tree::interpret(m, b)?;
    }
    for &guard in &q.requires {
        match guard {
            Guard::Member(x, s) | Guard::Apart(x, s) => {
                let (Value::Object(value), Value::Set(domain)) = (&m.arguments[x], &m.arguments[s])
                else {
                    return Err(LogicError::TypeMismatch);
                };
                let mut arena = Arena::new(Sort::Object)?;
                let key = arena.input(0, b)?;
                let set = arena.intern(Term::Variable(0), b)?;
                let fact = if matches!(guard, Guard::Member(..)) {
                    Fact::Member(key, set)
                } else {
                    let one = arena.intern(Term::Singleton(key), b)?;
                    Fact::Disjoint(set, one)
                };
                b.charge(domain.len())?;
                let data = Bindings {
                    objects: [(key, *value)].into(),
                    variables: [(set, domain.clone())].into(),
                };
                arena.replay(&[fact], &[], b)?.instantiate(&data, b)?;
            }
            Guard::Different(x, y) => {
                let (Value::Key(Some(a)), Value::Key(Some(c))) = (&m.arguments[x], &m.arguments[y])
                else {
                    return Err(LogicError::MissingWitness);
                };
                if a == c {
                    return Err(LogicError::Unproved);
                }
            }
            _ => return Err(LogicError::TypeMismatch),
        }
    }
    Ok(q)
}
