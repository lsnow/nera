//! Independent finite interpretation, not an induction oracle. Even a
//! symmetric input cannot dispense with either of the two child hypotheses.
use super::*;
use crate::predicate_logic::{MAX_EXPRESSION_NODES, models::tree::Tree};
use LogicError as L;
type Shape = Tree<u64, ()>;

pub(super) fn decode(code: &[Option<u64>], b: &mut LogicBudget) -> Result<Shape, L> {
    b.charge(code.len())?;
    if code.len() > MAX_EXPRESSION_NODES {
        return Err(L::Budget);
    }
    let mut stack = vec![];
    for item in code.iter().rev() {
        let node = match item {
            None => Tree::Tip(()),
            Some(n) => Tree::fork(
                *n,
                stack.pop().ok_or(L::InvalidNode)?,
                stack.pop().ok_or(L::InvalidNode)?,
            ),
        };
        stack.push(node);
    }
    if stack.len() != 1 {
        return Err(L::InvalidNode);
    }
    stack.pop().ok_or(L::InvalidNode)
}
fn mirror(node: &mut Shape, b: &mut LogicBudget) -> Result<(), L> {
    b.charge(1)?;
    if let Tree::Fork(_, children) = node {
        children.swap(0, 1);
        for child in children.iter_mut() {
            mirror(child, b)?
        }
    }
    Ok(())
}
pub(super) fn interpret(model: &Model, b: &mut LogicBudget) -> Result<(), L> {
    let mut eval = |expr: &[Op]| {
        let mut trees = vec![];
        let mut labels = vec![];
        let mut nodes = 0;
        for op in expr {
            b.charge(1)?;
            match *op {
                Op::Var(i) => match &model.arguments[i] {
                    Value::Tree(code) => {
                        nodes += code.len();
                        trees.push(decode(code, b)?);
                    }
                    Value::Object(x) => labels.push(*x),
                    _ => return Err(L::TypeMismatch),
                },
                Op::Tip => {
                    nodes += 1;
                    trees.push(Tree::Tip(()));
                }
                Op::Fork => {
                    nodes += 1;
                    let right = trees.pop().ok_or(L::InvalidNode)?;
                    let left = trees.pop().ok_or(L::InvalidNode)?;
                    trees.push(Tree::fork(labels.pop().ok_or(L::InvalidNode)?, left, right));
                }
                Op::Mirror => mirror(trees.last_mut().ok_or(L::InvalidNode)?, b)?,
                _ => return Err(L::TypeMismatch),
            }
            if nodes > MAX_EXPRESSION_NODES {
                return Err(L::Budget);
            }
        }
        trees.pop().ok_or(L::InvalidNode)
    };
    if eval(&model.equation[0])? != eval(&model.equation[1])? {
        return Err(L::Unproved);
    }
    Ok(())
}
