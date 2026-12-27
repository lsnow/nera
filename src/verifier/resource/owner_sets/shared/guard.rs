//! Exhaust both relations between two arbitrary machine words. On the
//! strict side n < limit <= MAX implies n+1 fits. On the other side no
//! addition is allowed, even if its result would ultimately be discarded.
use super::*;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Expr {
    Count,
    Limit,
    Test(bool),
    Constant(u64),
    Next,
}
use Expr::*;

pub(super) fn prove(v: Implementation<'_>, id: VirFunctionId, b: &mut LogicBudget) -> Result<()> {
    checked(v, id)?;
    let runtime = v.unit.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|x| x.id == id)
        .ok_or(F::Guard)?;
    b.charge(f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|x| (x.id, x)).collect();
    for room in [false, true] {
        let mut visited = BTreeSet::new();
        let mut inputs = vec![Count, Limit];
        let mut block = f.entry;
        let mut guarded = false;
        loop {
            if !visited.insert(block) {
                return Err(F::Guard);
            }
            let code = blocks.get(&block).ok_or(F::Guard)?;
            b.charge(1 + code.instructions.len() + code.parameters.len())?;
            if code.parameters.len() != inputs.len() {
                return Err(F::Guard);
            }
            let mut env: BTreeMap<_, _> =
                code.parameters.iter().map(|p| p.id).zip(inputs).collect();
            for op in &code.instructions {
                let (out, value) = match op.instruction {
                    I::Constant {
                        result,
                        value: VirConstant::U64(x),
                    } => (result, Constant(x)),
                    I::Compare {
                        result,
                        left,
                        right,
                        predicate,
                    } => {
                        let yes = match (env.get(&left), env.get(&right), predicate) {
                            (Some(Count), Some(Limit), Cmp::LessThan)
                            | (Some(Limit), Some(Count), Cmp::GreaterThan) => room,
                            (Some(Count), Some(Limit), Cmp::GreaterOrEqual)
                            | (Some(Limit), Some(Count), Cmp::LessOrEqual) => !room,
                            _ => return Err(F::Guard),
                        };
                        (result, Test(yes))
                    }
                    I::WordAdd {
                        result,
                        left,
                        right,
                    } => {
                        if !guarded || !room {
                            return Err(F::Overflow);
                        }
                        if !matches!(
                            (env.get(&left), env.get(&right)),
                            (Some(Count), Some(Constant(1))) | (Some(Constant(1)), Some(Count))
                        ) {
                            return Err(F::Guard);
                        }
                        (result, Next)
                    }
                    _ => return Err(F::Guard),
                };
                env.insert(out.id, value);
            }
            let edge = match &code.terminator.terminator {
                VirTerminator::Return { values } => {
                    let [x] = values.as_slice() else {
                        return Err(F::Guard);
                    };
                    let expected = if room { Next } else { Constant(0) };
                    if !guarded || env.get(x) != Some(&expected) {
                        return Err(F::Guard);
                    }
                    break;
                }
                VirTerminator::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    let Some(Test(cond)) = env.get(condition) else {
                        return Err(F::Guard);
                    };
                    guarded = true;
                    if *cond { then_target } else { else_target }
                }
                VirTerminator::Jump { target } => target,
            };
            b.charge(edge.arguments.len())?;
            inputs = edge
                .arguments
                .iter()
                .map(|k| env.get(k).copied().ok_or(F::Guard))
                .collect::<Result<_>>()?;
            block = edge.block;
        }
    }
    Ok(())
}
