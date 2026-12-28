//! Optional producers. Neither a hand-written candidate nor one projected
//! from an R3 tape can bypass `check`.
use super::*;
use crate::{VirPredicateActionKind as Action, predicate_logic::MAX_EXPRESSION_NODES};
use resource_steps::Rule as Old;

/// Generate the direct equality proof. Other well-typed proofs are allowed.
pub fn propose(g: &Goal, b: &mut LogicBudget) -> Result<Derivation, E> {
    let mut terms = vec![];
    let mut steps = vec![];
    let mut last = BTreeMap::new();
    for (index, o) in g.objectives.iter().enumerate() {
        spend(b, Stage::Proposal, o.claim.weight())?;
        let block = o.site.location.block().ok_or(E::Unsupported)?;
        let input = match (last.insert(block, index), o.site.incoming) {
            (Some(n), _) => Input::After(n),
            (None, Some(edge)) => Input::Arm {
                step: *last.get(&edge.block).ok_or(E::Unsupported)?,
                arm: edge.arm,
            },
            (None, None) => Input::Entry,
        };
        let rule = match &o.claim {
            Claim::Predicate { open: true, .. } => Rule::Open,
            Claim::Predicate { open: false, .. } => Rule::Close,
            Claim::Write(w) => {
                spend(b, Stage::Proposal, 4)?;
                let i = terms.len();
                if i + 4 > MAX_EXPRESSION_NODES {
                    return Err(E::Budget(Stage::Proposal));
                }
                for (sort, expression) in [
                    (Sort::Pointer(w.access), Expression::Operand(w.pointer)),
                    (Sort::Word, Expression::Operand(w.value)),
                    (Sort::Word, Expression::Literal(w.word)),
                    (Sort::Equality, Expression::Equal(i + 1, i + 2)),
                ] {
                    terms.push(Term {
                        site: o.site.before(),
                        sort,
                        expression,
                    });
                }
                Rule::Write {
                    address: i,
                    value: i + 1,
                    equality: i + 3,
                }
            }
            Claim::Branch { .. } => Rule::Branch,
            Claim::Jump(_) => Rule::Jump,
            Claim::Return { .. } => Rule::Return,
        };
        steps.push(Step {
            conclusion: o.clone(),
            input,
            rule,
        });
    }
    Ok(g.candidate(terms, steps))
}

/// Project the single-path intersection with R3. Require every supplied
/// operand, including the old token and exports. A partial or damaged tape
/// is not a hint to synthesize the missing part.
pub fn project_r3(
    g: &Goal,
    p: &resource_steps::Plan,
    b: &mut LogicBudget,
) -> Result<Derivation, E> {
    if g.binding.summary != p.binding {
        return Err(E::Binding);
    }
    for (i, o) in g.objectives.iter().enumerate() {
        spend(b, Stage::Proposal, o.claim.weight())?;
        let old = p.steps.get(i).ok_or(E::Projection(i))?;
        if old.site.world != 0 || old.site.location != o.site.location || !matches_r3(o, &old.rule)
        {
            return Err(E::Projection(i));
        }
    }
    if p.steps.len() != g.objectives.len() {
        return Err(E::Projection(g.objectives.len()));
    }
    propose(g, b)
}
fn matches_r3(o: &Objective, rule: &Old) -> bool {
    match (&o.claim, rule) {
        (
            Claim::Write(w),
            Old::Use {
                inputs,
                outputs,
                consumed,
            },
        ) => inputs.as_slice() == [w.permission] && outputs.is_empty() && consumed.is_empty(),
        (
            Claim::Predicate {
                open,
                predicate,
                holder,
                bindings,
            },
            Old::Predicate {
                action,
                predicate: p,
                kind,
            },
        ) => {
            matches!(o.site.phase, Phase::EntryAction(id) | Phase::AfterAction(id) if id == *action)
                && predicate == p
                && match (&**kind, open) {
                    (
                        Action::Fold {
                            holder: h,
                            bindings: bs,
                        },
                        false,
                    )
                    | (
                        Action::Unfold {
                            holder: h,
                            bindings: bs,
                        },
                        true,
                    ) => holder == h && bindings == bs,
                    _ => false,
                }
        }
        (
            Claim::Return {
                values,
                loans,
                attached,
                payloads,
            },
            Old::Return {
                values: v,
                loans: l,
                attached: a,
                payloads: p,
            },
        ) => values == v && loans == l && attached == a && payloads == p,
        _ => false,
    }
}
