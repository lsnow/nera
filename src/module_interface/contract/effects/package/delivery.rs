//! Private equations are proved before hiding leaves. The old V4 public
//! format also constrains the equations a library is allowed to advertise.
use super::*;
use crate::predicate_logic::{LogicBudget, delivery::Equation};

/// Translate the existing *signature* to logical coordinates without seeing
/// any observations. The two orientations of a cut are inverse permutations.
fn interface_order(before: &[&HirLayout], parts: &[&HirLayout]) -> Option<Equation> {
    let (left, right, inverse) = match (before, parts) {
        ([_], [a, b]) => (a, b, true),
        ([a, b], []) => (a, b, false),
        _ => return None,
    };
    let leaves = |i, n| (0..n).map(move |j| (i, j));
    let mut order = leaves(0, left.fields.len()).collect::<Vec<_>>();
    if order.is_empty() || right.fields.is_empty() {
        return None;
    }
    order.splice(1..1, leaves(1, right.fields.len()));
    if inverse {
        let mut indexed = order.into_iter().enumerate().collect::<Vec<_>>();
        indexed.sort_unstable_by_key(|&(_, key)| key);
        order = indexed.into_iter().map(|(j, _)| (0, j)).collect();
    }
    Some(Equation { sources: order })
}

pub(in crate::module_interface::contract::effects) fn prove(
    body: &FunctionSummary,
    abi: &VirAbiSignature,
    before: &[&HirLayout],
    after: Option<&HirLayout>,
    parts: &[&HirLayout],
    declaration: Option<&Equation>,
    budget: &mut LogicBudget,
) -> Option<(SealedExit, ObservedEffects)> {
    if before.len() > 1 || !parts.is_empty() {
        let declared = declaration?;
        budget.charge(1 + declared.sources.len()).ok()?;
        if *declared != interface_order(before, parts)? {
            return None;
        }
    } else if declaration.is_some() && (before.is_empty() || after.is_none()) {
        return None;
    }
    inspect(body, abi, before, after, parts, |groups, output| {
        if let Some(eq) = declaration {
            let inputs = groups
                .iter()
                .map(|(_, members)| members.as_slice())
                .collect::<Vec<_>>();
            eq.check(&inputs, output, budget)?;
        }
        Some(())
    })
}
