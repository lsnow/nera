//! Private equations are proved before hiding leaves. The old V4 public
//! format also constrains the equations a library is allowed to advertise.
use super::*;
use crate::predicate_logic::{LogicBudget, delivery::Equation};

impl SealedExit {
    /// V4 encoding of the arity of a *proved* package flow. This mapping
    /// has no access to an implementation, heap, field or permission.
    pub(crate) fn package(inputs: usize, outputs: usize) -> Option<Self> {
        match (inputs, outputs) {
            (0, 1) => Some(Self::PackageCreated),
            (1, 0) => Some(Self::PackageReleased),
            (1, 1) => Some(Self::PackageReturned),
            (1, 2) => Some(Self::PackageSplit),
            (2, 1) => Some(Self::PackageMerged),
            _ => None,
        }
    }
}

// V4 fixes a one-leaf anchor. Only check representability; never synthesize
// a missing library equation or use this order to identify actual owners.
fn compatible(before: &[&HirLayout], parts: &[&HirLayout], declared: &Equation) -> Option<()> {
    let (left, right, inverse) = match (before, parts) {
        ([_], [a, b]) => (a, b, true),
        ([a, b], []) => (a, b, false),
        _ => return None,
    };
    let cut = crate::predicate_logic::delivery::word::Cut {
        left: 1,
        middle: right.fields.len(),
        right: left.fields.len().checked_sub(1)?,
    };
    (cut.middle > 0 && *declared == if inverse { cut.split() } else { cut.join() }).then_some(())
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
    let joint = before.len() > 1 || !parts.is_empty();
    if joint {
        budget.charge(1 + declaration?.sources.len()).ok()?;
    } else if declaration.is_some() && (before.is_empty() || after.is_none()) {
        return None;
    }
    let checked = inspect(body, abi, before, after, parts, |groups, output| {
        if let Some(eq) = declaration {
            let inputs = groups
                .iter()
                .map(|(_, members)| members.as_slice())
                .collect::<Vec<_>>();
            eq.check(&inputs, output, budget)?;
        }
        Some(())
    })?;
    if joint {
        compatible(before, parts, declaration?)?;
    }
    Some(checked)
}
