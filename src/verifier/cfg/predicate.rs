//! Located Spec effects participate in the same CFG transfer and closure replay.
use super::*;
mod inductive;
#[cfg(test)]
mod tests;
use crate::VirPredicateActionKind as Action;
use crate::verifier::{
    PredicateBinding, PredicateDefinition, PredicateEffect, PredicateHolder,
    check_predicate_evidence, transfer_predicate,
};

pub(super) fn apply(
    program: &ResolvedVirUnit<'_>,
    location: VirLocation,
    state: &mut ResourceState,
) -> Result<Vec<CfgObligation>, CfgAnalysisError> {
    apply_unit(program.as_unit(), location, state)
}

// Kept private: the production caller above always supplies validated VIR.
// Raw-table tests exercise this exact dispatch without bypassing admission.
fn apply_unit(
    unit: &crate::VirUnit,
    location: VirLocation,
    state: &mut ResourceState,
) -> Result<Vec<CfgObligation>, CfgAnalysisError> {
    let mut obligations = Vec::new();
    if !state.path_condition().is_reachable() {
        return Ok(obligations);
    }
    for action in unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location == location)
    {
        let invalid = || CfgAnalysisError::InvalidFinding { location };
        let predicate = unit
            .specs
            .predicates()
            .get(action.predicate.get() as usize)
            .ok_or_else(invalid)?;
        let finding = VerifierFinding::predicate_action(unit, action.id).ok_or_else(invalid)?;
        let block = location.block().ok_or_else(invalid)?;
        let module = unit
            .source_map
            .source_span_for_origin(predicate.origin)
            .ok_or_else(invalid)?
            .source
            .get();
        let output = match &action.kind {
            Action::Inductive(_) => inductive::transfer(unit, action, predicate, module, state)?,
            _ => finite_transfer(unit, action, predicate, module, state)?,
        };
        let status = match output {
            Some(output) => {
                *state = output;
                ObligationStatus::Proven
            }
            // A failed action grants no authority. Retain its obligation even
            // if subsequent runtime instructions happen to succeed.
            None => ObligationStatus::Unknown,
        };
        obligations.push(CfgObligation {
            block,
            origin: CfgObligationOrigin::PredicateAction { id: action.id },
            finding,
            obligation: ResourceObligation::new(
                ResourceObligationKind::PredicateActionValid { action: action.id },
                status,
                finding.source_span(),
            ),
        });
    }
    Ok(obligations)
}

fn finite_transfer(
    unit: &crate::VirUnit,
    action: &crate::VirPredicateAction,
    predicate: &crate::VirPredicate,
    module: u32,
    state: &ResourceState,
) -> Result<Option<ResourceState>, CfgAnalysisError> {
    let invalid = || CfgAnalysisError::InvalidFinding {
        location: action.location,
    };
    let definition =
        PredicateDefinition::from_vir(&unit.memory, predicate, module).map_err(|_| invalid())?;
    let bindings = |bindings: &[crate::VirPredicateBinding]| {
        bindings
            .iter()
            .map(|b| PredicateBinding {
                pointer: b.pointer,
                permission: b.permission,
            })
            .collect()
    };
    let effect = match &action.kind {
        Action::Inductive(_) => return Err(invalid()),
        Action::Fold {
            holder,
            bindings: b,
        } => PredicateEffect::FoldWithWitnesses {
            holder: PredicateHolder(*holder),
            bindings: bindings(b),
            witnesses: action.witnesses.clone(),
        },
        Action::Unfold {
            holder,
            bindings: b,
        } => PredicateEffect::UnfoldNamed {
            holder: PredicateHolder(*holder),
            bindings: bindings(b),
            action: action.id,
        },
        Action::Move {
            source,
            destination,
        } => PredicateEffect::Move {
            source: PredicateHolder(*source),
            destination: PredicateHolder(*destination),
        },
        Action::Finish { holder } => PredicateEffect::Finish {
            holder: PredicateHolder(*holder),
        },
    };
    let effect = if let Action::Unfold { holder, .. } | Action::Finish { holder } = &action.kind {
        PredicateEffect::WithArguments {
            holder: PredicateHolder(*holder),
            arguments: action.witnesses.clone(),
            effect: Box::new(effect),
        }
    } else {
        effect
    };
    match transfer_predicate(state, &definition, module, &effect) {
        Ok(evidence) => {
            check_predicate_evidence(state, &evidence).map_err(|_| invalid())?;
            Ok(Some(evidence.output))
        }
        Err(_) => Ok(None),
    }
}
