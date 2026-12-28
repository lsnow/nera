//! Located Spec effects participate in the same CFG transfer and closure replay.
use super::*;
mod inductive;
#[cfg(test)]
mod tests;
use crate::VirPredicateActionKind as Action;
use crate::verifier::{
    PredicateBinding, PredicateDefinition, PredicateEffect, PredicateError, PredicateHolder,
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
    let actions: Vec<_> = unit
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location == location)
        .collect();
    let mut remaining = actions.as_slice();
    while let Some(&action) = remaining.first() {
        let partition = match &action.kind {
            Action::Fold { holder, bindings } => {
                state.link_partition_width(PredicateHolder(*holder), bindings.len())
            }
            _ => None,
        };
        let width = match partition {
            Some(2)
                if remaining
                    .get(1)
                    .is_some_and(|a| matches!(a.kind, Action::Fold { .. })) =>
            {
                2
            }
            _ => inductive::group_len(state, remaining),
        };
        let (group, rest) = remaining.split_at(width);
        remaining = rest;
        let invalid = || CfgAnalysisError::InvalidFinding { location };
        let predicate = unit
            .specs
            .predicates()
            .get(action.predicate.get() as usize)
            .ok_or_else(invalid)?;
        let block = location.block().ok_or_else(invalid)?;
        let module = unit
            .source_map
            .source_span_for_origin(predicate.origin)
            .ok_or_else(invalid)?
            .source
            .get();
        let findings = group
            .iter()
            .map(|a| VerifierFinding::predicate_action(unit, a.id).ok_or_else(invalid))
            .collect::<Result<Vec<_>, _>>()?;
        // A replacement is one transition, but retains every located obligation.
        let result = state.try_replace(|input| match &action.kind {
            Action::Compose { .. } => {
                let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
                    return Err(ActionFailure::Invalid);
                };
                let definition =
                    crate::verifier::resource::inductive::InductiveResourceDefinition {
                        declaration: predicate.id,
                        module,
                        body: body.as_ref().clone(),
                    };
                Ok(input.compose(
                    &unit.memory,
                    &definition,
                    &action.kind,
                    &mut Default::default(),
                )?)
            }
            Action::Inductive(_) if group.len() > 1 => inductive::relink(
                unit,
                group,
                predicate,
                module,
                input,
                &mut Default::default(),
            ),
            Action::Inductive(_) => inductive::transfer(unit, action, predicate, module, input),
            Action::Fold { .. } if partition.is_some() => repartition(unit, group, module, input),
            _ => finite_transfer(unit, action, predicate, module, input),
        });
        let result = match result {
            Ok(()) => Ok(()),
            Err(ActionFailure::Rejected(error)) => Err(error),
            Err(ActionFailure::Invalid) => return Err(invalid()),
        };
        for (action, finding) in group.iter().zip(findings) {
            obligations.push(CfgObligation {
                block,
                origin: CfgObligationOrigin::PredicateAction { id: action.id },
                finding,
                obligation: ResourceObligation::predicate(
                    ResourceObligationKind::PredicateActionValid { action: action.id },
                    result,
                    finding.source_span(),
                ),
            });
        }
    }
    Ok(obligations)
}

// Malformed validated inputs abort analysis; a failed proof instead emits
// a located obligation and leaves the input state intact.
#[derive(Debug)]
pub(super) enum ActionFailure {
    Invalid,
    Rejected(PredicateError),
}

impl From<PredicateError> for ActionFailure {
    fn from(error: PredicateError) -> Self {
        Self::Rejected(error)
    }
}

type ActionResult = Result<ResourceState, ActionFailure>;

fn repartition(
    unit: &crate::VirUnit,
    group: &[&crate::VirPredicateAction],
    module: u32,
    state: &ResourceState,
) -> ActionResult {
    let folds = decode_folds(unit, group, module)?;
    Ok(state.repartition_links(&folds)?)
}

type Fold = (PredicateHolder, PredicateDefinition, Vec<PredicateBinding>);

/// Decode only the actual declarations and their bindings. Whether the
/// complete group is a valid transition is checked separately.
pub(super) fn decode_folds(
    unit: &crate::VirUnit,
    group: &[&crate::VirPredicateAction],
    module: u32,
) -> Result<Vec<Fold>, ActionFailure> {
    let mut folds = Vec::new();
    for action in group {
        let Action::Fold { holder, bindings } = &action.kind else {
            return Err(ActionFailure::Invalid);
        };
        let predicate = unit
            .specs
            .predicates()
            .get(action.predicate.get() as usize)
            .ok_or(ActionFailure::Invalid)?;
        if action.witnesses != Default::default()
            || unit
                .source_map
                .source_span_for_origin(predicate.origin)
                .is_none_or(|s| s.source.get() != module)
        {
            return Err(PredicateError::InvalidBinding.into());
        }
        let definition = PredicateDefinition::from_vir(&unit.memory, predicate, module)?;
        let actual = bindings
            .iter()
            .map(|b| PredicateBinding {
                pointer: b.pointer,
                permission: b.permission,
            })
            .collect::<Vec<_>>();
        folds.push((PredicateHolder(*holder), definition, actual));
    }
    Ok(folds)
}

fn finite_transfer(
    unit: &crate::VirUnit,
    action: &crate::VirPredicateAction,
    predicate: &crate::VirPredicate,
    module: u32,
    state: &ResourceState,
) -> ActionResult {
    let invalid = || ActionFailure::Invalid;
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
        Action::Inductive(_) | Action::Compose { .. } => return Err(invalid()),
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
    let evidence = transfer_predicate(state, &definition, module, &effect)?;
    check_predicate_evidence(state, &evidence).map_err(|_| invalid())?;
    Ok(evidence.output)
}
