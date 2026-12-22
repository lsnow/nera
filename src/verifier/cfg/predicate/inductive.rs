//! Convert located SSA requests to the resource adapter's typed inputs. This
//! layer owns no logical proof rules and never manufactures ledger identities.
use super::*;
#[cfg(test)]
mod tests;
use crate::verifier::resource::inductive::{
    ActionCarrier, InductiveAction, InductiveActionKind, InductiveResourceDefinition,
    transfer_located_action,
};
use crate::{InductivePredicateActionKind as Kind, InductivePredicateCarrier as Carrier};

pub(super) fn transfer(
    unit: &crate::VirUnit,
    action: &crate::VirPredicateAction,
    predicate: &crate::VirPredicate,
    module: u32,
    state: &ResourceState,
) -> ActionResult {
    let request = typed_request(unit, action, predicate, module)?;
    if request.uses_helper() {
        return transform(unit, predicate, module, state, &request)
            .map_err(ActionFailure::Rejected);
    }
    let definition = definition(predicate, module)?;
    let opened = request.opened.clone();
    let holder = PredicateHolder(request.holder);
    let opens_input = matches!(
        request.kind,
        Kind::Unfold {
            carrier: Carrier::Opaque { .. },
            ..
        }
    );
    let mut next = transfer_located_action(
        state,
        &unit.memory,
        &definition,
        module,
        action.id,
        &local(request)?,
        &opened,
    )
    .map_err(|error| ActionFailure::Rejected(error.into()))?;
    if opens_input {
        let function = action.location.function();
        let drain = crate::vir::inductive_interface::consumes_segment(unit, function);
        if drain || crate::vir::inductive_interface::consumes_head(unit, function) {
            next.release_open_head(holder)
                .map_err(ActionFailure::Rejected)?;
            if drain {
                next.begin_segment_drain(holder)
                    .map_err(ActionFailure::Rejected)?;
            }
        }
    }
    Ok(next)
}

type Request = crate::InductivePredicateAction<crate::VirValue, PredicateBinding>;

fn typed_request(
    unit: &crate::VirUnit,
    action: &crate::VirPredicateAction,
    predicate: &crate::VirPredicate,
    module: u32,
) -> Result<Request, ActionFailure> {
    let invalid = || ActionFailure::Invalid;
    let Action::Inductive(request) = &action.kind else {
        return Err(invalid());
    };
    let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
        return Err(invalid());
    };
    let block = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == action.location.function())
        .and_then(|f| {
            f.blocks
                .iter()
                .find(|b| Some(b.id) == action.location.block())
        })
        .ok_or_else(invalid)?;
    let boundary = match action.location {
        VirLocation::BlockEntry { .. } => 0,
        VirLocation::Instruction { ordinal, .. } if ordinal < block.instructions.len() as u64 => {
            ordinal as usize + 1
        }
        _ => return Err(invalid()),
    };
    if action.witnesses != Default::default()
        || !request.valid_helper(&unit.specs.helpers, action.predicate.get(), module)
        || !request.valid_sources(body, block, boundary)
        || !request.valid_opened_sources(action, unit.specs.predicate_actions())
    {
        return Err(invalid());
    }
    request.map(
        |id| {
            Ok(crate::VirValue {
                id,
                ty: block
                    .value_type_at_boundary(boundary, id)
                    .ok_or_else(invalid)?,
            })
        },
        |head| {
            Ok::<_, ActionFailure>(PredicateBinding {
                pointer: head.pointer,
                permission: head.permission,
            })
        },
    )
}

fn local(request: Request) -> Result<InductiveAction, ActionFailure> {
    let carrier = |c| match c {
        Carrier::Base => ActionCarrier::Base,
        Carrier::Opaque { head, tail } => ActionCarrier::Opaque {
            head,
            tail: tail.map(PredicateHolder),
        },
        Carrier::Step { head, tail } => ActionCarrier::Step {
            head,
            tail: PredicateHolder(tail),
        },
    };
    let kind = match request.kind {
        Kind::Concatenate { .. } | Kind::Split { .. } => {
            return Err(ActionFailure::Invalid);
        }
        Kind::Fold {
            carrier: c,
            witnesses,
        } => InductiveActionKind::Fold {
            carrier: carrier(c),
            witnesses,
        },
        Kind::Unfold {
            carrier: c,
            witnesses,
        } => InductiveActionKind::Unfold {
            carrier: carrier(c),
            witnesses,
        },
        Kind::Finish { head, tail } => InductiveActionKind::Finish {
            head,
            tail: tail.map(PredicateHolder),
        },
    };
    Ok(InductiveAction {
        holder: PredicateHolder(request.holder),
        parameters: request.parameters,
        kind,
    })
}

fn definition(
    predicate: &crate::VirPredicate,
    module: u32,
) -> Result<InductiveResourceDefinition, ActionFailure> {
    let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
        return Err(ActionFailure::Invalid);
    };
    Ok(InductiveResourceDefinition {
        declaration: predicate.id,
        module,
        body: body.as_ref().clone(),
    })
}

/// Only propose a group where a requested edge differs from the live opening.
/// Ordinary refolds (including runs of nested refolds) stay independent.
pub(super) fn group_len(state: &ResourceState, actions: &[&crate::VirPredicateAction]) -> usize {
    let step = |i: usize| {
        let a = actions.get(i)?;
        let Action::Inductive(r) = &a.kind else {
            return None;
        };
        let Kind::Fold {
            carrier: Carrier::Step { tail, .. },
            ..
        } = r.kind
        else {
            return None;
        };
        (a.predicate == actions[0].predicate && r.opened.is_empty())
            .then_some((PredicateHolder(r.holder), PredicateHolder(tail)))
    };
    let (Some((right, _)), Some((next, tail))) = (step(0), step(1)) else {
        return 1;
    };
    if tail != right || state.inductive_opening(right).is_none() {
        return 1;
    }
    let detached = state.has_detached_head(next);
    if !detached && state.inductive_opening(next).is_some() {
        if state.inductive_direct_child(next)
            != state.inductive_predicate_instance(right).map(|r| r.id())
        {
            return 2;
        }
    } else if (detached || state.inductive_predicate_instance(next).is_none())
        && let Some((left, t)) = step(2)
        && t == next
        && state.inductive_opening(left).is_some()
    {
        return 3;
    }
    1
}

pub(super) fn relink(
    unit: &crate::VirUnit,
    actions: &[&crate::VirPredicateAction],
    predicate: &crate::VirPredicate,
    module: u32,
    state: &ResourceState,
    budget: &mut crate::predicate_logic::LogicBudget,
) -> ActionResult {
    let folds = actions
        .iter()
        .map(|a| local(typed_request(unit, a, predicate, module)?))
        .collect::<Result<Vec<_>, _>>()?;
    crate::verifier::resource::inductive::relink::replace(
        state,
        unit,
        &definition(predicate, module)?,
        actions[0],
        &folds,
        budget,
    )
    .map_err(|error| ActionFailure::Rejected(error.into()))
}

/// Located helper selection stays separate from theorem replay and ledger
/// mutation. Both effects authenticate their inputs against the current state.
fn transform(
    unit: &crate::VirUnit,
    predicate: &crate::VirPredicate,
    module: u32,
    state: &ResourceState,
    request: &crate::InductivePredicateAction<crate::VirValue, PredicateBinding>,
) -> Result<ResourceState, PredicateError> {
    use crate::verifier::resource::inductive::transform::{
        PackageSelection, TransformEffect, TransformRequest, constructor_cut, transfer_transform,
    };
    let selection = |holder| {
        state
            .inductive_predicate_instance(PredicateHolder(holder))
            .map(|i| PackageSelection {
                holder: PredicateHolder(holder),
                instance: i.id(),
            })
            .ok_or(PredicateError::MissingHolder)
    };
    let mut budget = crate::predicate_logic::LogicBudget::default();
    let (helper, arguments, effect) = match &request.kind {
        Kind::Concatenate {
            helper,
            arguments,
            left,
            right,
            steps,
        } => {
            let left = selection(*left)?;
            let right = selection(*right)?;
            let end = constructor_cut(state, left, *steps, &mut budget)?;
            (
                *helper,
                arguments,
                TransformEffect::Concatenate {
                    left,
                    right,
                    end,
                    destination: PredicateHolder(request.holder),
                },
            )
        }
        Kind::Split {
            helper,
            arguments,
            right,
            steps,
        } => {
            let whole = selection(request.holder)?;
            let cut = constructor_cut(state, whole, *steps, &mut budget)?;
            (
                *helper,
                arguments,
                TransformEffect::Split {
                    whole,
                    cut,
                    left: PredicateHolder(request.holder),
                    right: PredicateHolder(*right),
                },
            )
        }
        _ => return Err(PredicateError::InvalidEvidence),
    };
    let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
        return Err(PredicateError::InvalidDefinition);
    };
    let definition = InductiveResourceDefinition {
        declaration: predicate.id,
        module,
        body: body.as_ref().clone(),
    };
    transfer_transform(
        state,
        &TransformRequest {
            definition: &definition,
            memory: &unit.memory,
            module,
            helper: unit
                .specs
                .helpers
                .get(helper as usize)
                .ok_or(PredicateError::InvalidEvidence)?,
            arguments,
            effect,
        },
        &mut budget,
    )
    .map_err(PredicateError::from)
}
