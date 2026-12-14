//! Convert located SSA requests to the resource adapter's typed inputs. This
//! layer owns no logical proof rules and never manufactures ledger identities.
use super::*;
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
    let request = request.map(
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
    )?;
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
            return transform(unit, predicate, module, state, &request)
                .map_err(ActionFailure::Rejected);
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
    let definition = InductiveResourceDefinition {
        declaration: predicate.id,
        module,
        body: body.as_ref().clone(),
    };
    transfer_located_action(
        state,
        &unit.memory,
        &definition,
        module,
        action.id,
        &InductiveAction {
            holder: PredicateHolder(request.holder),
            parameters: request.parameters,
            kind,
        },
        &request.opened,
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
