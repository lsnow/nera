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
) -> Result<Option<ResourceState>, CfgAnalysisError> {
    let invalid = || CfgAnalysisError::InvalidFinding {
        location: action.location,
    };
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
            Ok::<_, CfgAnalysisError>(PredicateBinding {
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
    Ok(transfer_located_action(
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
    .ok())
}
