//! Independent VIR checks for recursive action sources before execution gating.
use super::*;
pub(super) fn valid(unit: &VirUnit, action: &crate::VirPredicateAction) -> bool {
    let Action::Inductive(request) = &action.kind else {
        return false;
    };
    if action.witnesses != Default::default() {
        return false;
    }
    let Some(predicate) = unit.specs.predicates().get(action.predicate.get() as usize) else {
        return false;
    };
    let Some(crate::PredicateBody::Inductive(body)) = &predicate.representation else {
        return false;
    };
    let Some(origin) = unit.source_map.source_span_for_origin(action.origin) else {
        return false;
    };
    let Some(owner) = unit.source_map.source_span_for_origin(predicate.origin) else {
        return false;
    };
    if origin.source != owner.source
        || !origin_belongs_to_function(unit, action.location.function(), action.origin)
    {
        return false;
    }
    let Some(function) = unit
        .runtime
        .functions
        .iter()
        .find(|f| f.id == action.location.function())
    else {
        return false;
    };
    let Some(block) = function
        .blocks
        .iter()
        .find(|b| Some(b.id) == action.location.block())
    else {
        return false;
    };
    let boundary = match action.location {
        VirLocation::BlockEntry { .. } => 0,
        VirLocation::Instruction { ordinal, .. } if ordinal < block.instructions.len() as u64 => {
            ordinal as usize + 1
        }
        _ => return false,
    };
    request.valid_helper(
        &unit.specs.helpers,
        action.predicate.get(),
        owner.source.get(),
    ) && request.valid_sources(body, block, boundary)
        && request.valid_opened_sources(action, unit.specs.predicate_actions())
}
