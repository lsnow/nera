//! Execute a checked field write in callee coordinates. Only the addressed
//! object's facts return to the private caller candidate. The binding of
//! the roles to original permissions must already have been established.
use super::*;
use crate::{VirBlockId, VirFunction, VirInstruction as I};

pub(super) fn pair(
    body: &VirFunction,
    block: VirBlockId,
    index: usize,
) -> Option<&[crate::SpannedVirInstruction]> {
    let code = &body.blocks.iter().find(|b| b.id == block)?.instructions;
    let pair = code.get(index.checked_sub(1)?..=index)?;
    let I::FieldAddress { result, .. } = pair[0].instruction else {
        return None;
    };
    let I::Write { pointer, .. } = pair[1].instruction else {
        return None;
    };
    (result.id == pointer).then_some(pair)
}

pub(super) fn apply(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    pair: &[crate::SpannedVirInstruction],
    base_pointer: AbstractPointer,
    token: AbstractPermission,
    address: AbstractPointer,
) -> Option<()> {
    let [field, write] = pair else { return None };
    let I::FieldAddress { result, base, .. } = field.instruction else {
        return None;
    };
    let I::Write {
        pointer,
        value,
        permission,
        ..
    } = write.instruction
    else {
        return None;
    };
    let AbstractProvenance::Known(id) = base_pointer.provenance() else {
        return None;
    };
    if result.id != pointer
        || token.provenance() != base_pointer.provenance()
        || token.availability() != PermissionAvailability::Available
    {
        return None;
    }
    let object = state.allocation_mut(id)?;
    let mut local = ResourceState::new();
    local.define_allocation(id, object.clone()).ok()?;
    for (slot, v) in [
        (base, AbstractValue::Pointer(base_pointer)),
        (permission, AbstractValue::Permission(token)),
        (value, AbstractValue::Pointer(address)),
    ] {
        local.define_value(slot, v).ok()?;
    }
    let run =
        crate::verifier::transfer::transfer_instruction_sequence_with_memory(&local, pair, memory)
            .ok()?;
    if !run.all_obligations_proven() || !run.state().path_condition().is_reachable() {
        return None;
    }
    *object = run.state().allocation(id)?.clone();
    Some(())
}
