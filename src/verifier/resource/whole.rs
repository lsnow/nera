//! Whole allocation checks shared by recursive packages and finite sets.
//! A physical owner, exclusive access, and initialized contents are separate
//! questions. No rule here inspects link fields to establish ownership.
use super::*;
use crate::VirMemorySchema;

pub(super) fn check_node_initialized(
    state: &ResourceState,
    id: AbstractAllocationId,
) -> Result<(), PredicateError> {
    let allocation = state
        .allocation(id)
        .ok_or(PredicateError::UnprovedRepresentation)?;
    let whole = ByteRange::new(0, allocation.size_bytes())
        .map_err(|_| PredicateError::InvalidDefinition)?;
    if allocation.initialization().classify(whole) != InitializationClass::Initialized
        || !allocation.valid_value_bytes().contains(whole)
    {
        return Err(PredicateError::UnprovedRepresentation);
    }
    Ok(())
}

/// Actual whole-node ownership, independent of current field contents. An open
/// head may be under reconstruction while its owner and cleanup duty move.
pub(super) fn check_head_owner(
    state: &ResourceState,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    binding: PredicateBinding,
) -> Result<AbstractAllocationId, PredicateError> {
    let Some(AbstractValue::Pointer(pointer)) = state.value(binding.pointer).copied() else {
        return Err(PredicateError::InvalidBinding);
    };
    let Some(AbstractValue::Permission(permission)) = state.value(binding.permission).copied()
    else {
        return Err(PredicateError::MissingAuthority);
    };
    let id = check_node_owner(
        state,
        memory,
        access,
        pointer,
        permission,
        PermissionAvailability::Available,
    )?;
    if state.predicate_references_allocation(id) {
        return Err(PredicateError::AliasedAuthority);
    }
    check_exclusive(state, id, Some(binding), pointer)?;
    Ok(id)
}

pub(super) fn check_exclusive(
    state: &ResourceState,
    id: AbstractAllocationId,
    binding: Option<PredicateBinding>,
    pointer: AbstractPointer,
) -> Result<(), PredicateError> {
    check_exclusive_except_storage(state, id, binding, pointer, None)
}

// A stored carrier must independently prove the exact sealed payload at
// this one key. No other alias, including a sibling slot, is exempt.
pub(super) fn check_exclusive_except_storage(
    state: &ResourceState,
    id: AbstractAllocationId,
    binding: Option<PredicateBinding>,
    pointer: AbstractPointer,
    slot: Option<(AbstractAllocationId, ResourcePayloadKey)>,
) -> Result<(), PredicateError> {
    if state.values.iter().any(|(v, value)| Some(*v) != binding.map(|b| b.permission) && matches!(value,
        AbstractValue::Permission(p) if p.availability() != PermissionAvailability::Consumed
            && (p.provenance() == pointer.provenance() || p.provenance() == AbstractProvenance::Unknown)))
    { return Err(PredicateError::AliasedAuthority); }
    if !state.loan_precision_losses.is_empty()
        || state.loans.values().any(|l| {
            (l.activity() != LoanActivity::Ended || !l.authorities().is_empty())
                && (l.provenance() == pointer.provenance()
                    || l.provenance() == AbstractProvenance::Unknown)
        })
    {
        return Err(PredicateError::Borrowed);
    }
    if state.allocations.iter().any(|(storage, a)| {
        a.object_state()
            .resource_payloads()
            .iter()
            .any(|(key, p)| match p {
                MovePathState::Moved => false,
                MovePathState::Unknown => true,
                MovePathState::Available(_) if slot == Some((*storage, *key)) && *storage != id => {
                    false
                }
                MovePathState::Available(p) => {
                    *storage == id
                        || p.pointer().provenance() == pointer.provenance()
                        || p.pointer().provenance() == AbstractProvenance::Unknown
                }
            })
    }) {
        return Err(PredicateError::UnsupportedStorage);
    }
    Ok(())
}

/// Authority facts shared by available heads and sealed package carriers.
/// Separation from other owners is checked by the corresponding adapter.
pub(super) fn check_node_owner(
    state: &ResourceState,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    pointer: AbstractPointer,
    permission: AbstractPermission,
    availability: PermissionAvailability,
) -> Result<AbstractAllocationId, PredicateError> {
    let AbstractProvenance::Known(id) = pointer.provenance() else {
        return Err(PredicateError::MissingAuthority);
    };
    let shape = memory
        .object_shape(access)
        .map_err(|_| PredicateError::InvalidDefinition)?;
    let whole =
        ByteRange::new(0, shape.size_bytes()).map_err(|_| PredicateError::InvalidDefinition)?;
    if pointer.offset_bytes().exact_value() != Some(0)
        || pointer.memory_access().is_some_and(|found| found != access)
        || !ResourceState::stable_loop_value(AbstractValue::Pointer(pointer))
        || permission.provenance() != pointer.provenance()
        || permission.range() != AbstractByteRange::Exact(whole)
        || permission.availability() != availability
        || permission.authority() != PermissionAuthority::Owner
        || permission.access() != AccessPermission::Write
        || permission.free_capability() != FreeCapability::Yes
    {
        return Err(PredicateError::MissingAuthority);
    }
    let allocation = state
        .allocation(id)
        .ok_or(PredicateError::UnprovedRepresentation)?;
    let alignment = memory
        .layout(access.layout)
        .ok_or(PredicateError::InvalidDefinition)?
        .alignment;
    if allocation.size_bytes() != shape.size_bytes()
        || allocation.alignment().bytes() < alignment
        || pointer.alignment().bytes() < alignment
        || allocation.liveness() != LivenessState::Live
        || allocation.ownership() != OwnershipState::Owned
    {
        return Err(PredicateError::UnprovedRepresentation);
    }
    Ok(id)
}
