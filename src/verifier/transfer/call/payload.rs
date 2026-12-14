//! Shared checks for call arguments, returned fields and SSA reference exports.
use super::super::{PermissionAvailability, combine_checks, combine_pair, initialization_status};
use super::{
    AbstractAllocation, AbstractAllocationId, AbstractProvenance, AbstractValue, AccessPermission,
    BTreeSet, ByteRange, FreeCapability, InitializationRequirement, LoanActivity, MovePathState,
    ObligationStatus, PermissionAuthority, ResourceFailure, ResourcePayloadKey, ResourceState,
    TypedResourcePayload, VirLoanKind, VirMemoryAccess, VirMemorySchema, VirPointerKind,
    VirValueId, combine_statuses, exact_abstract_range, memory_access_status,
    object_drop_payload_check, owned_resource_pointee,
};

/// An aggregate field loan cannot transfer nested authority. Raw address
/// bytes carry no authority and need no separate mapping on either boundary.
pub(super) fn plain_referent(shape: &crate::VirObjectShape) -> bool {
    shape.variants().is_empty()
        && shape
            .resource_leaves()
            .iter()
            .all(|leaf| leaf.kind() == VirPointerKind::Raw)
}

/// Check only the requested bytes. Owners require the whole allocation;
/// references require the typed value ranges, not padding. A predicate covers
/// these two facts only, never layout, authority, provenance or nested resources.
fn value_checks(allocation: &AbstractAllocation, bytes: ByteRange) -> [ObligationStatus; 2] {
    let initialized = initialization_status(
        allocation.initialization().classify(bytes),
        InitializationRequirement::Initialized,
    );
    let valid = allocation.valid_value_bytes();
    let validity = if valid.contains(bytes) {
        ObligationStatus::Proven
    } else if valid.is_precise() {
        ObligationStatus::Refuted
    } else {
        ObligationStatus::Unknown
    };
    [initialized, validity]
}

pub(in crate::verifier) fn aggregate_payload_check(
    state: &ResourceState,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    payload: Option<&MovePathState>,
    storage: Option<(AbstractAllocationId, u64)>,
    predicate_payloads: &BTreeSet<AbstractAllocationId>,
) -> (ObligationStatus, ResourceFailure) {
    match payload {
        Some(MovePathState::Available(payload)) => check_available_payload(
            state,
            memory,
            access,
            payload,
            storage.map(|(id, offset)| (id, ResourcePayloadKey::new(offset, access))),
            matches!(payload.pointer().provenance(), AbstractProvenance::Known(id) if predicate_payloads.contains(&id)),
        ),
        Some(MovePathState::Moved) => (ObligationStatus::Refuted, ResourceFailure::PayloadMoved),
        Some(MovePathState::Unknown) => {
            (ObligationStatus::Unknown, ResourceFailure::PayloadUnknown)
        }
        None => (ObligationStatus::Unknown, ResourceFailure::PayloadLocation),
    }
}

pub(in crate::verifier) fn aggregate_abi_payload_status(
    state: &ResourceState,
    memory: &VirMemorySchema,
    resource_access: VirMemoryAccess,
    payload: &TypedResourcePayload,
    storage: Option<(AbstractAllocationId, ResourcePayloadKey)>,
    predicate: bool,
) -> ObligationStatus {
    check_available_payload(state, memory, resource_access, payload, storage, predicate).0
}

fn check_available_payload(
    state: &ResourceState,
    memory: &VirMemorySchema,
    resource_access: VirMemoryAccess,
    payload: &TypedResourcePayload,
    storage: Option<(AbstractAllocationId, ResourcePayloadKey)>,
    predicate: bool,
) -> (ObligationStatus, ResourceFailure) {
    use ResourceFailure as F;
    if matches!(
        memory.kind(resource_access.ty),
        Some(crate::VirMemoryTypeKind::Pointer {
            kind: VirPointerKind::Reference,
            ..
        })
    ) {
        return (
            aggregate_reference_payload_status(
                state,
                memory,
                resource_access,
                payload,
                storage.map(|(allocation, payload)| {
                    crate::verifier::resource::AbstractLoanAuthority::stored(allocation, payload)
                }),
                predicate,
            ),
            F::PayloadReference,
        );
    }
    let Ok(pointee) = owned_resource_pointee(memory, resource_access) else {
        return (ObligationStatus::Refuted, F::PayloadLayout);
    };
    let Some(expected_layout) = memory
        .layout(pointee.layout)
        .filter(|layout| layout.ty == pointee.ty)
    else {
        return (ObligationStatus::Refuted, F::PayloadLayout);
    };
    let AbstractProvenance::Known(allocation_id) = payload.pointer().provenance() else {
        return (ObligationStatus::Unknown, F::PayloadProvenance);
    };
    let Some(allocation) = state.allocation(allocation_id) else {
        return (ObligationStatus::Unknown, F::PayloadAllocation);
    };
    let Ok(whole) = ByteRange::new(0, allocation.size_bytes()) else {
        return (ObligationStatus::Refuted, F::PayloadLayout);
    };
    let [initialized, valid] = if predicate {
        [ObligationStatus::Proven; 2]
    } else {
        value_checks(allocation, whole)
    };
    combine_checks([
        object_drop_payload_check(state, payload),
        (
            memory_access_status(payload.pointer().memory_access(), pointee),
            F::PayloadAccess,
        ),
        (
            if allocation.size_bytes() == expected_layout.size_bytes
                && allocation.alignment().bytes() >= expected_layout.alignment
            {
                ObligationStatus::Proven
            } else {
                ObligationStatus::Refuted
            },
            F::PayloadLayout,
        ),
        (initialized, F::PayloadInitialization),
        (valid, F::PayloadValidity),
    ])
}

/// The same typed value guarantee applies when a field loan leaves in SSA.
pub(in crate::verifier) fn reference_ssa_export_status(
    state: &ResourceState,
    memory: &VirMemorySchema,
    reference: VirMemoryAccess,
    pointer: VirValueId,
    permission: VirValueId,
) -> ObligationStatus {
    let (Some(AbstractValue::Pointer(pointer)), Some(AbstractValue::Permission(value))) =
        (state.value(pointer), state.value(permission))
    else {
        return ObligationStatus::Refuted;
    };
    aggregate_reference_payload_status(
        state,
        memory,
        reference,
        &TypedResourcePayload::new(*pointer, *value),
        Some(crate::verifier::resource::AbstractLoanAuthority::value(
            permission,
        )),
        false,
    )
}

/// A reference crossing an aggregate interface retains its actual stored loan.
/// No address equality, owner fallback, or predicate initialization guarantee
/// can manufacture the missing authority.
fn aggregate_reference_payload_status(
    state: &ResourceState,
    memory: &VirMemorySchema,
    reference: VirMemoryAccess,
    payload: &TypedResourcePayload,
    carrier: Option<crate::verifier::resource::AbstractLoanAuthority>,
    predicate: bool,
) -> ObligationStatus {
    use crate::verifier::LivenessState;
    use crate::verifier::resource::AbstractLoanAuthority;
    let Some(crate::VirMemoryTypeKind::Pointer {
        kind: VirPointerKind::Reference,
        pointee,
        mutability,
    }) = memory.kind(reference.ty)
    else {
        return ObligationStatus::Refuted;
    };
    let Some(pointee) = memory.access(*pointee) else {
        return ObligationStatus::Refuted;
    };
    let Ok(shape) = memory.object_shape(pointee) else {
        return ObligationStatus::Refuted;
    };
    // Nested resource guarantees need their own interface transfer.
    if !memory.resolves_access(reference) || !plain_referent(&shape) {
        return ObligationStatus::Refuted;
    }
    let Some(carrier) = carrier else {
        return ObligationStatus::Unknown;
    };
    let carrier_valid = match carrier {
        AbstractLoanAuthority::Stored {
            allocation: storage,
            payload: key,
        } => {
            key.access() == reference
                && state.allocation(storage).is_some_and(|container| {
                    container.liveness() == LivenessState::Live
                        && container.resource_payload(key)
                            == MovePathState::Available(Box::new(*payload))
                        && memory.layout(reference.layout).is_some_and(|layout| {
                            key.offset_bytes()
                                .checked_add(layout.size_bytes)
                                .is_some_and(|end| end <= container.size_bytes())
                        })
                })
        }
        AbstractLoanAuthority::Value(value) => {
            matches!(state.value(value), Some(AbstractValue::Permission(p)) if *p == payload.permission())
        }
    };
    let permission = payload.permission();
    let pointer = payload.pointer();
    let PermissionAuthority::Loan(id) = permission.authority() else {
        return ObligationStatus::Refuted;
    };
    let Some(loan) = state.loan(id) else {
        return ObligationStatus::Refuted;
    };
    let (kind, access) = if *mutability == crate::VirMutability::Const {
        (VirLoanKind::Shared, AccessPermission::Read)
    } else {
        (VirLoanKind::Mutable, AccessPermission::Write)
    };
    if !carrier_valid
        || loan.activity() != LoanActivity::Active
        || loan.kind() != kind
        || !loan.authorities().contains(&carrier)
        || (kind == VirLoanKind::Mutable && loan.authorities().len() != 1)
        || !loan.authorities().iter().all(|authority| match *authority {
            AbstractLoanAuthority::Value(value) => {
                state.value(value) == Some(&AbstractValue::Permission(permission))
            }
            AbstractLoanAuthority::Stored {
                allocation,
                payload,
            } => state.allocation(allocation).is_some_and(|object| {
                object.liveness() == LivenessState::Live
                    && matches!(object.resource_payload(payload), MovePathState::Available(value)
                            if value.permission() == permission)
            }),
        })
        || permission.availability() != PermissionAvailability::Available
        || permission.free_capability() != FreeCapability::No
        || permission.access() != access
        || permission.provenance() != loan.provenance()
        || pointer.provenance() != loan.provenance()
        || permission.range() != loan.actual_range()
        || state
            .loans()
            .values()
            .any(|child| child.parent() == Some(id) && child.activity() != LoanActivity::Ended)
    {
        return ObligationStatus::Refuted;
    }
    let AbstractProvenance::Known(referent) = pointer.provenance() else {
        return ObligationStatus::Unknown;
    };
    let Some(allocation) = state.allocation(referent) else {
        return ObligationStatus::Unknown;
    };
    let (Some(offset), Some(range)) = (
        pointer.offset_bytes().exact_value(),
        exact_abstract_range(permission.range()),
    ) else {
        return ObligationStatus::Unknown;
    };
    let Some(end) = offset.checked_add(shape.size_bytes()) else {
        return ObligationStatus::Refuted;
    };
    let Ok(object) = ByteRange::new(offset, end) else {
        return ObligationStatus::Refuted;
    };
    if allocation.liveness() != LivenessState::Live
        || end > allocation.size_bytes()
        || range.end() > allocation.size_bytes()
        || !range.contains(object)
        || offset % shape.alignment() != 0
        || allocation.alignment().bytes() < shape.alignment()
    {
        return ObligationStatus::Refuted;
    }
    let domain = match pointer.domain() {
        crate::VirPointerDomain::Allocation => ObligationStatus::Proven,
        crate::VirPointerDomain::Restricted(domain) => match exact_abstract_range(domain) {
            Some(domain) if domain.contains(object) => ObligationStatus::Proven,
            Some(_) => ObligationStatus::Refuted,
            None => ObligationStatus::Unknown,
        },
        crate::VirPointerDomain::Unknown => ObligationStatus::Unknown,
    };
    let mut status = combine_pair(
        memory_access_status(pointer.memory_access(), pointee),
        domain,
    );
    if !predicate {
        for bytes in shape.value_bytes() {
            let (Some(start), Some(end)) = (
                offset.checked_add(bytes.start_bytes()),
                offset.checked_add(bytes.end_bytes()),
            ) else {
                return ObligationStatus::Refuted;
            };
            let Ok(bytes) = ByteRange::new(start, end) else {
                return ObligationStatus::Refuted;
            };
            status = combine_pair(status, combine_statuses(value_checks(allocation, bytes)));
        }
    }
    status
}
