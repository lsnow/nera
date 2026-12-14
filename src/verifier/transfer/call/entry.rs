//! Atomic installation of aggregate parameter and opaque result payloads.
use super::{
    AbstractAllocation, AbstractAllocationId, AbstractByteRange, AbstractLoan, AbstractPermission,
    AbstractPointer, AbstractProvenance, AbstractValue, AccessPermission, BTreeMap, ByteRange,
    FreeCapability, GuaranteedAlignment, LoanActivity, MovePathState, PermissionAuthority,
    ResourcePayloadKey, ResourceState, TransferError, TypedResourcePayload, U64Interval,
    VirLoanKind, VirMemoryAccess, VirMemorySchema, VirPointerKind, VirRegionId, VirType,
    VirValueId, abstract_value_type, owned_resource_pointee, payload::plain_referent,
};

/// Checked loan mapping supplied at entry, never synthesized for opaque results.
#[derive(Clone, Copy)]
pub(in crate::verifier) struct AggregateEntryLoan {
    pub region: crate::VirBorrowRegionId,
    pub loan: crate::VirLoanId,
    pub initialized: bool,
}

/// Install one variant-free aggregate into caller-owned storage. An unavailable
/// mapping returns `false` without publishing any earlier leaf or fresh owner.
pub(in crate::verifier) fn install_aggregate_parameter_payloads(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    storage_pointer: VirValueId,
    access: VirMemoryAccess,
    loans: &BTreeMap<ResourcePayloadKey, AggregateEntryLoan>,
    payload_id: impl FnMut(u32) -> AbstractAllocationId,
) -> Result<bool, TransferError> {
    // An unavailable mapping is a rejection too, even if some earlier
    // leaves installed owners. Keep it distinct from a malformed transfer.
    enum Rejection {
        Unavailable,
        Transfer(TransferError),
    }
    match state.try_update(|next| {
        match install_aggregate_abi_payloads_inner(
            next,
            memory,
            storage_pointer,
            access,
            loans,
            payload_id,
        ) {
            Ok(true) => Ok(()),
            Ok(false) => Err(Rejection::Unavailable),
            Err(error) => Err(Rejection::Transfer(error)),
        }
    }) {
        Ok(()) => Ok(true),
        Err(Rejection::Unavailable) => Ok(false),
        Err(Rejection::Transfer(error)) => Err(error),
    }
}

pub(in crate::verifier) fn install_aggregate_abi_payloads(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    storage_pointer: VirValueId,
    access: VirMemoryAccess,
    payload_id: impl FnMut(u32) -> AbstractAllocationId,
) -> Result<bool, TransferError> {
    // A type-only fallback can introduce existential owners, but cannot
    // invent a returned loan. Reference results need a checked body summary
    // mapping the actual input authority to its output carrier.
    if memory
        .object_shape(access)
        .map_err(|_| TransferError::InvalidValidatedMemoryAccess(access))?
        .resource_leaves()
        .iter()
        .any(|leaf| leaf.kind() == VirPointerKind::Reference)
    {
        return Ok(false);
    }
    install_aggregate_parameter_payloads(
        state,
        memory,
        storage_pointer,
        access,
        &BTreeMap::new(),
        payload_id,
    )
}

fn install_aggregate_abi_payloads_inner(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    storage_pointer: VirValueId,
    access: VirMemoryAccess,
    loans: &BTreeMap<ResourcePayloadKey, AggregateEntryLoan>,
    mut payload_id: impl FnMut(u32) -> AbstractAllocationId,
) -> Result<bool, TransferError> {
    let shape = memory
        .object_shape(access)
        .map_err(|_| TransferError::InvalidValidatedMemoryAccess(access))?;
    if !shape.variants().is_empty()
        || shape.resource_leaves().is_empty()
        || !shape.resource_leaves().iter().all(|leaf| {
            matches!(leaf.kind(), VirPointerKind::Own | VirPointerKind::Raw)
                || (leaf.kind() == VirPointerKind::Reference
                    && loans.contains_key(&ResourcePayloadKey::new(
                        leaf.bytes().start_bytes(),
                        leaf.access(),
                    )))
        })
        || shape
            .resource_leaves()
            .iter()
            .filter(|leaf| leaf.kind() == VirPointerKind::Reference)
            .count()
            != loans.len()
    {
        return Err(TransferError::InvalidValidatedMemoryAccess(access));
    }
    let pointer = match state.value(storage_pointer).copied() {
        Some(AbstractValue::Pointer(pointer)) => pointer,
        Some(value) => {
            return Err(TransferError::AbstractValueTypeMismatch {
                value: storage_pointer,
                expected: VirType::Pointer { access },
                found: abstract_value_type(value),
            });
        }
        None => return Ok(false),
    };
    let (AbstractProvenance::Known(storage), Some(base)) =
        (pointer.provenance(), pointer.offset_bytes().exact_value())
    else {
        return Ok(false);
    };
    let Some(object) = state.allocation(storage) else {
        return Ok(false);
    };
    if object.liveness() != crate::verifier::LivenessState::Live
        || base
            .checked_add(shape.size_bytes())
            .is_none_or(|end| end > object.size_bytes())
    {
        return Ok(false);
    }
    // Entry/fallback facts may fill an unknown or moved leaf, never overwrite
    // a live payload and discard the resource it still owns.
    for leaf in shape.resource_leaves() {
        let offset = base
            .checked_add(leaf.bytes().start_bytes())
            .ok_or(TransferError::InvalidDerivedRange)?;
        if matches!(
            object.resource_payload(ResourcePayloadKey::new(offset, leaf.access())),
            MovePathState::Available(_)
        ) {
            return Ok(false);
        }
    }
    let mut payloads = Vec::with_capacity(shape.resource_leaves().len());
    for (index, leaf) in shape.resource_leaves().iter().enumerate() {
        // Raw links are initialized address bytes, never owned/borrowed
        // capabilities. Keep canonical ordinals for the actual resources.
        if leaf.kind() == VirPointerKind::Raw {
            continue;
        }
        let index = u32::try_from(index).map_err(|_| TransferError::InvalidDerivedRange)?;
        let borrowed = loans.get(&ResourcePayloadKey::new(
            leaf.bytes().start_bytes(),
            leaf.access(),
        ));
        let pointee = if borrowed.is_some() {
            leaf.pointee_access()
        } else {
            owned_resource_pointee(memory, leaf.access())?
        };

        let layout = memory
            .layout(pointee.layout)
            .filter(|layout| layout.ty == pointee.ty && layout.size_bytes != 0)
            .ok_or(TransferError::InvalidValidatedMemoryAccess(pointee))?;
        let allocation_id = payload_id(index);
        let mut allocation = if borrowed.is_some() {
            AbstractAllocation::new_local(layout.size_bytes, layout.alignment)?
        } else {
            AbstractAllocation::new(VirRegionId::new(0), layout.size_bytes, layout.alignment)?
        };
        let whole =
            ByteRange::new(0, layout.size_bytes).map_err(|_| TransferError::InvalidDerivedRange)?;
        if let Some(binding) = borrowed {
            let referent = memory
                .object_shape(pointee)
                .map_err(|_| TransferError::InvalidValidatedMemoryAccess(pointee))?;
            if !plain_referent(&referent) {
                return Err(TransferError::InvalidValidatedMemoryAccess(pointee));
            }
            if binding.initialized {
                for bytes in referent.value_bytes() {
                    let bytes = ByteRange::new(bytes.start_bytes(), bytes.end_bytes())
                        .map_err(|_| TransferError::InvalidDerivedRange)?;
                    allocation.mark_initialized(bytes)?;
                    allocation.mark_valid(bytes)?;
                }
            } else {
                allocation.forget_initialization(whole)?;
            }
        } else {
            allocation.mark_initialized(whole)?;
            allocation.mark_valid(whole)?;
        }
        state.introduce_allocation_instance(allocation_id, allocation)?;
        let provenance = AbstractProvenance::Known(allocation_id);
        let mut pointer = AbstractPointer::new(
            provenance,
            U64Interval::exact(0),
            GuaranteedAlignment::new(layout.alignment)
                .map_err(|_| TransferError::InvalidValidatedAlignment(layout.alignment))?,
        )
        .with_memory_access(Some(pointee));
        let mut permission = AbstractPermission::new(
            provenance,
            AbstractByteRange::Exact(whole),
            AccessPermission::Write,
            FreeCapability::Yes,
        );
        let offset = base
            .checked_add(leaf.bytes().start_bytes())
            .ok_or(TransferError::InvalidDerivedRange)?;
        if let Some(binding) = borrowed {
            let kind = if leaf.mutability() == crate::VirMutability::Const {
                VirLoanKind::Shared
            } else {
                VirLoanKind::Mutable
            };
            permission = AbstractPermission::new(
                provenance,
                AbstractByteRange::Exact(whole),
                if kind == VirLoanKind::Shared {
                    AccessPermission::Read
                } else {
                    AccessPermission::Write
                },
                FreeCapability::No,
            )
            .with_authority(PermissionAuthority::Loan(binding.loan));
            pointer = pointer
                .with_paths(crate::VirPointerPaths::root(pointee))
                .with_domain(crate::VirPointerDomain::Restricted(
                    AbstractByteRange::Exact(whole),
                ));
            let mut loan = AbstractLoan::new(
                provenance,
                whole,
                kind,
                binding.region,
                None,
                LoanActivity::Active,
            )
            .with_footprint(Some(crate::verifier::MemoryFootprint {
                provenance,
                access: pointee,
                stride_bytes: layout.size_bytes,
                range: AbstractByteRange::Exact(whole),
                envelope: whole,
            }));
            loan.add_stored_authority(storage, ResourcePayloadKey::new(offset, leaf.access()));
            state.define_loan(binding.loan, loan)?;
        }
        payloads.push((
            ResourcePayloadKey::new(offset, leaf.access()),
            MovePathState::available(TypedResourcePayload::new(pointer, permission)),
        ));
    }
    let Some(storage) = state.allocation_mut(storage) else {
        return Ok(false);
    };
    for (key, payload) in payloads {
        if !storage.set_resource_payload(key, payload)? {
            return Ok(false);
        }
    }
    Ok(true)
}
