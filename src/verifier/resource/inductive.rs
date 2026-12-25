//! Inductive resource adapters. Branch preflight is read-only; the empty and
//! step modules separately commit checked ledger/authority transitions. Pure
//! definition and branch reasoning remains in predicate_logic::inductive.
use super::*;
use crate::predicate_logic::{
    AffineValue, LogicBudget, LogicError, LogicType, LogicValue, ObservationTime, TypedLogicValue,
    inductive::{evaluation::*, *},
};
use crate::{VirMemorySchema, VirMemoryTypeKind, VirType, VirValue};
mod action;
mod attachment;
mod borrow;
pub mod boundary;
mod carrier;
mod checked_borrow;
mod cleanup;
mod closed;
pub(in crate::verifier) mod composition;
mod contents;
mod cursor;
pub(super) use cursor::CursorReservation;
pub mod decomposition;
mod empty;
pub mod extraction;
mod handoff;
pub use handoff::{SegmentHandoff, transfer_segment_head};
mod instance;
mod join;
mod loops;
mod opaque;
pub use opaque::retirement::{HeadRetirement, ResidualSegment, replay_head_retirement};
mod package;
pub(in crate::verifier) mod relink;
mod scalar;
pub mod transform;
pub use scalar::ScalarIdentity;
mod step;
mod storage;
mod witness;
pub use action::{
    ActionCarrier, InductiveAction, InductiveActionKind, transfer_action, transfer_located_action,
};
pub use cleanup::{InductiveOpeningId, TailDisposition};
pub use empty::{EmptyEffect, transfer_empty};
pub use instance::{InductiveInstance, InductiveInstanceId, InductiveResourceDefinition};
pub use step::{StepEffect, transfer_step};
pub use witness::InductiveWitnessReference;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BranchAtom {
    Historical(ScalarIdentity),
    Value(VirValueId),
    Field {
        allocation: AbstractAllocationId,
        offset: u64,
        access: VirMemoryAccess,
    },
}
pub type ActualBranchValue = BranchValue<VirMemoryAccess, BranchAtom, AbstractPointer>;
pub type ActualBranchEvaluation = BranchEvaluation<VirMemoryAccess, BranchAtom, AbstractPointer>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InductiveCheckError {
    Definition(DefinitionError),
    Branch(BranchError),
    Resource(PredicateError),
    Arguments,
}

#[derive(Debug)]
pub struct BranchRequest<'a> {
    pub definition: &'a InductiveDefinition<VirMemoryAccess>,
    pub branch: BranchId,
    /// Typed SSA declarations from the caller's validated IR, in source order.
    pub parameters: &'a [VirValue],
    pub witnesses: &'a [Option<VirValue>],
    /// The actual exclusive owner, not just a raw address with the same value.
    pub head: Option<PredicateBinding>,
}

/// Checks one branch against the current resource state. The returned child
/// arguments are observations; matching and consuming a real tail is separate.
/// Callers must not cache this result across writes or use it as a certificate.
pub fn check_branch(
    state: &ResourceState,
    memory: &VirMemorySchema,
    request: &BranchRequest<'_>,
    budget: &mut LogicBudget,
) -> Result<ActualBranchEvaluation, InductiveCheckError> {
    check_branch_with_witnesses(state, memory, request, None, budget)
}

// A stored existential is a frozen value, not a new default observation. This
// private path is used only after the instance and its carrier are checked.
fn check_branch_with_witnesses(
    state: &ResourceState,
    memory: &VirMemorySchema,
    request: &BranchRequest<'_>,
    frozen: Option<&InductiveInstance>,
    budget: &mut LogicBudget,
) -> Result<ActualBranchEvaluation, InductiveCheckError> {
    check_branch_inputs(state, memory, request, frozen, None, budget)
}

fn check_branch_inputs(
    state: &ResourceState,
    memory: &VirMemorySchema,
    request: &BranchRequest<'_>,
    frozen: Option<&InductiveInstance>,
    opened: Option<&[Option<instance::Argument>]>,
    budget: &mut LogicBudget,
) -> Result<ActualBranchEvaluation, InductiveCheckError> {
    memory
        .validate()
        .map_err(|_| InductiveCheckError::Resource(PredicateError::InvalidDefinition))?;
    let schema = crate::vir::inductive_schema::Schema(memory);
    let shape = request
        .definition
        .validate(&schema, budget)
        .map_err(InductiveCheckError::Definition)?;
    let body = match request.branch {
        BranchId::Base => &request.definition.base,
        BranchId::Step => &request.definition.step,
    };
    if request.parameters.len() != request.definition.parameters.len()
        || request.witnesses.len() != body.witnesses.len()
    {
        return Err(InductiveCheckError::Arguments);
    }
    let parameters = request
        .parameters
        .iter()
        .zip(&request.definition.parameters)
        .map(|(v, p)| actual(state, *v, p.ty))
        .collect::<Result<Vec<_>, _>>()?;
    let mut witnesses = request
        .witnesses
        .iter()
        .zip(&body.witnesses)
        .map(|(v, w)| v.map(|v| actual(state, v, w.binder.ty)).transpose())
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(opened) = opened {
        if opened.len() != witnesses.len() {
            return Err(InductiveCheckError::Arguments);
        }
        budget
            .charge(opened.len())
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        for (actual, supplied) in witnesses.iter_mut().zip(opened) {
            if let Some(supplied) = supplied {
                if actual.is_some() {
                    return Err(InductiveCheckError::Arguments);
                }
                *actual = Some(witness::value(supplied, budget)?);
            }
        }
    }
    if let Some(frozen) = frozen {
        witnesses = witness::restore(&frozen.witnesses, witnesses, budget)?;
    }
    let head = match (request.branch, request.head) {
        (BranchId::Base, None) => None,
        (BranchId::Step, Some(binding))
            if binding.pointer == request.parameters[shape.root as usize].id =>
        {
            Some(
                check_head(state, memory, shape.pointee, binding)
                    .map_err(InductiveCheckError::Resource)?,
            )
        }
        _ => return Err(InductiveCheckError::Arguments),
    };
    let observations = Observations {
        state,
        memory,
        shape: &shape,
        head,
        retired_back_link: frozen.and_then(|record| {
            let retired = record.construction.step()?.retired_predecessor?;
            let segment =
                crate::predicate_logic::auxiliary::induction::segment_shape(request.definition)?;
            Some((segment.back_field?, retired))
        }),
    };
    request
        .definition
        .evaluate_branch(
            &schema,
            request.branch,
            &parameters,
            &witnesses,
            &observations,
            budget,
        )
        .map_err(InductiveCheckError::Branch)
}

fn actual(
    state: &ResourceState,
    value: VirValue,
    ty: LogicType<VirMemoryAccess>,
) -> Result<ActualBranchValue, InductiveCheckError> {
    match (ty, value.ty, state.value(value.id).copied()) {
        (
            LogicType::Address(pointee),
            VirType::Pointer { access },
            Some(AbstractValue::Pointer(pointer)),
        ) if pointee == access => Ok(BranchValue::Address {
            pointee,
            value: pointer,
        }),
        (LogicType::U64 | LogicType::Usize, VirType::U64, Some(v @ AbstractValue::U64(_)))
        | (LogicType::Bool, VirType::Bool, Some(v @ AbstractValue::Bool(_))) => scalar::observe(
            ty,
            v,
            state.word_origin(value.id),
            state.bool_origin(value.id),
            BranchAtom::Value(value.id),
        )
        .map(BranchValue::Scalar)
        .map_err(|_| InductiveCheckError::Arguments),
        _ => Err(InductiveCheckError::Arguments),
    }
}

/// Owns(root) preflight for this profile: whole, live, initialized, uniquely
/// held heap storage. Loan/package transfer is deliberately not inferred here.
fn check_head(
    state: &ResourceState,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    binding: PredicateBinding,
) -> Result<AbstractAllocationId, PredicateError> {
    let id = check_head_owner(state, memory, access, binding)?;
    check_node_initialized(state, id)?;
    Ok(id)
}

fn check_node_initialized(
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
fn check_head_owner(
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

fn check_exclusive(
    state: &ResourceState,
    id: AbstractAllocationId,
    binding: Option<PredicateBinding>,
    pointer: AbstractPointer,
) -> Result<(), PredicateError> {
    check_exclusive_except_storage(state, id, binding, pointer, None)
}

// A stored carrier must independently prove the exact sealed payload at
// this one key. No other alias, including a sibling slot, is exempt.
fn check_exclusive_except_storage(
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
fn check_node_owner(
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

struct Observations<'a> {
    state: &'a ResourceState,
    memory: &'a VirMemorySchema,
    shape: &'a ConstructorShape<VirMemoryAccess>,
    head: Option<AbstractAllocationId>,
    retired_back_link: Option<(u32, AbstractAllocationId)>,
}

fn current_address_equality(
    state: &ResourceState,
    a: AbstractPointer,
    b: AbstractPointer,
) -> Option<bool> {
    state.observed_address_equality(a, b).or_else(|| {
        // Live interiors of distinct allocations cannot coincide. Raw labels
        // alone (including dead or one-past values) establish no such fact.
        let live = |p: AbstractPointer| {
            let AbstractProvenance::Known(id) = p.provenance() else {
                return None;
            };
            let allocation = state.allocation(id)?;
            (allocation.liveness() == LivenessState::Live
                && p.offset_bytes().upper() < allocation.size_bytes())
            .then_some(id)
        };
        (live(a)? != live(b)?).then_some(false)
    })
}
impl BranchObservations<VirMemoryAccess, BranchAtom, AbstractPointer> for Observations<'_> {
    fn null(&self, _: VirMemoryAccess) -> AbstractPointer {
        AbstractPointer::null()
    }
    fn address_equal(&self, a: &AbstractPointer, b: &AbstractPointer) -> Option<bool> {
        current_address_equality(self.state, *a, *b)
    }

    fn address_field(&self, root: u32, field: u32) -> Result<ActualBranchValue, LogicError> {
        let id = self
            .head
            .filter(|_| root == self.shape.root)
            .ok_or(LogicError::Unbound)?;
        let (pointee, cell, access) = self.address_cell(field)?;
        let address = self
            .state
            .allocation(id)
            .and_then(|a| a.address_content(cell, access))
            .ok_or(LogicError::Unproved)?;
        if let AbstractProvenance::Known(target) = address.provenance() {
            let allocation = self.state.allocation(target).ok_or(LogicError::Unproved)?;
            // Only replay the exact back-link equality of a retained step.
            // Never follow this pointer, infer separation, or authorize a load
            // from the dead predecessor. The live head supplied the field.
            if allocation.liveness() != LivenessState::Live
                && !(self.retired_back_link == Some((field, target))
                    && allocation.liveness() == LivenessState::Dead
                    && allocation.ownership() == OwnershipState::Unowned
                    && address.offset_bytes() == U64Interval::exact(0))
            {
                return Err(LogicError::Unproved);
            }
        }
        Ok(BranchValue::Address {
            pointee,
            value: address,
        })
    }

    fn scalar_field(
        &self,
        root: u32,
        offset: u64,
        access: VirMemoryAccess,
        time: ObservationTime,
    ) -> Result<TypedLogicValue<VirMemoryAccess, BranchAtom, ()>, LogicError> {
        self.observe_scalar(root, offset, access, time)
    }
}

impl Observations<'_> {
    fn address_cell(
        &self,
        field: u32,
    ) -> Result<(VirMemoryAccess, ByteRange, VirMemoryAccess), LogicError> {
        let schema = crate::vir::inductive_schema::Schema(self.memory);
        let pointee = schema
            .raw_field(self.shape.pointee, field)
            .ok_or(LogicError::TypeMismatch)?;
        let VirMemoryTypeKind::Struct { fields } = self
            .memory
            .kind(self.shape.pointee.ty)
            .ok_or(LogicError::Unbound)?
        else {
            return Err(LogicError::TypeMismatch);
        };
        let field = self
            .memory
            .field(*fields.get(field as usize).ok_or(LogicError::Unbound)?)
            .ok_or(LogicError::Unbound)?;
        let layout = self
            .memory
            .layout(self.shape.pointee.layout)
            .ok_or(LogicError::Unbound)?;
        let offset = layout
            .fields
            .iter()
            .find(|f| f.field == field.id)
            .ok_or(LogicError::Unbound)?
            .offset_bytes;
        let ty = self
            .memory
            .types
            .get(field.ty.index())
            .ok_or(LogicError::Unbound)?;
        let access = VirMemoryAccess::new(field.ty, ty.layout);
        let size = self
            .memory
            .layout(ty.layout)
            .ok_or(LogicError::Unbound)?
            .size_bytes;
        let cell =
            ByteRange::from_start_and_length(offset, size).map_err(|_| LogicError::Unbound)?;
        Ok((pointee, cell, access))
    }
    fn observe_scalar(
        &self,
        root: u32,
        offset: u64,
        access: VirMemoryAccess,
        time: ObservationTime,
    ) -> Result<TypedLogicValue<VirMemoryAccess, BranchAtom, ()>, LogicError> {
        let id = self
            .head
            .filter(|_| root == self.shape.root && time == ObservationTime::Current)
            .ok_or(LogicError::Unbound)?;
        let schema = crate::vir::inductive_schema::Schema(self.memory);
        let ty = schema
            .scalar_field(self.shape.pointee, offset, access)
            .ok_or(LogicError::TypeMismatch)?;
        let size = self
            .memory
            .layout(access.layout)
            .ok_or(LogicError::Unbound)?
            .size_bytes;
        let cell =
            ByteRange::from_start_and_length(offset, size).map_err(|_| LogicError::Unbound)?;
        let value = self
            .state
            .allocation(id)
            .and_then(|a| a.scalar_content(cell, access))
            .unwrap_or(match ty {
                LogicType::Bool => AbstractValue::Bool(AbstractBool::Unknown),
                _ => AbstractValue::U64(U64Interval::unknown()),
            });
        scalar::observe(
            ty,
            value,
            self.state
                .allocation(id)
                .and_then(|a| a.scalar_origin(cell, access)),
            self.state
                .allocation(id)
                .and_then(|a| a.bool_origin(cell, access)),
            BranchAtom::Field {
                allocation: id,
                offset,
                access,
            },
        )
    }
}

#[cfg(test)]
mod tests;
