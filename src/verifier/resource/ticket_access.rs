//! Optional guard audit for read-only, fixed-array coordinate consumers.
//! Field roles are a specification, not assumptions. Every protected load must
//! be reached through real runtime comparisons and an independent receiver loan.
use super::*;
use crate::{
    VirAbiValue, VirBasicBlock, VirBlockId, VirBlockTarget, VirConstant, VirFieldId, VirFunction,
    VirFunctionId, VirInstruction as I, VirIntegerPredicate as C, VirIntegerType as Int,
    VirInterfaceTransfer, VirLocation, VirMemorySchema, VirMemoryTypeKind as Kind, VirPointerKind,
    VirTerminator as T, VirType,
    predicate_logic::LogicBudget,
    verification::VerificationPreview,
    verifier::{FunctionCfgAnalysis, summary::SummaryState},
};
mod flow;
#[cfg(test)]
mod tests;

/// One declaration per actual array position, in index order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Slot {
    pub occupancy: VirFieldId,
    pub generation: VirFieldId,
}

/// Roles refer to fields of the two real ABI objects. No field is selected by
/// source spelling, layout coincidence or the outcome of an example execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Spec {
    pub origin: VirFieldId,
    pub index: VirFieldId,
    pub generation: VirFieldId,
    pub anchor: VirFieldId,
    pub initialized: VirFieldId,
    pub payload: VirFieldId,
    pub occupied: u64,
    pub slots: Vec<Slot>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Guard {
    Origin,
    Index,
    Occupancy,
    Generation,
    Initialized,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Unchecked,
    Unsupported,
    Schema,
    Budget,
    Missing(VirLocation, Guard),
    Authority(VirLocation),
    Coverage,
}
use self::Error as E;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Read {
    pub site: VirLocation,
    pub slot: u64,
    pub range: ByteRange,
    pub pointer: VirValueId,
    pub permission: VirValueId,
    pub loan: VirLoanId,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub reads: Vec<Read>,
    pub logic_steps: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Origin,
    Index,
    Stamp,
    Anchor,
    Count,
    Array,
    Occupancy(u64),
    Generation(u64),
}
struct Schema {
    fields: BTreeMap<VirFieldId, Role>,
    offset: u64,
    stride: u64,
    occupied: u64,
    length: u64,
    receiver: AbstractProvenance,
    loan: VirLoanId,
}
fn charge(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    b.charge(n).map_err(|_| E::Budget)
}

/// Check the declared coordinate discipline in addition to ordinary safety.
/// This establishes a necessary condition for a read, not successful lookup,
/// ticket issuance, generation monotonicity, or permission to invoke a function.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    spec: &Spec,
    budget: &mut LogicBudget,
) -> Result<Report, E> {
    let start = budget.remaining();
    charge(budget, 1)?;
    let report = preview.verification().ok_or(E::Unchecked)?;
    let proof = report.functions().get(&function).ok_or(E::Unsupported)?;
    if !preview.is_checked()
        || !report.trust_report().entries().is_empty()
        || !proof.is_verified()
        || !proof.summary().audit_complete
        || proof.summary().state != SummaryState::Closed
    {
        return Err(E::Unchecked);
    }
    let runtime = preview.validated_unit().ok_or(E::Unchecked)?.runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::Unsupported)?;
    let abi = &runtime.abis.function(f.id).ok_or(E::Unsupported)?.signature;
    let [receiver, ticket] = abi.parameters() else {
        return Err(E::Unsupported);
    };
    let (VirAbiValue::Pointer { pointee, .. }, VirAbiValue::IndirectAggregate { access }) =
        (receiver.value(), ticket.value())
    else {
        return Err(E::Unsupported);
    };
    let [result] = abi.results() else {
        return Err(E::Unsupported);
    };
    if receiver.interface().transfer != VirInterfaceTransfer::BorrowMutable
        || ticket.interface().transfer != VirInterfaceTransfer::Copy
        || receiver.parameter_slots() != [0, 1]
        || ticket.parameter_slots() != [2, 3]
        || !matches!(
            result.value(),
            VirAbiValue::Scalar {
                ty: VirType::U64,
                ..
            }
        )
        || receiver.result_slots() != [1]
        || ticket.result_slots() != [2]
        || result.result_slots() != [0]
    {
        return Err(E::Unsupported);
    }
    let cfg = proof.cfg();
    let entry = f
        .blocks
        .iter()
        .find(|b| b.id == f.entry)
        .ok_or(E::Unsupported)?;
    let [ptr, token, coordinate, _] = entry.parameters.as_slice() else {
        return Err(E::Unsupported);
    };
    let state = cfg.function_entry_state();
    let (
        Some(AbstractValue::Pointer(base)),
        Some(AbstractValue::Permission(p)),
        Some(AbstractValue::Pointer(copy)),
    ) = (
        state.value(ptr.id),
        state.value(token.id),
        state.value(coordinate.id),
    )
    else {
        return Err(E::Unsupported);
    };
    let PermissionAuthority::Loan(loan) = p.authority() else {
        return Err(E::Unsupported);
    };
    if !matches!(base.provenance(), AbstractProvenance::Known(_))
        || !matches!(copy.provenance(), AbstractProvenance::Known(_))
        || base.provenance() == copy.provenance()
        || p.provenance() != base.provenance()
        || base.offset_bytes().exact_value() != Some(0)
    {
        return Err(E::Unsupported);
    }
    charge(budget, spec.slots.len())?;
    let schema = spec
        .resolve(runtime.memory, *pointee, *access, loan, p.provenance())
        .ok_or(E::Schema)?;
    let reads = flow::walk(f, cfg, &schema, budget)?;
    if reads.iter().map(|r| r.slot).collect::<BTreeSet<_>>().len() != spec.slots.len() {
        return Err(E::Coverage);
    }
    Ok(Report {
        reads,
        logic_steps: start - budget.remaining(),
    })
}

impl Spec {
    fn resolve(
        &self,
        m: &VirMemorySchema,
        pool: VirMemoryAccess,
        ticket: VirMemoryAccess,
        loan: VirLoanId,
        receiver: AbstractProvenance,
    ) -> Option<Schema> {
        let mut fields = BTreeMap::new();
        let mut add = |owner: VirMemoryAccess, field, role| {
            let f = m.field(field)?;
            (f.owner == owner.ty && fields.insert(field, role).is_none()).then_some(f.ty)
        };
        let origin = add(ticket, self.origin, Role::Origin)?;
        let index = add(ticket, self.index, Role::Index)?;
        let stamp = add(ticket, self.generation, Role::Stamp)?;
        let anchor = add(pool, self.anchor, Role::Anchor)?;
        let count = add(pool, self.initialized, Role::Count)?;
        let array = add(pool, self.payload, Role::Array)?;
        let Kind::Array { element, length } = *m.kind(array)? else {
            return None;
        };
        if pool.ty == ticket.ty
            || length == 0
            || length != self.slots.len() as u64
            || !matches!(m.kind(origin)?,Kind::Pointer{pointee,kind:VirPointerKind::Raw,..} if *pointee==anchor)
            || !matches!(m.kind(index)?, Kind::Integer(Int::Usize))
            || index != count
            || !matches!(m.kind(stamp)?, Kind::Integer(Int::U64))
            || !matches!(m.kind(element)?, Kind::Integer(Int::U64))
        {
            return None;
        }
        for (i, slot) in self.slots.iter().enumerate() {
            if add(pool, slot.occupancy, Role::Occupancy(i as u64))? != index
                || add(pool, slot.generation, Role::Generation(i as u64))? != stamp
            {
                return None;
            }
        }
        let offset = m
            .layout(pool.layout)?
            .fields
            .iter()
            .find(|f| f.field == self.payload)?
            .offset_bytes;
        let stride = m.object_shape(m.access(element)?).ok()?.size_bytes();
        Some(Schema {
            fields,
            offset,
            stride,
            occupied: self.occupied,
            length,
            receiver,
            loan,
        })
    }
}

impl Schema {
    fn read(
        &self,
        cfg: &FunctionCfgAnalysis,
        site: VirLocation,
        slot: u64,
        pointer: VirValueId,
        permission: VirValueId,
    ) -> Result<Read, E> {
        let bad = E::Authority(site);
        let VirLocation::Instruction { block, ordinal, .. } = site else {
            return Err(bad);
        };
        let b = cfg.block(block).ok_or(bad)?;
        // A trailing fold may already have consumed this permission in the
        // retained poststate. Use the pre-state of the actual Load instead.
        let states = if ordinal == 0 {
            b.entry_conditional_state()
        } else {
            b.instruction_conditional_states()
                .get(ordinal as usize - 1)
                .ok_or(bad)?
        };
        let start = self
            .offset
            .checked_add(slot.checked_mul(self.stride).ok_or(bad)?)
            .ok_or(bad)?;
        let range = ByteRange::from_start_and_length(start, self.stride).map_err(|_| bad)?;
        let read = Read {
            site,
            slot,
            range,
            pointer,
            permission,
            loan: self.loan,
        };
        // Never extract guard facts from a merged case. These are universal
        // authority checks on *every* retained pre-state, including joins.
        if states.cases().is_empty()
            || !states
                .cases()
                .iter()
                .all(|s| read.authorized_in(s, self.receiver))
        {
            return Err(bad);
        }
        Ok(read)
    }
}

impl Read {
    fn authorized_in(&self, s: &ResourceState, receiver: AbstractProvenance) -> bool {
        let AbstractProvenance::Known(id) = receiver else {
            return false;
        };
        let (
            Some(AbstractValue::Pointer(ptr)),
            Some(AbstractValue::Permission(p)),
            Some(l),
            Some(a),
        ) = (
            s.value(self.pointer),
            s.value(self.permission),
            s.loan(self.loan),
            s.allocation(id),
        )
        else {
            return false;
        };
        let covers = |r| matches!(r,AbstractByteRange::Exact(bytes) if bytes.contains(self.range));
        a.liveness() == LivenessState::Live
            && a.initialization().classify(self.range) == InitializationClass::Initialized
            && a.valid_value_bytes().contains(self.range)
            && ptr.provenance() == receiver
            && ptr.offset_bytes().exact_value() == Some(self.range.start())
            && matches!(ptr.domain(),crate::VirPointerDomain::Restricted(d) if covers(d))
            && p.provenance() == receiver
            && p.authority() == PermissionAuthority::Loan(self.loan)
            && p.availability() == PermissionAvailability::Available
            && p.access() == AccessPermission::Write
            && p.free_capability() == FreeCapability::No
            && covers(p.range())
            && l.kind() == VirLoanKind::Mutable
            && l.activity() == LoanActivity::Active
            && l.has_value_authority(self.permission)
            && l.authorities().len() == 1
            && l.provenance() == receiver
            && covers(l.actual_range())
            && s.loan_precision_losses().is_empty()
    }
}
