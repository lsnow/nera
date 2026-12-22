//! Resource responsibility checks, deliberately independent of branch logic.
//! A successful finish records disposition on existing open parents, rather
//! than trusting holder absence or growing a global history of dead tokens.
use super::step::HeadTail;
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct InductiveOpeningId(pub(super) u64);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Opening {
    pub id: InductiveOpeningId,
    pub source_action: Option<u32>,
    pub tail: TailReceipt,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum TailReceipt {
    #[default]
    Pending,
    Finished,
    /// An authenticated replacement absorbed the old child into a new
    /// segment. Only the removed head's cleanup is still owed here.
    Reassigned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailDisposition {
    /// No child retained here: requires an actual finish or reassignment receipt.
    Finished,
    /// Keep the exact exposed child as an independent explicit responsibility.
    /// This does not transport a runtime carrier or permit a function exit.
    Retain { holder: PredicateHolder },
}

pub(super) fn check_opening(
    parent: &InductiveInstance,
    expected: InductiveOpeningId,
) -> Result<&HeadTail, PredicateError> {
    if parent.folded {
        return Err(PredicateError::AlreadyFolded);
    }
    let head = parent
        .construction
        .step()
        .ok_or(PredicateError::InvalidBinding)?;
    if parent.opening.as_ref().is_none_or(|o| o.id != expected) {
        return Err(PredicateError::InvalidBinding);
    }
    Ok(head)
}

pub(super) fn check_retired(
    state: &ResourceState,
    head: &step::HeadCarrier,
) -> Result<(), PredicateError> {
    let binding = head.binding.ok_or(PredicateError::MissingAuthority)?;
    // A consumed location alone can mean move or sealing. It proves retirement
    // only together with the same reserved allocation's definite dead state.
    if state.value(binding.permission)
        != Some(&AbstractValue::Permission(
            head.permission
                .with_availability(PermissionAvailability::Consumed),
        ))
        || state.allocation(head.allocation).is_none_or(|a| {
            a.liveness() != LivenessState::Dead || a.ownership() != OwnershipState::Unowned
        })
    {
        return Err(PredicateError::OutstandingCleanup);
    }
    check_dead_exclusive(state, head)
}

/// Shared post-release checks. For an attached owner, the caller must also
/// consume its exact sealed slot; there is no independent child SSA carrier.
pub(super) fn check_dead_exclusive(
    state: &ResourceState,
    head: &step::HeadCarrier,
) -> Result<(), PredicateError> {
    if state.allocation(head.allocation).is_none_or(|a| {
        a.liveness() != LivenessState::Dead || a.ownership() != OwnershipState::Unowned
    }) {
        return Err(PredicateError::OutstandingCleanup);
    }
    let provenance = head.pointer.provenance();
    if !state.loan_precision_losses.is_empty()
        || state.loans.values().any(|loan| {
            (loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty())
                && (loan.provenance() == provenance
                    || loan.provenance() == AbstractProvenance::Unknown)
        })
    {
        return Err(PredicateError::Borrowed);
    }
    if state.values.values().any(|v| {
        matches!(v, AbstractValue::Permission(p)
        if p.availability() != PermissionAvailability::Consumed
        && (p.provenance() == provenance || p.provenance() == AbstractProvenance::Unknown))
    }) {
        return Err(PredicateError::AliasedAuthority);
    }
    if state.allocations.iter().any(|(id, a)| {
        a.object_state()
            .resource_payloads()
            .values()
            .any(|p| match p {
                MovePathState::Moved => false,
                MovePathState::Unknown => true,
                MovePathState::Available(p) => {
                    *id == head.allocation
                        || p.pointer().provenance() == provenance
                        || p.pointer().provenance() == AbstractProvenance::Unknown
                }
            })
    }) {
        return Err(PredicateError::UnsupportedStorage);
    }
    Ok(())
}

pub(super) fn check_finish(
    state: &ResourceState,
    head: &HeadTail,
    opening: &Opening,
    tail: TailDisposition,
) -> Result<(), PredicateError> {
    check_retired(state, head)?;
    match tail {
        TailDisposition::Finished if opening.tail != TailReceipt::Pending => Ok(()),
        TailDisposition::Retain { holder }
            if opening.tail == TailReceipt::Pending
                && state
                    .predicates
                    .inductive
                    .get(&holder)
                    .is_some_and(|i| i.id == head.tail) =>
        {
            Ok(())
        }
        _ => Err(PredicateError::OutstandingCleanup),
    }
}

/// Finishing a concrete step can leave its *closed*, independently carried
/// successor with a historical back link. The link is not a new owner. Open
/// children and empty tails need no such observation to finish their cleanup.
pub(super) fn retain_predecessor(
    input: &ResourceState,
    output: &mut ResourceState,
    parent: &InductiveInstance,
    holder: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    use crate::predicate_logic::auxiliary::induction::segment_shape;
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let child = input
        .inductive_predicate_instance(holder)
        .ok_or_else(invalid)?;
    let Some(profile) = segment_shape(&parent.definition.body) else {
        return Ok(());
    };
    if profile.predecessor.is_none() || !child.folded || child.construction.step().is_none() {
        return Ok(());
    }
    if parent.stale || parent.opaque_origin.is_some() || child.opaque_origin.is_some() {
        return Err(invalid());
    }
    closed::check(input, child, budget)?;
    relink::old_edge(parent, child, &profile, budget)?;
    let predecessor = parent.construction.step().ok_or_else(invalid)?.allocation;
    let retained = output
        .predicates
        .inductive
        .get_mut(&holder)
        .and_then(|c| c.construction.step_mut())
        .ok_or_else(invalid)?;
    if retained.retired_predecessor.is_some()
        || retained.binding.is_none()
        || retained.storage.is_some()
        || retained.borrowing.is_some()
    {
        return Err(invalid());
    }
    retained.retired_predecessor = Some(predecessor);
    Ok(())
}

impl ResourceState {
    /// Recheck the live source cell, its exact opening and the old address.
    /// This is not an authorization to read from the retired allocation.
    fn retired_link(
        &self,
        head: AbstractAllocationId,
        predecessor: AbstractAllocationId,
    ) -> Option<(AddressOrigin, ByteRange, VirMemoryAccess)> {
        use crate::predicate_logic::{address::AddressValue, auxiliary::induction::segment_shape};
        let old = self.allocation(predecessor)?;
        if old.liveness() != LivenessState::Dead || old.ownership() != OwnershipState::Unowned {
            return None;
        }
        let mut budget = LogicBudget::default();
        let mut selected = None;
        for (&holder, record) in &self.predicates.inductive {
            budget.charge(1).ok()?;
            let Some(step) = record.construction.step() else {
                continue;
            };
            if step.allocation != head {
                continue;
            }
            if record.stale || selected.is_some() || step.retired_predecessor != Some(predecessor) {
                return None;
            }
            let opening = record.opening.as_ref()?;
            if opening.tail != TailReceipt::Pending {
                return None;
            }
            carrier::check_open_carrier(self, holder, record, step.binding?).ok()?;
            let body = &record.definition.body;
            let profile = segment_shape(body)?;
            let (before, _) = profile.predecessor?;
            if record.arguments.get(before)?
                != &instance::Argument::Address(
                    profile.ty,
                    AddressValue::Location {
                        allocation: predecessor,
                        offset: 0,
                    },
                )
            {
                return None;
            }
            let shape = body
                .validate(
                    &crate::vir::inductive_schema::Schema(&record.memory),
                    &mut budget,
                )
                .ok()?;
            let (ty, range, access) = Observations {
                state: self,
                memory: &record.memory,
                shape: &shape,
                head: Some(head),
                retired_back_link: None,
            }
            .address_cell(profile.back_field?)
            .ok()?;
            let actual = self.allocation(head)?.address_content(range, access)?;
            if ty != profile.ty
                || actual.provenance() != AbstractProvenance::Known(predecessor)
                || actual.offset_bytes() != U64Interval::exact(0)
            {
                return None;
            }
            selected = Some((
                AddressOrigin::RetiredLink {
                    head,
                    predecessor,
                    instance: record.id.0,
                    opening: opening.id.0,
                },
                range,
                access,
            ));
        }
        selected
    }

    pub(in crate::verifier) fn retired_link_value(
        &self,
        head: AbstractAllocationId,
        range: ByteRange,
        access: VirMemoryAccess,
        predecessor: AbstractAllocationId,
    ) -> Option<AbstractPointer> {
        let (origin, bytes, cell) = self.retired_link(head, predecessor)?;
        (bytes == range && cell == access)
            .then(|| super::super::address_contents::StoredAddress::Symbolic(origin).pointer())
    }

    pub(in crate::verifier) fn retired_link_matches(
        &self,
        observed: AbstractPointer,
        expected: AbstractPointer,
    ) -> Option<bool> {
        let origin @ AddressOrigin::RetiredLink {
            head, predecessor, ..
        } = observed.address_origin?
        else {
            return None;
        };
        (observed.has_address_identity()
            && expected.provenance() == AbstractProvenance::Known(predecessor)
            && expected.offset_bytes() == U64Interval::exact(0)
            && self.retired_link(head, predecessor)?.0 == origin)
            .then_some(true)
    }

    /// This opening's identity expires on refold/finish. No induction theorem
    /// or portable descent evidence is exposed by the internal resource API.
    pub fn inductive_opening(&self, holder: PredicateHolder) -> Option<InductiveOpeningId> {
        let parent = self.inductive_predicate_instance(holder)?;
        if parent.folded {
            return None;
        }
        Some(parent.opening.as_ref()?.id)
    }

    /// A grouping hint only. Replacement must still check the exact
    /// opening, carrier and owner on the current input.
    pub(in crate::verifier) fn has_detached_head(&self, holder: PredicateHolder) -> bool {
        self.inductive_predicate_instance(holder)
            .and_then(|instance| instance.opening.as_ref())
            .is_some_and(|opening| opening.tail == TailReceipt::Reassigned)
    }

    pub(super) fn record_inductive_finish(&mut self, finished: InductiveInstanceId) {
        for parent in self.predicates.inductive.values_mut() {
            if !parent.folded
                && let Some(head) = parent.construction.step_mut()
                && head.tail == finished
                && let Some(opening) = &mut parent.opening
            {
                opening.tail = TailReceipt::Finished;
            }
        }
    }
}
