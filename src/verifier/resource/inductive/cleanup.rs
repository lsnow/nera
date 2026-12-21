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

pub(super) fn check_finish(
    state: &ResourceState,
    head: &HeadTail,
    opening: &Opening,
    tail: TailDisposition,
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

impl ResourceState {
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
