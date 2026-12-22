//! Explicit elimination of a held child through its checked local loan. The
//! loan remains pinned and has no owner/free authority. Refold recovers the
//! exact exposed tail; only then may the ordinary loan-end adapter return it.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Opening {
    binding: PredicateBinding,
    tail: opaque::tail::Snapshot,
}

fn invalid() -> InductiveCheckError {
    InductiveCheckError::Resource(PredicateError::InvalidBinding)
}

fn check_view(
    state: &ResourceState,
    parent: &InductiveInstance,
    view: &BorrowedTail,
    binding: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    if !view.writable || parent.folded || parent.stale || !parent.witnesses.is_empty() {
        return Err(invalid());
    }
    let Some(AbstractValue::Pointer(pointer)) = state.value(binding.pointer) else {
        return Err(invalid());
    };
    let Some(AbstractValue::Permission(permission)) = state.value(binding.permission) else {
        return Err(invalid());
    };
    let bytes = ByteRange::new(0, view.original.size_bytes()).map_err(|_| invalid())?;
    if pointer.provenance() != AbstractProvenance::Known(view.allocation)
        || pointer.offset_bytes() != U64Interval::exact(0)
        || permission.provenance() != pointer.provenance()
        || permission.range() != AbstractByteRange::Exact(bytes)
        || permission.access() != AccessPermission::Write
        || permission.free_capability() != FreeCapability::No
        || permission.availability() != PermissionAvailability::Available
        || permission.authority() != PermissionAuthority::Loan(view.loan)
        || state.loan(view.loan).is_none_or(|loan| {
            loan.activity() != LoanActivity::Active
                || loan.kind() != crate::VirLoanKind::Mutable
                || loan.provenance() != pointer.provenance()
                || loan.actual_range() != AbstractByteRange::Exact(bytes)
                || loan.authorities().len() != 1
                || !loan.has_value_authority(binding.permission)
        })
        || state.allocation(view.allocation).is_none_or(|a| {
            a.liveness() != LivenessState::Live
                || a.ownership() != OwnershipState::Unowned
                || a.size_bytes() != view.original.size_bytes()
                || a.alignment() != view.original.alignment()
        })
    {
        return Err(invalid());
    }
    let overlaps = |p| p == pointer.provenance() || p == AbstractProvenance::Unknown;
    budget
        .charge(state.values.len() + state.loans.len())
        .map_err(BranchError::Logic)
        .map_err(InductiveCheckError::Branch)?;
    if state.values.iter().any(|(id, value)| *id != binding.permission
        && matches!(value, AbstractValue::Permission(p) if p.availability() != PermissionAvailability::Consumed && overlaps(p.provenance())))
        || state.loans.iter().any(|(id,loan)| *id != view.loan
            && (loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty()) && overlaps(loan.provenance()))
        || !state.loan_precision_losses.is_empty()
    { return Err(invalid()); }
    Ok(())
}

pub(in crate::verifier::resource::inductive) fn check_anchor(
    state: &ResourceState,
    parent: &InductiveInstance,
    child: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    let Construction::BorrowedTail(view) = &parent.construction else {
        return Err(invalid());
    };
    let opened = view.opened.as_ref().ok_or_else(invalid)?;
    if child.id != opened.tail.id || child.arguments != opened.tail.arguments {
        return Err(invalid());
    }
    check_view(state, parent, view, opened.binding, budget)
}

impl ResourceState {
    /// Eliminate the pure field equality of a *currently opened* segment
    /// step. This is a boolean observation only. Neither operand is rewritten
    /// and no address is used to select a permission or a child to open.
    pub(in crate::verifier) fn opened_predecessor_matches(
        &self,
        observed: AbstractPointer,
        expected: AbstractPointer,
    ) -> Option<bool> {
        use crate::predicate_logic::auxiliary::induction::segment_shape;
        let AddressOrigin::Snapshot {
            allocation,
            bytes,
            access,
            ..
        } = observed.address_origin?
        else {
            return None;
        };
        if !observed.has_address_identity()
            || !matches!(allocation, AbstractAllocationId::InductiveLoan { .. })
        {
            return None;
        }
        let mut budget = LogicBudget::default();
        let mut selected = None;
        for record in self.predicates.inductive.values() {
            budget.charge(1).ok()?;
            let Construction::BorrowedTail(view) = &record.construction else {
                continue;
            };
            if view.allocation == allocation && selected.replace((record, view)).is_some() {
                return None;
            }
        }
        let (record, view) = selected?;
        let opening = view.opened.as_ref()?;
        check_view(self, record, view, opening.binding, &mut budget).ok()?;
        opaque::tail::check(self, &reservation(record).ok()?, &mut budget).ok()?;
        let body = &record.definition.body;
        let shape = body
            .validate(
                &crate::vir::inductive_schema::Schema(&record.memory),
                &mut budget,
            )
            .ok()?;
        let segment = segment_shape(body)?;
        let (before, _) = segment.predecessor?;
        let obs = Observations {
            retired_back_link: None,
            state: self,
            memory: &record.memory,
            shape: &shape,
            head: Some(allocation),
        };
        let (ty, range, cell) = obs.address_cell(segment.back_field?).ok()?;
        if (ty, range, cell) != (segment.ty, bytes, access) {
            return None;
        }
        // An old SSA copy does not establish anything about an overwritten
        // cell. Require the original snapshot epoch at the exact typed slot.
        for storage in [&view.original, self.allocation(allocation)?] {
            if storage.address_content(bytes, access)?.address_origin != observed.address_origin {
                return None;
            }
        }
        let argument = instance::snapshot_value(
            BranchValue::Address {
                pointee: ty,
                value: expected,
            },
            &mut budget,
        )
        .ok()?;
        (record.arguments.get(before)? == &argument).then_some(true)
    }
}

/// Forward one live opening across a single CFG edge. This only renames the
/// existing loan binding; it does not permit merging open responsibilities.
pub(in crate::verifier::resource::inductive) fn project(
    state: &ResourceState,
    parent: &mut InductiveInstance,
    unique: impl Fn(VirValueId) -> Option<VirValueId>,
) {
    let Construction::BorrowedTail(view) = &parent.construction else {
        return;
    };
    let Some(opened) = &view.opened else { return };
    let mut budget = LogicBudget::default();
    let binding = (|| {
        check_view(state, parent, view, opened.binding, &mut budget).ok()?;
        opaque::tail::check(state, &reservation(parent).ok()?, &mut budget).ok()?;
        Some(PredicateBinding {
            pointer: unique(opened.binding.pointer)?,
            permission: unique(opened.binding.permission)?,
        })
    })();
    let Construction::BorrowedTail(view) = &mut parent.construction else {
        unreachable!()
    };
    if let Some(binding) = binding {
        view.opened.as_mut().unwrap().binding = binding;
    } else {
        parent.stale = true;
    }
}

pub(in crate::verifier::resource::inductive) fn transfer(
    input: &ResourceState,
    parent: &InductiveInstance,
    action: &InductiveAction,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    if input.predicates.inductive.get(&action.holder) != Some(parent) {
        return Err(invalid());
    }
    let Construction::BorrowedTail(view) = &parent.construction else {
        return Err(invalid());
    };
    let (head, tail, unfold, witnesses) = match &action.kind {
        InductiveActionKind::Unfold {
            carrier: ActionCarrier::Opaque { head, tail },
            witnesses,
        } => (*head, *tail, true, witnesses),
        InductiveActionKind::Fold {
            carrier: ActionCarrier::Opaque { head, tail },
            witnesses,
        } => (*head, *tail, false, witnesses),
        _ => return Err(invalid()),
    };
    if !witnesses.is_empty() || !input.path_condition().is_reachable() {
        return Err(invalid());
    }
    let tail = tail.ok_or_else(invalid)?;
    check_view(input, parent, view, head, budget)?;
    opaque::tail::check(input, &reservation(parent)?, budget)?;
    let shape = parent
        .definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&parent.memory),
            budget,
        )
        .map_err(InductiveCheckError::Definition)?;
    let root = shape.root as usize;
    if action
        .parameters
        .get(root)
        .is_none_or(|v| v.id != head.pointer)
    {
        return Err(invalid());
    }
    let mut arguments = instance::snapshot(input, &parent.definition, &action.parameters, budget)?;
    // The checked loan proves this physical view denotes the held logical
    // root. Every other argument must still be the identical frozen value.
    arguments[root] = parent.arguments[root].clone();
    if arguments != parent.arguments
        || input
            .allocation(view.allocation)
            .is_none_or(|a| !contents::restored(a, &view.original, true))
    {
        return Err(invalid());
    }
    let mut output = input.clone();
    if unfold {
        if view.opened.is_some() || parent.opening.is_some() {
            return Err(invalid());
        }
        let id = InductiveOpeningId(output.next_predicate_scope);
        output.next_predicate_scope = output
            .next_predicate_scope
            .checked_add(1)
            .ok_or(InductiveCheckError::Resource(PredicateError::Budget))?;
        let snapshot = opaque::tail::expose(
            &mut output,
            parent,
            tail,
            id,
            &shape,
            &action.parameters,
            budget,
        )?;
        let changed = output
            .predicates
            .inductive
            .get_mut(&action.holder)
            .ok_or_else(invalid)?;
        changed.opening = Some(cleanup::Opening {
            id,
            source_action: None,
            tail: cleanup::TailReceipt::Pending,
        });
        let Construction::BorrowedTail(view) = &mut changed.construction else {
            return Err(invalid());
        };
        view.opened = Some(Opening {
            binding: head,
            tail: snapshot,
        });
    } else {
        let opened = view.opened.as_ref().ok_or_else(invalid)?;
        if opened.binding != head || opened.tail.holder != tail {
            return Err(invalid());
        }
        opaque::tail::restore(input, parent, &opened.tail, budget)?;
        output.predicates.inductive.remove(&tail);
        let changed = output
            .predicates
            .inductive
            .get_mut(&action.holder)
            .ok_or_else(invalid)?;
        changed.opening = None;
        let Construction::BorrowedTail(view) = &mut changed.construction else {
            return Err(invalid());
        };
        view.opened = None;
    }
    Ok(output)
}

#[cfg(test)]
mod tests;
