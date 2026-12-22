//! Linear child responsibilities anchored to an actual, pinned opaque owner.
//! Relocation uses the existing closed-package ledger. No pointer, allocation,
//! permission or runtime destructor is synthesized for the child's raw root.
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive) struct Snapshot {
    pub holder: PredicateHolder,
    pub(in crate::verifier::resource::inductive) id: InductiveInstanceId,
    pub(in crate::verifier::resource::inductive) arguments: Vec<instance::Argument>,
}

#[allow(clippy::too_many_arguments)]
pub(in crate::verifier::resource::inductive) fn expose(
    output: &mut ResourceState,
    parent: &InductiveInstance,
    holder: PredicateHolder,
    opening: InductiveOpeningId,
    shape: &ConstructorShape<VirMemoryAccess>,
    parameters: &[VirValue],
    budget: &mut LogicBudget,
) -> Result<Snapshot, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if output.predicates.contains(&holder) || output.predicates.len() >= MAX_PREDICATE_INSTANCES {
        return Err(resource(PredicateError::Budget));
    }
    let (head, actuals) = if let Construction::BorrowedTail(view) = &parent.construction {
        (
            view.allocation(),
            parent
                .arguments
                .iter()
                .map(|a| witness::value(a, budget))
                .collect::<Result<Vec<_>, _>>()?,
        )
    } else {
        let head = parent
            .construction
            .carrier()
            .ok_or(resource(PredicateError::InvalidBinding))?;
        let actuals = parameters
            .iter()
            .zip(&parent.definition.body.parameters)
            .map(|(v, p)| actual(output, *v, p.ty))
            .collect::<Result<Vec<_>, _>>()?;
        (head.allocation, actuals)
    };
    let values = parent
        .definition
        .body
        .observe_step_child(
            &crate::vir::inductive_schema::Schema(&parent.memory),
            &actuals,
            &Observations {
                retired_back_link: None,
                state: output,
                memory: &parent.memory,
                shape,
                head: Some(head),
            },
            budget,
        )
        .map_err(InductiveCheckError::Branch)?;
    let arguments = values
        .into_iter()
        .map(|v| instance::snapshot_value(v, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let id = InductiveInstanceId(output.next_predicate_scope);
    output.next_predicate_scope = output
        .next_predicate_scope
        .checked_add(1)
        .ok_or(resource(PredicateError::Budget))?;
    output.predicates.inductive.insert(
        holder,
        InductiveInstance {
            id,
            opaque_origin: None,
            definition: parent.definition.clone(),
            memory: parent.memory.clone(),
            arguments: arguments.clone(),
            witnesses: vec![],
            opening: None,
            folded: true,
            stale: false,
            construction: Construction::AnchoredTail {
                parent: parent.id,
                opening,
            },
        },
    );
    Ok(Snapshot {
        holder,
        id,
        arguments,
    })
}

/// The parent retains the actual carrier and an obligation to recover precisely
/// this child. Check the current anchor on every use, including hidden children.
pub(in crate::verifier::resource::inductive) fn check(
    state: &ResourceState,
    child: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    anchor(state, child, budget).map(|_| ())
}

/// Walk reservations iteratively: every edge must belong to a live open loan,
/// and the final anchor must still be the unique actual owner. A malformed
/// cyclic ledger fails within the caller's budget without recursive stack use.
pub(in crate::verifier::resource::inductive) fn anchor<'a>(
    state: &'a ResourceState,
    child: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<&'a step::HeadCarrier, InductiveCheckError> {
    let mut current = child.clone();
    let mut seen = std::collections::BTreeSet::new();
    loop {
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        if !seen.insert(current.id) {
            return Err(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ));
        }
        match check_edge(state, &current, budget)? {
            Anchor::Owner(head) => return Ok(head),
            Anchor::Reservation(parent) => current = checked_borrow::reservation(parent)?,
        }
    }
}

enum Anchor<'a> {
    Owner(&'a step::HeadCarrier),
    Reservation(&'a InductiveInstance),
}

fn check_edge<'a>(
    state: &'a ResourceState,
    child: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<Anchor<'a>, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let Construction::AnchoredTail { parent, opening } = child.construction else {
        return Err(invalid());
    };
    let charge = |budget: &mut LogicBudget, amount| {
        budget
            .charge(amount)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)
    };
    // Searches must use the caller's budget too, including records that do not
    // match. An unrelated ledger must not turn a bounded check into a free scan.
    charge(budget, state.predicates.inductive.len())?;
    let mut parents = state
        .predicates
        .inductive
        .values()
        .filter(|p| p.id == parent);
    let parent = parents.next().ok_or_else(invalid)?;
    if parents.next().is_some()
        || parent.folded
        || parent.stale
        || !parent.witnesses.is_empty()
        || parent
            .opening
            .as_ref()
            .is_none_or(|o| o.id != opening || o.tail != cleanup::TailReceipt::Pending)
        || child.definition != parent.definition
        || child.memory != parent.memory
        || !child.folded
        || child.stale
        || child.opening.is_some()
        || !child.witnesses.is_empty()
    {
        return Err(invalid());
    }
    if matches!(parent.construction, Construction::BorrowedTail(_)) {
        checked_borrow::open::check_anchor(state, parent, child, budget)?;
        return Ok(Anchor::Reservation(parent));
    }
    let Construction::OpaqueOpen(view) = &parent.construction else {
        return Err(invalid());
    };
    if view
        .tail
        .as_ref()
        .is_none_or(|t| t.id != child.id || t.arguments != child.arguments)
    {
        return Err(invalid());
    }
    let head = &view.carrier;
    let binding = head.binding.ok_or_else(invalid)?;
    if view.branch != BranchId::Step
        || !view.writable
        || head.storage.is_some()
        || head.borrowing.is_some()
        || state.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
        || state.value(binding.permission) != Some(&AbstractValue::Permission(view.permission()))
        || state.allocation(head.allocation).is_none_or(|a| {
            a.liveness() != LivenessState::Live
                || a.ownership() != OwnershipState::Owned
                || a.size_bytes() != view.exposed.size_bytes()
                || a.alignment() != view.exposed.alignment()
        })
    {
        return Err(invalid());
    }
    let mut permission_claims = 0;
    let mut allocation_claims = 0;
    for entry in state
        .predicates
        .inductive
        .values()
        .chain(state.predicates.sealed_inductive.values())
    {
        charge(budget, 1)?;
        if let Some(carrier) = entry.construction.carrier() {
            permission_claims += usize::from(
                carrier
                    .binding
                    .is_some_and(|b| b.permission == binding.permission),
            );
            allocation_claims += usize::from(carrier.allocation == head.allocation);
        }
    }
    if permission_claims != 1 || allocation_claims != 1 {
        return Err(invalid());
    }
    if state
        .finite_references_allocation_budgeted(head.allocation, budget)
        .map_err(BranchError::Logic)
        .map_err(InductiveCheckError::Branch)?
    {
        return Err(invalid());
    }
    let overlaps = |p| p == head.pointer.provenance() || p == AbstractProvenance::Unknown;
    for (id, value) in &state.values {
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        if *id != binding.permission
            && matches!(value,AbstractValue::Permission(p)
            if p.availability()!=PermissionAvailability::Consumed && overlaps(p.provenance()))
        {
            return Err(invalid());
        }
    }
    if !state.loan_precision_losses.is_empty() {
        return Err(invalid());
    }
    for loan in state.loans.values() {
        charge(budget, 1)?;
        if (loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty())
            && overlaps(loan.provenance())
        {
            return Err(invalid());
        }
    }
    for allocation in state.allocations.values() {
        budget
            .charge(1)
            .map_err(BranchError::Logic)
            .map_err(InductiveCheckError::Branch)?;
        for payload in allocation.object_state().resource_payloads().values() {
            budget
                .charge(1)
                .map_err(BranchError::Logic)
                .map_err(InductiveCheckError::Branch)?;
            if match payload {
                MovePathState::Moved => false,
                MovePathState::Unknown => true,
                MovePathState::Available(p) => overlaps(p.pointer().provenance()),
            } {
                return Err(invalid());
            }
        }
    }
    Ok(Anchor::Owner(head))
}

pub(in crate::verifier::resource::inductive) fn restore(
    input: &ResourceState,
    parent: &InductiveInstance,
    snapshot: &Snapshot,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let child = input
        .predicates
        .inductive
        .get(&snapshot.holder)
        .ok_or_else(invalid)?;
    if child.id != snapshot.id
        || child.arguments != snapshot.arguments
        || !matches!(child.construction,Construction::AnchoredTail {parent:id,..} if id==parent.id)
    {
        return Err(invalid());
    }
    closed::check(input, child, budget)
}

#[cfg(test)]
mod tests;
