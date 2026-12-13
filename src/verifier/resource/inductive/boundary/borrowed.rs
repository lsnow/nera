//! Opaque borrowed responsibility at a body boundary. The root retains its
//! actual loan authority; this module never creates an owner or tail nodes.
use super::*;

pub(in crate::verifier) fn is_borrowed(package: &InductiveInstance) -> bool {
    matches!(&package.construction, Construction::Opaque(head)
        if matches!(head.permission.authority(), PermissionAuthority::Loan(_)))
}

pub(in crate::verifier) fn audit(
    state: &ResourceState,
    holder: PredicateHolder,
) -> Result<(), PredicateError> {
    let p = state
        .predicates
        .inductive
        .get(&holder)
        .ok_or(PredicateError::MissingHolder)?;
    let Construction::Opaque(head) = &p.construction else {
        return Err(PredicateError::InvalidBinding);
    };
    let PermissionAuthority::Loan(id) = head.permission.authority() else {
        return Err(PredicateError::MissingAuthority);
    };
    let binding = head.binding.ok_or(PredicateError::MissingAuthority)?;
    let loan = state.loan(id).ok_or(PredicateError::MissingAuthority)?;
    if !p.valid_opaque_origin(state.next_predicate_scope)
        || !p.folded
        || p.stale
        || p.opening.is_some()
        || !p.witnesses.is_empty()
        || head.storage.is_some()
        || head.borrowing.is_some()
        || head.pointer.provenance() != AbstractProvenance::Known(head.allocation)
        || head.permission.provenance() != head.pointer.provenance()
        || head.permission.access() != AccessPermission::Write
        || head.permission.free_capability() != FreeCapability::No
        || head.permission.availability() != PermissionAvailability::Available
        || state.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
        || state.value(binding.permission)
            != Some(&AbstractValue::Permission(
                head.permission
                    .with_availability(PermissionAvailability::Consumed),
            ))
        || loan.kind() != crate::VirLoanKind::Mutable
        || loan.parent().is_some()
        || loan.activity() != LoanActivity::Active
        || loan.provenance() != head.pointer.provenance()
        || loan.actual_range() != head.permission.range()
        || loan.authorities().len() != 1
        || !loan.has_value_authority(binding.permission)
        || state
            .allocation(head.allocation)
            .is_none_or(|a| a.liveness() != LivenessState::Live)
        || state.predicates.inductive.len() != 1
        || !state.predicates.sealed_inductive.is_empty()
        || !state.predicates.finite.is_empty()
        || !state.loan_precision_losses.is_empty()
    {
        return Err(PredicateError::MissingAuthority);
    }
    let overlaps = |provenance| {
        provenance == head.pointer.provenance() || provenance == AbstractProvenance::Unknown
    };
    let mut budget = LogicBudget::default();
    for (other, loan) in &state.loans {
        budget.charge(1).map_err(|_| PredicateError::Budget)?;
        if *other != id
            && (loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty())
            && (loan.parent() == Some(id) || overlaps(loan.provenance()))
        {
            return Err(PredicateError::Borrowed);
        }
    }
    for value in state.values.values() {
        budget.charge(1).map_err(|_| PredicateError::Budget)?;
        if matches!(value, AbstractValue::Permission(q) if q.availability() != PermissionAvailability::Consumed && overlaps(q.provenance()))
        {
            return Err(PredicateError::AliasedAuthority);
        }
    }
    for allocation in state.allocations.values() {
        budget.charge(1).map_err(|_| PredicateError::Budget)?;
        for payload in allocation.object_state().resource_payloads().values() {
            budget.charge(1).map_err(|_| PredicateError::Budget)?;
            if match payload {
                MovePathState::Moved => false,
                MovePathState::Unknown => true,
                MovePathState::Available(p) => overlaps(p.pointer().provenance()),
            } {
                return Err(PredicateError::UnsupportedStorage);
            }
        }
    }
    p.memory
        .validate()
        .map_err(|_| PredicateError::InvalidDefinition)?;
    let shape = p
        .definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&p.memory),
            &mut budget,
        )
        .map_err(|_| PredicateError::InvalidDefinition)?;
    if head.pointer.memory_access() != Some(shape.pointee)
        || head.pointer.offset_bytes() != U64Interval::exact(0)
        || head.permission.range()
            != AbstractByteRange::Exact(
                ByteRange::new(
                    0,
                    p.memory
                        .object_shape(shape.pointee)
                        .map_err(|_| PredicateError::InvalidDefinition)?
                        .size_bytes(),
                )
                .map_err(|_| PredicateError::InvalidBinding)?,
            )
    {
        return Err(PredicateError::InvalidBinding);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(in crate::verifier) fn assume(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    holder: PredicateHolder,
    parameters: &[VirValue],
    binding: PredicateBinding,
) -> Result<ResourceState, PredicateError> {
    if input.predicates.contains(&holder) || input.predicate_instance_count() != 0 {
        return Err(PredicateError::HolderOccupied);
    }
    let Some(AbstractValue::Pointer(pointer)) = input.value(binding.pointer).copied() else {
        return Err(PredicateError::MissingAuthority);
    };
    let Some(AbstractValue::Permission(permission)) = input.value(binding.permission).copied()
    else {
        return Err(PredicateError::MissingAuthority);
    };
    let AbstractProvenance::Known(allocation) = pointer.provenance() else {
        return Err(PredicateError::MissingAuthority);
    };
    let mut budget = LogicBudget::default();
    let shape = definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(memory), &mut budget)
        .map_err(|_| PredicateError::InvalidDefinition)?;
    if parameters.get(shape.root as usize).map(|v| v.id) != Some(binding.pointer) {
        return Err(PredicateError::InvalidBinding);
    }
    let arguments = snapshot(input, definition, parameters, &mut budget)
        .map_err(|_| PredicateError::InvalidBinding)?;
    let mut next = input.clone();
    let id = InductiveInstanceId(next.next_predicate_scope);
    next.next_predicate_scope = next
        .next_predicate_scope
        .checked_add(1)
        .ok_or(PredicateError::Budget)?;
    next.values.insert(
        binding.permission,
        AbstractValue::Permission(permission.with_availability(PermissionAvailability::Consumed)),
    );
    next.predicates.inductive.insert(
        holder,
        InductiveInstance {
            id,
            opaque_origin: Some(id),
            definition: definition.clone(),
            memory: memory.clone(),
            arguments,
            witnesses: vec![],
            opening: None,
            folded: true,
            stale: false,
            construction: Construction::Opaque(HeadCarrier {
                allocation,
                binding: Some(binding),
                storage: None,
                borrowing: None,
                pointer,
                permission,
            }),
        },
    );
    audit(&next, holder)?;
    Ok(next)
}

pub(in crate::verifier) fn export(
    input: &ResourceState,
    entry: &ResourceState,
    holder: PredicateHolder,
    binding: PredicateBinding,
) -> Result<ResourceState, PredicateError> {
    audit(entry, holder)?;
    audit(input, holder)?;
    let original = &entry.predicates.inductive[&holder];
    let package = &input.predicates.inductive[&holder];
    let before = original.construction.carrier().unwrap();
    let after = package.construction.carrier().unwrap();
    if package.id != original.id
        || package.opaque_origin != original.opaque_origin
        || package.definition != original.definition
        || package.memory != original.memory
        || package.arguments != original.arguments
        || after.binding != Some(binding)
        || after.permission != before.permission
        || after.pointer != before.pointer
        || input.allocation(after.allocation) != entry.allocation(before.allocation)
    {
        return Err(PredicateError::InvalidBinding);
    }
    let PermissionAuthority::Loan(id) = before.permission.authority() else {
        return Err(PredicateError::MissingAuthority);
    };
    let mut actual_loan = input
        .loan(id)
        .ok_or(PredicateError::MissingAuthority)?
        .clone();
    actual_loan.remove_authority(binding.permission);
    actual_loan.add_authority(before.binding.unwrap().permission);
    if entry.loan(id) != Some(&actual_loan) {
        return Err(PredicateError::InvalidBinding);
    }
    let mut next = input.clone();
    next.predicates.inductive.remove(&holder);
    next.values.insert(
        binding.permission,
        AbstractValue::Permission(after.permission),
    );
    Ok(next)
}

pub(in crate::verifier) fn address(
    input: &ResourceState,
    memory: &VirMemorySchema,
    access: VirMemoryAccess,
    binding: PredicateBinding,
) -> Option<AbstractPointer> {
    let (&holder, package) = input.predicates.inductive.iter().find(|(_, p)| {
        is_borrowed(p)
            && p.construction
                .carrier()
                .is_some_and(|h| h.binding == Some(binding))
    })?;
    let head = package.construction.carrier()?;
    if &package.memory != memory || head.pointer.memory_access() != Some(access) {
        return None;
    }
    audit(input, holder).ok()?;
    Some(head.pointer)
}

#[allow(clippy::too_many_arguments)]
pub(in crate::verifier) fn check_argument(
    state: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    holder: PredicateHolder,
    parameters: &[VirValue],
    binding: PredicateBinding,
) -> Result<(), PredicateError> {
    audit(state, holder)?;
    let p = &state.predicates.inductive[&holder];
    if p.memory != *memory
        || p.definition != *definition
        || p.construction.carrier().unwrap().binding != Some(binding)
        || p.arguments
            != snapshot(state, definition, parameters, &mut LogicBudget::default())
                .map_err(|_| PredicateError::InvalidBinding)?
    {
        return Err(PredicateError::InvalidBinding);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
