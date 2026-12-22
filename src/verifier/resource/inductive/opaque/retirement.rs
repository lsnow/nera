//! Read-only preflight of a destructive constructor step. This is NOT a CFG
//! transfer: no candidate state, owner or authorization escapes the replay.
use super::*;
use crate::predicate_logic::auxiliary::induction::segment_shape;
use crate::{SpannedVirInstruction, VirInstruction as I};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResidualSegment {
    Empty(InductiveInstanceId),
    /// The original child is still owed. Its address is not a runtime owner.
    Pending(InductiveInstanceId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeadRetirement {
    pub allocation: AbstractAllocationId,
    pub parent: InductiveInstanceId,
    pub opening: InductiveOpeningId,
    pub residual: ResidualSegment,
}

/// Check an exact `ObjectDrop; Free` pair against a single opened owned
/// segment and a saved successor. The report describes the hypothetical
/// disposition, not permission to execute either instruction in isolation.
pub fn replay_head_retirement(
    input: &ResourceState,
    holder: PredicateHolder,
    opening: InductiveOpeningId,
    successor: VirValueId,
    instructions: &[SpannedVirInstruction],
    budget: &mut LogicBudget,
) -> Result<HeadRetirement, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let parent = input
        .predicates
        .inductive
        .get(&holder)
        .ok_or_else(invalid)?;
    let Construction::OpaqueOpen(view) = &parent.construction else {
        return Err(invalid());
    };
    let snapshot = view.tail.as_ref().ok_or_else(invalid)?;
    let head = &view.carrier;
    let binding = head.binding.ok_or_else(invalid)?;
    if !input.path_condition().is_reachable()
        || input.predicate_instance_count() != 2
        || !input.predicates.sealed_inductive.is_empty()
        || !parent.valid_opaque_origin(input.next_predicate_scope)
        || parent.opening.as_ref().map(|o| o.id) != Some(opening)
        || view.tail_holder != Some(snapshot.holder)
        || !input
            .allocation(head.allocation)
            .is_some_and(|a| view.restored(a))
    {
        return Err(invalid());
    }
    tail::restore(input, parent, snapshot, budget)?;
    let child = &input.predicates.inductive[&snapshot.holder];
    let memory = &parent.memory;
    let body = &parent.definition.body;
    let segment = segment_shape(body).ok_or_else(invalid)?;
    let schema = crate::vir::inductive_schema::Schema(memory);
    let shape = body
        .validate(&schema, budget)
        .map_err(InductiveCheckError::Definition)?;
    let observations = Observations {
        retired_back_link: None,
        state: input,
        memory,
        shape: &shape,
        head: Some(head.allocation),
    };
    let parent_values = parent
        .arguments
        .iter()
        .map(|a| witness::value(a, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let expected = body
        .observe_step_child(&schema, &parent_values, &observations, budget)
        .map_err(InductiveCheckError::Branch)?
        .into_iter()
        .map(|v| instance::snapshot_value(v, budget))
        .collect::<Result<Vec<_>, _>>()?;
    if expected != child.arguments
        || child.id == parent.id
        || child.id.0 >= input.next_predicate_scope
    {
        return Err(invalid());
    }
    let (_, bytes, access) = observations
        .address_cell(segment.field)
        .map_err(|_| invalid())?;
    let actuals = child
        .arguments
        .iter()
        .map(|a| witness::value(a, budget))
        .collect::<Result<Vec<_>, _>>()?;
    let (Some(BranchValue::Address { value: root, .. }), Some(AbstractValue::Pointer(saved))) =
        (actuals.get(segment.root), input.value(successor))
    else {
        return Err(invalid());
    };
    // Equality alone (in particular, equality with the endpoint) is not a
    // saved link. Require the actual field snapshot from this opening.
    if root.address_origin
        != Some(AddressOrigin::Snapshot {
            epoch: opening.0,
            allocation: head.allocation,
            bytes,
            access,
        })
        || saved.provenance() != AbstractProvenance::Unknown
        || saved.offset_bytes() != root.offset_bytes()
        || saved.address_origin != root.address_origin
        || input.observed_address_equality(*root, *saved) != Some(true)
    {
        return Err(invalid());
    }
    let residual = match body
        .select_branch(
            &schema,
            &actuals,
            &Observations {
                head: None,
                ..observations
            },
            budget,
        )
        .map_err(InductiveCheckError::Branch)?
    {
        BranchId::Base => ResidualSegment::Empty(child.id),
        BranchId::Step => ResidualSegment::Pending(child.id),
    };
    let [drop, free] = instructions else {
        return Err(invalid());
    };
    let I::ObjectDrop {
        pointer,
        permission,
        access,
        condition,
    } = drop.instruction
    else {
        return Err(invalid());
    };
    if pointer != binding.pointer
        || permission != binding.permission
        || access != shape.pointee
        || input.value(condition) != Some(&AbstractValue::Bool(AbstractBool::True))
        || free.instruction
            != (I::Free {
                pointer,
                permission,
            })
        || check_node_owner(
            input,
            memory,
            access,
            head.pointer,
            head.permission,
            PermissionAvailability::Available,
        )
        .map_err(InductiveCheckError::Resource)?
            != head.allocation
    {
        return Err(invalid());
    }
    // Only the original carrier can fund this replay. Keep the child snapshot
    // outside the scratch heap; never expose the scratch ledger as a state.
    let mut scratch = input.clone();
    scratch.predicates.inductive.remove(&holder);
    scratch.predicates.inductive.remove(&snapshot.holder);
    *scratch.value_mut(permission).ok_or_else(invalid)? =
        AbstractValue::Permission(head.permission);
    let run = crate::verifier::transfer::transfer_instruction_sequence_with_memory(
        &scratch,
        instructions,
        memory,
    )
    .map_err(|_| invalid())?;
    let after = run.state();
    if !run.all_obligations_proven()
        || !after.path_condition().is_reachable()
        || !after.allocation(head.allocation).is_some_and(|a| {
            a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        })
        || after.value(permission)
            != Some(&AbstractValue::Permission(
                head.permission
                    .with_availability(PermissionAvailability::Consumed),
            ))
    {
        return Err(invalid());
    }
    Ok(HeadRetirement {
        allocation: head.allocation,
        parent: parent.id,
        opening,
        residual,
    })
}

#[cfg(test)]
mod tests;
