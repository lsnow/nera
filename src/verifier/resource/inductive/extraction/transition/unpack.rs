//! Only comparison, block forwarding and the first token elimination are
//! allowed while the outer owner has a pending result slot.
use super::super::super::step::HeadCarrier;
use super::*;
use crate::{SpannedVirInstruction, VirBlockTarget};

pub(super) fn execute(
    input: &ResourceState,
    memory: &VirMemorySchema,
    code: &[SpannedVirInstruction],
) -> Result<ResourceState, Error> {
    let run =
        crate::verifier::transfer::transfer_instruction_sequence_with_memory(input, code, memory)
            .map_err(|_| Error::Profile)?;
    if !run.all_obligations_proven() || !run.state().path_condition().is_reachable() {
        return Err(Error::Profile);
    }
    Ok(run.state().clone())
}

fn project(
    state: &ResourceState,
    target: &VirBlockTarget,
    block: &VirBasicBlock,
) -> Result<ResourceState, Error> {
    let renames: Vec<_> = target
        .arguments
        .iter()
        .copied()
        .zip(block.parameters.iter().map(|p| p.id))
        .collect();
    // A frame token, even when unrelated to this result, may neither vanish
    // nor be passed twice. No SSA fallback for a missing edge argument.
    let mut permissions = BTreeSet::new();
    for &(id, _) in &renames {
        if matches!(
            state.value(id).ok_or(Error::Profile)?,
            AbstractValue::Permission(_)
        ) && !permissions.insert(id)
        {
            return Err(Error::Profile);
        }
    }
    for (id, value) in state.values() {
        if let AbstractValue::Permission(p) = value
            && p.availability() != PermissionAvailability::Consumed
            && !permissions.contains(id)
        {
            return Err(Error::Profile);
        }
    }
    state.project_cfg_case(&renames).map_err(|_| Error::Profile)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transfer<'a>(
    mut state: ResourceState,
    memory: &VirMemorySchema,
    call: &VirBasicBlock,
    index: usize,
    mut target: &'a VirBlockTarget,
    blocks: &BTreeMap<VirBlockId, &'a VirBasicBlock>,
    answer: PredicateBinding,
    sites: &OutputSites,
    result: &HeadCarrier,
    head: &HeadCarrier,
    budget: &mut LogicBudget,
) -> Result<(ResourceState, ResourceState), Error> {
    let T::Branch {
        condition,
        then_target,
        ..
    } = &call.terminator.terminator
    else {
        return Err(Error::Profile);
    };
    let removed = sites.removed.is_some();
    if current_address_equality(&state, result.pointer, head.pointer) != Some(!removed) {
        return Err(Error::Profile);
    }
    state
        .define_value(answer.pointer, AbstractValue::Pointer(result.pointer))
        .map_err(|_| Error::Profile)?;
    state
        .define_value(
            answer.permission,
            AbstractValue::Permission(result.permission),
        )
        .map_err(|_| Error::Profile)?;
    let suspended = state.clone();
    state = execute(&state, memory, &call.instructions[index + 1..])?;
    // discriminate() checked the exact Compare and orientation. Separation
    // of two whole live objects supplies the negative answer on a hit.
    if !state.narrow_bool_value(*condition, target == then_target) {
        return Err(Error::Profile);
    }
    let VirLocation::Instruction { block, ordinal, .. } = sites.location else {
        return Err(Error::Profile);
    };
    loop {
        charge(budget, 1 + target.arguments.len() + state.values().len())?;
        let b = *blocks.get(&target.block).ok_or(Error::Profile)?;
        state = project(&state, target, b)?;
        if b.id == block {
            state = execute(&state, memory, &b.instructions[..ordinal as usize])?;
            break;
        }
        state = execute(&state, memory, &b.instructions)?;
        let T::Jump { target: next } = &b.terminator.terminator else {
            return Err(Error::Profile);
        };
        target = next;
    }
    let reserved = AbstractValue::Permission(
        head.permission
            .with_availability(PermissionAvailability::Consumed),
    );
    if state.value(sites.root.pointer) != Some(&AbstractValue::Pointer(head.pointer)) {
        return Err(Error::Instruction(sites.location));
    }
    if let Some(binding) = sites.removed {
        // The body proved that the result contains exactly this original
        // root. first_use authenticated the actual Detach and its saved SSA.
        if state.value(binding.pointer) != Some(&AbstractValue::Pointer(result.pointer))
            || state.value(binding.permission)
                != Some(&AbstractValue::Permission(result.permission))
        {
            return Err(Error::Instruction(sites.location));
        }
        state
            .define_value(sites.root.permission, reserved)
            .map_err(|_| Error::Instruction(sites.location))?;
    } else {
        let op = &blocks[&block].instructions[ordinal as usize];
        state = execute(&state, memory, std::slice::from_ref(op))?;
        let p = state
            .value_mut(sites.root.permission)
            .ok_or(Error::Profile)?;
        if *p != AbstractValue::Permission(head.permission) {
            return Err(Error::Instruction(sites.location));
        }
        *p = reserved;
    }
    Ok((suspended, state))
}
