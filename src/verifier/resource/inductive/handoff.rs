//! Atomic composition of existing constructor, memory and SSA transitions.
//! The concrete caller supplies one closed package. Its hidden carrier, not
//! the pointer loaded from the recursive field, funds the permission move.
use super::*;
use crate::predicate_logic::auxiliary::induction::segment_shape;
use crate::{SpannedVirInstruction, VirConstant, VirInstruction as I};

#[derive(Debug)]
pub struct SegmentHandoff {
    pub state: ResourceState,
    pub retired: AbstractAllocationId,
    pub successor: VirValueId,
    /// None exactly when the original empty constructor was finished.
    pub remaining: Option<(InductiveInstanceId, PredicateBinding)>,
}

fn invalid() -> InductiveCheckError {
    InductiveCheckError::Resource(PredicateError::InvalidBinding)
}

fn execute(
    state: &ResourceState,
    memory: &VirMemorySchema,
    code: &[SpannedVirInstruction],
) -> Result<ResourceState, InductiveCheckError> {
    let run =
        crate::verifier::transfer::transfer_instruction_sequence_with_memory(state, code, memory)
            .map_err(|_| invalid())?;
    if !run.all_obligations_proven() || !run.state().path_condition().is_reachable() {
        return Err(invalid());
    }
    Ok(run.state().clone())
}

/// One concrete elimination, not authorization for an opaque callee. Takes
/// the normal Unfold request and the contiguous lowered save/drop/free/move
/// instructions. No intermediate state (including the exposed child) escapes.
pub fn transfer_segment_head(
    input: &ResourceState,
    module: u32,
    unfold: &StepEffect,
    code: &[SpannedVirInstruction],
    budget: &mut LogicBudget,
) -> Result<SegmentHandoff, InductiveCheckError> {
    let StepEffect::Unfold {
        holder,
        instance,
        tail,
        ..
    } = *unfold
    else {
        return Err(invalid());
    };
    let parent = input
        .inductive_predicate_instance(holder)
        .ok_or_else(invalid)?;
    let head = parent.construction.step().ok_or_else(invalid)?;
    let binding = head.binding.ok_or_else(invalid)?;
    let memory = &parent.memory;
    let definition = &parent.definition;
    if input.predicate_instance_count() != 1
        || parent.id != instance
        || module != definition.module
        || !matches!(code.len(), 6 | 7)
    {
        return Err(invalid());
    }
    let profile = segment_shape(&definition.body).ok_or_else(invalid)?;
    let shape = definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    let (_, bytes, cell) = Observations {
        state: input,
        memory,
        shape: &shape,
        head: None,
        retired_back_link: None,
    }
    .address_cell(profile.field)
    .map_err(|_| invalid())?;
    let Some(VirMemoryTypeKind::Struct { fields }) = memory.kind(shape.pointee.ty) else {
        return Err(invalid());
    };
    let I::FieldAddress {
        result: slot,
        base,
        field,
        owner,
        field_access,
        offset_bytes,
    } = code[0].instruction
    else {
        return Err(invalid());
    };
    let I::Load {
        result: saved,
        pointer,
        permission,
        access,
    } = code[1].instruction
    else {
        return Err(invalid());
    };
    let I::Constant {
        result: flag,
        value: VirConstant::Bool(true),
    } = code[2].instruction
    else {
        return Err(invalid());
    };
    if fields.get(profile.field as usize) != Some(&field)
        || base != binding.pointer
        || owner != shape.pointee
        || field_access != cell
        || bytes.start() != offset_bytes
        || pointer != slot.id
        || permission != binding.permission
        || access != cell
        || code[3].instruction
            != (I::ObjectDrop {
                pointer: base,
                permission,
                access: owner,
                condition: flag.id,
            })
        || code[4].instruction
            != (I::Free {
                pointer: base,
                permission,
            })
        || !matches!(
            code[5].instruction,
            I::Constant {
                value: VirConstant::Bool(false),
                ..
            }
        )
    {
        return Err(invalid());
    }
    let opened =
        step::transfer_step_with_budget(input, memory, definition, module, unfold, None, budget)?;
    let opening = opened.inductive_opening(holder).ok_or_else(invalid)?;
    let child = opened
        .inductive_predicate_instance(tail)
        .ok_or_else(invalid)?;
    if child.id != head.tail {
        return Err(invalid());
    }
    closed::check(&opened, child, budget)?;
    let loaded = execute(&opened, memory, &code[..2])?;
    let Some(AbstractValue::Pointer(link)) = loaded.value(saved.id) else {
        return Err(invalid());
    };
    if child.arguments.get(profile.root)
        != Some(&instance::snapshot_value(
            BranchValue::Address {
                pointee: profile.ty,
                value: *link,
            },
            budget,
        )?)
    {
        return Err(invalid());
    }
    let released = execute(&loaded, memory, &code[2..6])?;
    let mut state = step::transfer_step_with_budget(
        &released,
        memory,
        definition,
        module,
        &StepEffect::Finish {
            holder,
            instance,
            opening,
            tail: TailDisposition::Retain { holder: tail },
        },
        None,
        budget,
    )?;
    let remaining = match (&child.construction, code.get(6).map(|i| &i.instruction)) {
        (instance::Construction::Base, None) => {
            let instance = child.id;
            for effect in [
                EmptyEffect::Unfold {
                    holder: tail,
                    instance,
                },
                EmptyEffect::Finish {
                    holder: tail,
                    instance,
                },
            ] {
                state = empty::transfer_empty_with_budget(
                    &state, memory, definition, module, &effect, None, budget,
                )?;
            }
            None
        }
        (instance::Construction::Step(next), Some(I::PermissionMove { source, result })) => {
            let old = next.binding.ok_or_else(invalid)?;
            if *source != old.permission
                || result.ty != VirType::Permission
                || loaded.observed_address_equality(*link, next.pointer) != Some(true)
            {
                return Err(invalid());
            }
            state = execute(&state, memory, &code[6..])?;
            // The move above, not equality, selected the permission. Only
            // now may the existing Move rule rebind the pointer coordinate
            // to the actual load, requiring the full pointer fact to agree.
            let new = PredicateBinding {
                pointer: saved.id,
                permission: result.id,
            };
            state = step::transfer_step_with_budget(
                &state,
                memory,
                definition,
                module,
                &StepEffect::Move {
                    source: tail,
                    destination: tail,
                    instance: child.id,
                    head: new,
                },
                None,
                budget,
            )?;
            let moved = state
                .inductive_predicate_instance(tail)
                .ok_or_else(invalid)?;
            if moved.id != child.id
                || moved.construction.carrier().is_none_or(|c| {
                    c.allocation != next.allocation
                        || c.permission != next.permission
                        || c.binding != Some(new)
                })
            {
                return Err(invalid());
            }
            Some((child.id, new))
        }
        _ => return Err(invalid()),
    };
    Ok(SegmentHandoff {
        state,
        retired: head.allocation,
        successor: saved.id,
        remaining,
    })
}
