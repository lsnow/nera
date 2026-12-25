//! Atomic empty-constructor lifecycle. This stores no node authority and never
//! exposes an empty endpoint as a resource. Nonempty entries are explicitly
//! rejected here; their head/tail authority belongs to the step adapter.
use super::instance::{Argument, snapshot};
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EmptyEffect {
    Fold {
        holder: PredicateHolder,
        parameters: Vec<VirValue>,
        witnesses: Vec<Option<VirValue>>,
    },
    Unfold {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
    },
    Refold {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
        parameters: Vec<VirValue>,
        witnesses: Vec<Option<VirValue>>,
    },
    Move {
        source: PredicateHolder,
        destination: PredicateHolder,
        instance: InductiveInstanceId,
    },
    Finish {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
    },
}

fn check_actuals(
    state: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    witnesses: &[Option<VirValue>],
    opened: Option<&[Option<Argument>]>,
    budget: &mut LogicBudget,
) -> Result<(Vec<Argument>, Vec<Argument>), InductiveCheckError> {
    if definition.body.step.children.len() > 1 {
        return super::composition::base::actuals(
            state, memory, definition, parameters, witnesses, opened, budget,
        );
    }
    let evaluation = check_branch_inputs(
        state,
        memory,
        &BranchRequest {
            definition: &definition.body,
            branch: BranchId::Base,
            parameters,
            witnesses,
            head: None,
        },
        None,
        opened,
        budget,
    )?;
    Ok((
        snapshot(state, definition, parameters, budget)?,
        witness::freeze(evaluation.witnesses, budget)?,
    ))
}

/// Check/prepare/commit: errors never mutate input, counters or holders. This
/// internal transition does not enable source actions or transport through the
/// finite call/loop/summary protocols. Opening exports no runtime SSA witnesses.
pub fn transfer_empty(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    effect: &EmptyEffect,
) -> Result<ResourceState, InductiveCheckError> {
    transfer_empty_with_budget(
        input,
        memory,
        definition,
        module,
        effect,
        None,
        &mut LogicBudget::default(),
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transfer_empty_with_budget(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    effect: &EmptyEffect,
    opened: Option<&[Option<Argument>]>,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if module != definition.module {
        return Err(resource(PredicateError::PrivateRepresentation));
    }
    if !input.path_condition().is_reachable() {
        return Err(InductiveCheckError::Arguments);
    }
    // All consumers recheck the canonical schema and definition, even finish.
    memory
        .validate()
        .map_err(|_| resource(PredicateError::InvalidDefinition))?;
    definition
        .body
        .validate_positions(
            &crate::vir::inductive_schema::Schema(memory),
            budget,
            definition.body.step.children.len() <= 1,
        )
        .map_err(InductiveCheckError::Definition)?;
    if definition.body.step.children.len() > 1 {
        // The visible holder is always the actual root SSA of this Base.
        match effect {
            EmptyEffect::Move { .. } => return Err(InductiveCheckError::Arguments),
            EmptyEffect::Fold {
                holder, parameters, ..
            }
            | EmptyEffect::Refold {
                holder, parameters, ..
            } if parameters.first().is_none_or(|v| v.id.get() != holder.0) => {
                return Err(InductiveCheckError::Arguments);
            }
            _ => {}
        }
        super::composition::audit(input, budget).map_err(resource)?;
    }
    let mut output = input.clone();
    if let EmptyEffect::Fold {
        holder,
        parameters,
        witnesses,
    } = effect
    {
        if output.predicates.contains(holder) {
            return Err(resource(PredicateError::HolderOccupied));
        }
        if output.predicates.len() >= MAX_PREDICATE_INSTANCES {
            return Err(resource(PredicateError::Budget));
        }
        let (arguments, frozen_witnesses) = check_actuals(
            input, memory, definition, parameters, witnesses, opened, budget,
        )?;
        let id = output.fresh_inductive_id()?;
        output.predicates.inductive.insert(
            *holder,
            InductiveInstance {
                id,
                opaque_origin: None,
                definition: definition.clone(),
                memory: memory.clone(),
                arguments,
                witnesses: frozen_witnesses,
                opening: None,
                folded: true,
                stale: false,
                construction: instance::Construction::Base,
            },
        );
        return Ok(output);
    }
    let (holder, expected) = match effect {
        EmptyEffect::Unfold { holder, instance }
        | EmptyEffect::Refold {
            holder, instance, ..
        }
        | EmptyEffect::Finish { holder, instance } => (*holder, *instance),
        EmptyEffect::Move {
            source, instance, ..
        } => (*source, *instance),
        EmptyEffect::Fold { .. } => unreachable!(),
    };
    let old = input
        .predicates
        .inductive
        .get(&holder)
        .ok_or(resource(PredicateError::MissingHolder))?;
    if !matches!(old.construction, instance::Construction::Base) {
        return Err(resource(PredicateError::UnsupportedStorage));
    }
    if old.id != expected {
        return Err(resource(PredicateError::InvalidBinding));
    }
    if old.definition != *definition || old.memory != *memory {
        return Err(resource(PredicateError::WrongDeclaration));
    }
    match effect {
        EmptyEffect::Unfold { .. } => {
            if !old.folded {
                return Err(resource(PredicateError::AlreadyUnfolded));
            }
            let opening = InductiveOpeningId(output.next_predicate_scope);
            output.next_predicate_scope = output
                .next_predicate_scope
                .checked_add(1)
                .ok_or(resource(PredicateError::Budget))?;
            let opened = output.predicates.inductive.get_mut(&holder).unwrap();
            opened.folded = false;
            opened.opening = Some(super::cleanup::Opening {
                id: opening,
                source_action: None,
                tail: Default::default(),
            });
        }
        EmptyEffect::Refold {
            parameters,
            witnesses,
            ..
        } => {
            if old.folded {
                return Err(resource(PredicateError::AlreadyFolded));
            }
            if old.stale {
                return Err(resource(PredicateError::InvalidBinding));
            }
            let (arguments, frozen_witnesses) = check_actuals(
                input, memory, definition, parameters, witnesses, opened, budget,
            )?;
            if arguments != old.arguments {
                return Err(resource(PredicateError::InvalidBinding));
            }
            let closed = output.predicates.inductive.get_mut(&holder).unwrap();
            closed.folded = true;
            closed.opening = None;
            closed.witnesses = frozen_witnesses;
        }
        EmptyEffect::Move { destination, .. } => {
            if !old.folded {
                return Err(resource(PredicateError::OpenBoundary));
            }
            if output.predicates.contains(destination) {
                return Err(resource(PredicateError::HolderOccupied));
            }
            output
                .predicates
                .relocate(holder, *destination)
                .map_err(resource)?;
        }
        EmptyEffect::Finish { .. } => {
            if old.folded {
                return Err(resource(PredicateError::OutstandingCleanup));
            }
            output.predicates.inductive.remove(&holder);
            output.record_inductive_finish(old.id);
        }
        EmptyEffect::Fold { .. } => unreachable!(),
    }
    Ok(output)
}

#[cfg(test)]
mod tests;
