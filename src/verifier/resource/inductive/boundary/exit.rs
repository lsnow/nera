//! Function-body exit adaptation. The entry ledger supplies the original
//! obligation; an ensures declaration never creates or replaces that obligation.
use super::*;

#[derive(Clone, Copy)]
pub(in crate::verifier) enum ExitArgument {
    Entry(VirValue),
    Result(VirValue),
}

#[allow(clippy::too_many_arguments)]
pub(in crate::verifier) fn return_at_exit(
    entry: &ResourceState,
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    entry_holder: PredicateHolder,
    parameters: &[ExitArgument],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    if !entry.path_condition().is_reachable()
        || !input.path_condition().is_reachable()
        || input.allocations.values().any(|a| a.cursor.is_some())
    {
        return Err(invalid());
    }
    let original = entry
        .predicates
        .inductive
        .get(&entry_holder)
        .ok_or_else(invalid)?;
    let Construction::Opaque(original_head) = &original.construction else {
        return Err(invalid());
    };
    if original.opaque_origin != Some(original.id)
        || original.definition != *definition
        || original.memory != *memory
        || parameters.len() != definition.body.parameters.len()
        || entry.allocation(original_head.allocation) != input.allocation(original_head.allocation)
    {
        return Err(invalid());
    }
    memory.validate().map_err(|_| invalid())?;
    let (root, _) = definition
        .body
        .opaque_root(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    if !matches!(parameters[root as usize], ExitArgument::Result(value) if value.id == head.pointer)
    {
        return Err(invalid());
    }
    closed::check(entry, original, budget)?;
    let arguments = parameters
        .iter()
        .zip(&definition.body.parameters)
        .map(|(value, parameter)| {
            budget
                .charge(1)
                .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
            let (state, value) = match value {
                ExitArgument::Entry(value) => (entry, *value),
                ExitArgument::Result(value) => (input, *value),
            };
            super::super::instance::snapshot_value(actual(state, value, parameter.ty)?, budget)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut selected = None;
    for (holder, package) in &input.predicates.inductive {
        budget
            .charge(1)
            .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
        if package
            .construction
            .carrier()
            .is_some_and(|carrier| carrier.binding == Some(head) && carrier.storage.is_none())
            && selected.replace(*holder).is_some()
        {
            return Err(invalid());
        }
    }
    let assumption = AssumedParameter {
        origin: original.id,
        definition: original.definition.clone(),
        memory: original.memory.clone(),
        arguments: original.arguments.clone(),
    };
    return_frozen_parameter(
        input,
        &assumption,
        selected.ok_or_else(invalid)?,
        &arguments,
        budget,
    )
}
