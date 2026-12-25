//! A standalone empty construction has one linear proof and zero owners.
//! Unlike a vacant edge it has an SSA holder, including after a call. All
//! coordinates are homogeneous nulls; replay still checks the full Base.
use super::*;
use InductiveCheckError as Error;
use instance::Argument;

type Snapshot = (Vec<Argument>, Vec<Argument>);

pub(in crate::verifier::resource::inductive) fn actuals(
    state: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    witnesses: &[Option<VirValue>],
    opened: Option<&[Option<Argument>]>,
    budget: &mut LogicBudget,
) -> Result<Snapshot, Error> {
    let body = &definition.body;
    let schema = crate::vir::inductive_schema::Schema(memory);
    let positions = body
        .validate_positions(&schema, budget, false)
        .map_err(Error::Definition)?;
    let shape = &positions[0];
    if positions.len() < 2
        || shape.root != 0
        || parameters.len() != body.parameters.len()
        || body
            .parameters
            .iter()
            .any(|p| p.ty != LogicType::Address(shape.pointee))
        || opened.is_some()
        || witnesses.len() != body.base.witnesses.len()
        || witnesses.iter().any(Option::is_some)
    {
        return Err(Error::Arguments);
    }
    let values = parameters
        .iter()
        .map(|&v| actual(state, v, LogicType::Address(shape.pointee)))
        .collect::<Result<Vec<_>, _>>()?;
    let observations = Observations {
        state,
        memory,
        shape,
        head: None,
        retired_back_link: None,
    };
    let evaluation = body
        .evaluate_positions(&schema, BranchId::Base, &values, &observations, budget)
        .map_err(Error::Branch)?;
    if !evaluation.children.is_empty()
        || !values
            .iter()
            .all(|v| matches!(v,BranchValue::Address{value,..} if value.is_exact_null()))
    {
        return Err(Error::Arguments);
    }
    Ok((
        instance::snapshot(state, definition, parameters, budget)?,
        witness::freeze(evaluation.witnesses, budget)?,
    ))
}

fn access(definition: &InductiveResourceDefinition) -> Result<VirMemoryAccess, E> {
    match definition.body.parameters.first().map(|p| p.ty) {
        Some(LogicType::Address(a)) => Ok(a),
        _ => Err(BAD),
    }
}

pub(super) fn replay(
    state: &ResourceState,
    holder: PredicateHolder,
    record: &InductiveInstance,
    budget: &mut LogicBudget,
) -> Result<(), E> {
    if record.branch() != Some(BranchId::Base)
        || record.stale
        || record.opaque_origin.is_some()
        || record.folded != record.opening.is_none()
        || record.definition.body.step.children.len() < 2
    {
        return Err(BAD);
    }
    let value = VirValue {
        id: VirValueId::new(holder.0),
        ty: VirType::Pointer {
            access: access(&record.definition)?,
        },
    };
    let body = &record.definition.body;
    let (args, witnesses) = actuals(
        state,
        &record.memory,
        &record.definition,
        &vec![value; body.parameters.len()],
        &vec![None; body.base.witnesses.len()],
        None,
        budget,
    )
    .map_err(E::from)?;
    if args != record.arguments || witnesses != record.witnesses {
        return Err(BAD);
    }
    Ok(())
}

/// Frozen definition and actual proof, without a callable callee holder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Base {
    definition: InductiveResourceDefinition,
    memory: VirMemorySchema,
    arguments: Vec<Argument>,
    witnesses: Vec<Argument>,
}
impl Base {
    pub(in crate::verifier) fn predicate(&self) -> crate::VirPredicateId {
        self.definition.declaration
    }
    pub(in crate::verifier) fn result_type(&self) -> Option<VirType> {
        Some(VirType::Pointer {
            access: access(&self.definition).ok()?,
        })
    }
    pub(in crate::verifier) fn export(
        state: &ResourceState,
        predicate: crate::VirPredicateId,
        value: VirValueId,
    ) -> Result<(Self, ResourceState), E> {
        factory::check_frame(state)?;
        let holder = PredicateHolder(value.get());
        let record = state.empty_predicate_instance(holder).ok_or(BAD)?;
        if record.declaration() != predicate
            || state.predicates.len() != 1
            || !state.allocations.is_empty()
        {
            return Err(BAD);
        }
        let mut view = state.clone();
        view.predicates.inductive.remove(&holder);
        Ok((
            Self {
                definition: record.definition.clone(),
                memory: record.memory.clone(),
                arguments: record.arguments.clone(),
                witnesses: record.witnesses.clone(),
            },
            view,
        ))
    }
    pub(in crate::verifier) fn import(
        &self,
        state: &ResourceState,
        resources: &[(AbstractAllocationId, u64)],
        results: &[VirValue],
    ) -> Result<ResourceState, E> {
        let &[result] = results else { return Err(BAD) };
        if !resources.is_empty() || Some(result.ty) != self.result_type() {
            return Err(BAD);
        }
        factory::check_frame(state)?;
        let definition = &self.definition;
        let holder = PredicateHolder(result.id.get());
        let next = transfer_empty(
            state,
            &self.memory,
            definition,
            definition.module,
            &EmptyEffect::Fold {
                holder,
                parameters: vec![result; definition.body.parameters.len()],
                witnesses: vec![None; definition.body.base.witnesses.len()],
            },
        )
        .map_err(E::from)?;
        let actual = next.empty_predicate_instance(holder).ok_or(BAD)?;
        if actual.arguments != self.arguments || actual.witnesses != self.witnesses {
            return Err(BAD);
        }
        factory::check_frame(&next)?;
        Ok(next)
    }
}

#[cfg(test)]
mod tests;
