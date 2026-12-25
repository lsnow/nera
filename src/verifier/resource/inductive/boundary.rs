//! Conditional body-entry / unchanged-return rules for an opaque parameter.
//! These are assumptions for checking a body, NOT caller proofs or callable
//! certificates. Callers must independently export a matching closed package
//! and obtain a published summary preserving its disposition.
//!
//! The ordinary owner ABI supplies the root carrier. No raw pointer creates
//! authority and no interior allocation is materialized. Guarded unfolding is
//! handled by the opaque adapter. The ID names the unenumerated responsibility.
use super::instance::{Argument, Construction, snapshot};
use super::step::HeadCarrier;
use super::*;
// The isolated execution model is a test oracle. Production calls use the
// checked summary adapter below and never enter a second execution path.
#[cfg(test)]
mod call;
#[cfg(test)]
pub use call::enter_call;
pub(in crate::verifier) mod borrowed;
pub(in crate::verifier) mod caller;
pub(in crate::verifier) use caller::{PreparedCall, prepare_call};
/// Diagnostic witness scoped to one call observation. The two input packages
/// resume with the same identities; `whole` exists only in the temporary view.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConcatenationWitness {
    pub helper: u32,
    pub arguments: Vec<VirValue>,
    pub inputs: [super::transform::PackageSelection; 2],
    pub boundary: InductiveInstanceId,
    pub whole: InductiveInstanceId,
    pub work: usize,
}

mod exit;
pub(in crate::verifier) use exit::{ExitArgument, return_at_exit};

/// Caller-side precondition check. Unlike `assume_parameter`, this requires an
/// already established closed package and checks its actual arguments/carrier.
/// This read-only check does not consume the call argument or certify a callee.
#[allow(clippy::too_many_arguments)]
pub fn check_argument(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    holder: PredicateHolder,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if parameters.len() != definition.body.parameters.len() {
        return Err(InductiveCheckError::Arguments);
    }
    let instance = input
        .predicates
        .inductive
        .get(&holder)
        .ok_or(resource(PredicateError::MissingHolder))?;
    argument_carrier(
        input, memory, definition, instance, parameters, head, budget,
    )?;
    let arguments = parameters
        .iter()
        .zip(&definition.body.parameters)
        .map(|(value, parameter)| actual(input, *value, parameter.ty))
        .collect::<Result<Vec<_>, _>>()?;
    package::ClosedPackage::visible(input, holder, instance.id, budget)?
        .matches(definition, memory, arguments, budget)?;
    Ok(())
}

/// An empty predicate has no node authority. Passing it with an Own argument
/// requires a separate, real endpoint owner; the predicate never supplies it.
/// Concrete/nonempty packages keep using their uniquely reserved carrier.
fn argument_carrier(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    instance: &InductiveInstance,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<HeadCarrier, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    if let Some(carrier) = instance.construction.carrier() {
        if carrier.binding != Some(head) || carrier.storage.is_some() {
            return Err(invalid());
        }
        return Ok(carrier.clone());
    }
    if !matches!(instance.construction, Construction::Base) {
        return Err(invalid());
    }
    let shape = definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    if parameters
        .get(shape.root as usize)
        .is_none_or(|v| v.id != head.pointer)
    {
        return Err(invalid());
    }
    let allocation = check_head_owner(input, memory, shape.pointee, head)
        .map_err(InductiveCheckError::Resource)?;
    let Some(AbstractValue::Pointer(pointer)) = input.value(head.pointer).copied() else {
        return Err(invalid());
    };
    let Some(AbstractValue::Permission(permission)) = input.value(head.permission).copied() else {
        return Err(invalid());
    };
    Ok(HeadCarrier {
        allocation,
        binding: Some(head),
        storage: None,
        borrowing: None,
        pointer,
        permission,
    })
}

/// Retained by the boundary adapter for one conditional body analysis. It is
/// not evidence that a precondition has been established at a call site.
#[derive(Debug)]
pub struct AssumedParameter {
    origin: InductiveInstanceId,
    definition: InductiveResourceDefinition,
    memory: VirMemorySchema,
    arguments: Vec<Argument>,
}

/// Assume a separated opaque predicate at body entry while reserving an
/// existing owner carrier. Ordinary caller validation must discharge this
/// assumption before any body result can be used as a call certificate.
#[allow(clippy::too_many_arguments)]
pub fn assume_parameter(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    holder: PredicateHolder,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<(ResourceState, AssumedParameter), InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if !input.path_condition().is_reachable()
        || parameters.len() != definition.body.parameters.len()
    {
        return Err(InductiveCheckError::Arguments);
    }
    memory
        .validate()
        .map_err(|_| resource(PredicateError::InvalidDefinition))?;
    let (root, pointee) = definition
        .body
        .opaque_root(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    if parameters[root as usize].id != head.pointer {
        return Err(resource(PredicateError::InvalidBinding));
    }
    if input.predicates.contains(&holder) {
        return Err(resource(PredicateError::HolderOccupied));
    }
    if input.predicates.len() >= MAX_PREDICATE_INSTANCES {
        return Err(resource(PredicateError::Budget));
    }
    let allocation = check_head_owner(input, memory, pointee, head).map_err(resource)?;
    let arguments = snapshot(input, definition, parameters, budget)?;
    let Some(AbstractValue::Pointer(pointer)) = input.value(head.pointer).copied() else {
        unreachable!()
    };
    let Some(AbstractValue::Permission(permission)) = input.value(head.permission).copied() else {
        unreachable!()
    };
    let id = InductiveInstanceId(input.next_predicate_scope);
    let next_scope = input
        .next_predicate_scope
        .checked_add(1)
        .ok_or(resource(PredicateError::Budget))?;
    let mut output = input.clone();
    output.next_predicate_scope = next_scope;
    *output.value_mut(head.permission).unwrap() =
        AbstractValue::Permission(permission.with_availability(PermissionAvailability::Consumed));
    output.predicates.inductive.insert(
        holder,
        InductiveInstance {
            id,
            opaque_origin: Some(id),
            definition: definition.clone(),
            memory: memory.clone(),
            arguments: arguments.clone(),
            witnesses: vec![],
            opening: None,
            folded: true,
            stale: false,
            construction: Construction::Opaque(HeadCarrier {
                allocation,
                binding: Some(head),
                storage: None,
                borrowing: None,
                pointer,
                permission,
            }),
        },
    );
    Ok((
        output,
        AssumedParameter {
            origin: id,
            definition: definition.clone(),
            memory: memory.clone(),
            arguments,
        },
    ))
}

/// Discharge this body's obligation to return its exact opaque input unchanged.
/// The current record generation may be refreshed by a checked transform; the
/// unique entry origin, frozen arguments and held authority must still match.
/// Restores only the actual root owner ABI; it creates no tail-node permission.
pub fn return_parameter(
    input: &ResourceState,
    assumption: &AssumedParameter,
    holder: PredicateHolder,
    parameters: &[VirValue],
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    if parameters.len() != assumption.definition.body.parameters.len() {
        return Err(InductiveCheckError::Arguments);
    }
    let arguments = snapshot(input, &assumption.definition, parameters, budget)?;
    return_frozen_parameter(input, assumption, holder, &arguments, budget)
}

fn return_frozen_parameter(
    input: &ResourceState,
    assumption: &AssumedParameter,
    holder: PredicateHolder,
    arguments: &[Argument],
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    let package = input
        .predicates
        .inductive
        .get(&holder)
        .ok_or(resource(PredicateError::MissingHolder))?;
    if package.opaque_origin != Some(assumption.origin)
        || package.definition != assumption.definition
        || package.memory != assumption.memory
        || package.arguments != assumption.arguments
        || arguments != assumption.arguments
    {
        return Err(resource(PredicateError::InvalidBinding));
    }
    let Construction::Opaque(head) = &package.construction else {
        return Err(resource(PredicateError::InvalidBinding));
    };
    let binding = head
        .binding
        .ok_or(resource(PredicateError::UnsupportedStorage))?;
    closed::check(input, package, budget)?;
    for parent in input.predicates.inductive.values() {
        budget
            .charge(1)
            .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
        if parent
            .construction
            .step()
            .is_some_and(|head| head.tail == package.id)
        {
            return Err(resource(PredicateError::OutstandingCleanup));
        }
    }
    let mut output = input.clone();
    output.predicates.inductive.remove(&holder);
    *output.value_mut(binding.permission).unwrap() = AbstractValue::Permission(head.permission);
    Ok(output)
}
