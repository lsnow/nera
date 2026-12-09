//! Internal unchanged-tail call framing. Concrete caller responsibility stays
//! suspended; the body sees one opaque parameter regardless of tail length.
//! This does not install source interfaces or publish a verified body summary.
use super::*;

#[derive(Debug)]
pub struct OpaqueCallFrame {
    caller: ResourceState,
    assumption: AssumedParameter,
    root: AbstractAllocationId,
    projected: AbstractAllocation,
}

/// Enter an isolated body world for one owner-carried predicate. SSA input IDs
/// are reused only in this new namespace; non-root addresses get fresh body
/// origins so caller allocation IDs cannot alias fresh body allocations.
pub fn enter_call(
    caller: &ResourceState,
    function: crate::VirFunctionId,
    holder: PredicateHolder,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<(OpaqueCallFrame, ResourceState), InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if !caller.path_condition().is_reachable() {
        return Err(InductiveCheckError::Arguments);
    }
    // A suspended frame is still a boundary: unrelated open responsibilities
    // must not be hidden by entering an otherwise valid parameter.
    for instance in caller.predicates.inductive.values() {
        closed::check(caller, instance, budget)?;
    }
    if !caller.predicates.finite.is_empty() {
        return Err(resource(PredicateError::UnsupportedStorage));
    }
    let package = caller
        .predicates
        .inductive
        .get(&holder)
        .ok_or(resource(PredicateError::MissingHolder))?;
    check_argument(
        caller,
        &package.memory,
        &package.definition,
        holder,
        parameters,
        head,
        budget,
    )?;
    let carrier = argument_carrier(
        caller,
        &package.memory,
        &package.definition,
        package,
        parameters,
        head,
        budget,
    )?;
    let mut callee = ResourceState::new();
    callee.next_predicate_scope = caller.next_predicate_scope;
    let mut projected = caller.allocations[&carrier.allocation].clone();
    projected.clear_address_contents();
    projected.clear_scalar_contents();
    callee
        .allocations
        .insert(carrier.allocation, projected.clone());
    for parameter in parameters {
        let value = caller.values[&parameter.id];
        let value = match value {
            AbstractValue::Pointer(pointer)
                if !pointer.is_exact_null() && pointer != carrier.pointer =>
            {
                AbstractValue::Pointer(
                    AbstractPointer::new(
                        AbstractProvenance::Unknown,
                        U64Interval::unknown(),
                        GuaranteedAlignment::one(),
                    )
                    .with_domain(crate::VirPointerDomain::Unknown)
                    .with_memory_access(pointer.memory_access()),
                )
            }
            value => value,
        };
        if let Some(previous) = callee.values.insert(parameter.id, value)
            && previous != value
        {
            return Err(resource(PredicateError::InvalidBinding));
        }
    }
    if callee
        .values
        .insert(
            head.permission,
            AbstractValue::Permission(carrier.permission),
        )
        .is_some()
    {
        return Err(resource(PredicateError::InvalidBinding));
    }
    let ids = parameters.iter().map(|p| p.id).collect::<Vec<_>>();
    callee.seed_parameter_origins(function, &ids);
    callee.seed_address_origins(function, &ids);
    // Preserve established aliases, not accidental equality of Unknown values.
    for (position, parameter) in parameters.iter().enumerate() {
        budget
            .charge(position + 1)
            .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
        if let Some(previous) = package.arguments[..position]
            .iter()
            .position(|a| *a == package.arguments[position])
        {
            let source = parameters[previous].id;
            if let (Some(AbstractValue::Pointer(pointer)), Some(AbstractValue::Pointer(target))) = (
                callee.value(source).copied(),
                callee.value_mut(parameter.id),
            ) {
                target.address_origin = pointer.address_origin;
            }
        }
    }
    let (callee, assumption) = assume_parameter(
        &callee,
        &package.memory,
        &package.definition,
        holder,
        parameters,
        head,
        budget,
    )?;
    Ok((
        OpaqueCallFrame {
            caller: caller.clone(),
            assumption,
            root: carrier.allocation,
            projected,
        },
        callee,
    ))
}

impl OpaqueCallFrame {
    /// Only a restored, unchanged parameter and a cleaned body can resume the
    /// suspended caller. Interior records come from the private frame, never
    /// from a callee-provided list or declared ensures clause.
    pub fn resume(
        self,
        callee: &ResourceState,
        holder: PredicateHolder,
        parameters: &[VirValue],
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        let resource = InductiveCheckError::Resource;
        if !callee.path_condition().is_reachable() {
            return Err(InductiveCheckError::Arguments);
        }
        let returned = return_parameter(callee, &self.assumption, holder, parameters, budget)?;
        if returned.predicates.len() != 0 || !returned.predicates.sealed_inductive.is_empty() {
            return Err(resource(PredicateError::OutstandingCleanup));
        }
        if returned.allocation(self.root) != Some(&self.projected) {
            return Err(resource(PredicateError::InvalidBinding));
        }
        if !returned.loan_precision_losses.is_empty()
            || returned.loans.values().any(|loan| {
                loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty()
            })
        {
            return Err(resource(PredicateError::Borrowed));
        }
        for (id, allocation) in &returned.allocations {
            budget
                .charge(1)
                .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
            if *id != self.root
                && allocation.liveness() != LivenessState::Dead
                && allocation.ownership() != OwnershipState::Unowned
            {
                return Err(resource(PredicateError::OutstandingCleanup));
            }
        }
        let mut caller = self.caller;
        caller.next_predicate_scope = caller.next_predicate_scope.max(callee.next_predicate_scope);
        Ok(caller)
    }
}
