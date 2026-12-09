//! One atomic caller-side move across a checked unchanged-package summary.
//! The suspended state, including hidden children, never comes from an ensures
//! clause. This frame is not a callee certificate; the call adapter supplies it.
use super::*;

#[cfg(test)]
mod tests;

#[derive(Debug)]
pub(in crate::verifier) struct PreparedCall {
    caller: ResourceState,
    holder: PredicateHolder,
    head: HeadCarrier,
    hidden: Vec<InductiveInstanceId>,
    borrowed: Option<super::super::borrow::ClosedBorrow>,
}

pub(in crate::verifier) fn prepare_call(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<PreparedCall, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    if !caller.path_condition().is_reachable() || !caller.predicates.finite.is_empty() {
        return Err(invalid());
    }
    let mut selected = None;
    let arguments = snapshot(caller, definition, parameters, budget)?;
    for (holder, instance) in &caller.predicates.inductive {
        closed::check(caller, instance, budget)?;
        let candidate = instance
            .construction
            .carrier()
            .is_some_and(|h| h.binding == Some(head))
            || matches!(instance.construction, Construction::Base)
                && instance.definition == *definition
                && instance.memory == *memory
                && instance.arguments == arguments;
        if candidate && selected.replace(*holder).is_some() {
            return Err(invalid());
        }
    }
    let holder = selected.ok_or_else(invalid)?;
    check_argument(caller, memory, definition, holder, parameters, head, budget)?;
    let package = &caller.predicates.inductive[&holder];
    let mut hidden = Vec::new();
    let mut current = package;
    while let Some(step) = current.construction.step() {
        budget
            .charge(1)
            .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
        hidden.push(step.tail);
        current = caller
            .predicates
            .sealed_inductive
            .get(&step.tail)
            .ok_or_else(invalid)?;
    }
    Ok(PreparedCall {
        caller: caller.clone(),
        holder,
        head: argument_carrier(
            caller, memory, definition, package, parameters, head, budget,
        )?,
        hidden,
        borrowed: None,
    })
}

impl PreparedCall {
    /// Temporary root-only authority for ordinary contract checks. Interior
    /// permissions stay consumed; this view is never committed to the caller.
    pub(in crate::verifier) fn abi_view(&self) -> ResourceState {
        let mut view = self.caller.clone();
        view.predicates.inductive.remove(&self.holder);
        for id in &self.hidden {
            view.predicates.sealed_inductive.remove(id);
        }
        let (binding, permission) = if let Some(borrowed) = self.borrowed {
            (
                borrowed.binding,
                super::super::borrow::loan_permission(&self.head, borrowed.effect.loan),
            )
        } else {
            (self.head.binding.unwrap(), self.head.permission)
        };
        *view.value_mut(binding.permission).unwrap() = AbstractValue::Permission(permission);
        view
    }

    pub(in crate::verifier) fn root(&self) -> AbstractAllocationId {
        self.head.allocation
    }

    /// Consume this frame once. Only the two new SSA values and the actual
    /// carrier binding change; all concrete/opaque children keep their IDs.
    pub(in crate::verifier) fn return_unchanged(
        self,
        result: PredicateBinding,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
        if self.borrowed.is_some() {
            return Err(invalid());
        }
        if result.pointer == result.permission
            || self.caller.value(result.pointer).is_some()
            || self.caller.value(result.permission).is_some()
        {
            return Err(invalid());
        }
        let mut output = self.caller;
        let empty = matches!(
            output.predicates.inductive[&self.holder].construction,
            Construction::Base
        );
        let consumed = self
            .head
            .permission
            .with_availability(PermissionAvailability::Consumed);
        // Nonempty packages already consumed this permission at fold. Empty
        // packages did not: consume the independently transferred endpoint owner
        // now, before exposing its returned SSA permission.
        *output
            .value_mut(self.head.binding.unwrap().permission)
            .ok_or_else(invalid)? = AbstractValue::Permission(consumed);
        output
            .define_value(result.pointer, AbstractValue::Pointer(self.head.pointer))
            .map_err(|_| invalid())?;
        output
            .define_value(
                result.permission,
                AbstractValue::Permission(if empty {
                    self.head.permission
                } else {
                    consumed
                }),
            )
            .map_err(|_| invalid())?;
        if let Some(carrier) = output
            .predicates
            .inductive
            .get_mut(&self.holder)
            .unwrap()
            .construction
            .carrier_mut()
        {
            carrier.binding = Some(result);
        }
        closed::check(&output, &output.predicates.inductive[&self.holder], budget)?;
        if empty {
            let package = &output.predicates.inductive[&self.holder];
            let shape = package
                .definition
                .body
                .validate(
                    &crate::vir::inductive_schema::Schema(&package.memory),
                    budget,
                )
                .map_err(InductiveCheckError::Definition)?;
            check_head_owner(&output, &package.memory, shape.pointee, result)
                .map_err(InductiveCheckError::Resource)?;
        }
        Ok(output)
    }
}

/// Borrowed actuals must already reserve an entire real package. A head loan
/// with equal pointer bits cannot satisfy this precondition.
pub(in crate::verifier) fn prepare_borrow_call(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    binding: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<PreparedCall, InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    if !caller.path_condition().is_reachable() || !caller.predicates.finite.is_empty() {
        return Err(invalid());
    }
    let (&holder, package) = caller
        .predicates
        .inductive
        .iter()
        .find(|(_, p)| {
            p.construction
                .carrier()
                .and_then(|h| h.borrowing)
                .is_some_and(|b| b.binding == binding)
        })
        .ok_or_else(invalid)?;
    let borrowed = caller
        .check_inductive_borrow(holder)
        .map_err(InductiveCheckError::Resource)?;
    if package.definition != *definition
        || package.memory != *memory
        || package.arguments != snapshot(caller, definition, parameters, budget)?
    {
        return Err(invalid());
    }
    for (other, p) in &caller.predicates.inductive {
        if *other != holder {
            closed::check(caller, p, budget)?;
        }
    }
    let mut hidden = Vec::new();
    let mut current = package;
    while let Some(step) = current.construction.step() {
        budget
            .charge(1)
            .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
        hidden.push(step.tail);
        current = caller
            .predicates
            .sealed_inductive
            .get(&step.tail)
            .ok_or_else(invalid)?;
    }
    Ok(PreparedCall {
        caller: caller.clone(),
        holder,
        head: package.construction.carrier().unwrap().clone(),
        hidden,
        borrowed: Some(borrowed),
    })
}

impl PreparedCall {
    pub(in crate::verifier) fn return_borrowed(
        self,
        permission: VirValueId,
    ) -> Result<ResourceState, InductiveCheckError> {
        let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
        let borrowed = self.borrowed.ok_or_else(invalid)?;
        if self.caller.value(permission).is_some() {
            return Err(invalid());
        }
        let mut next = self.caller;
        next.define_value(
            permission,
            AbstractValue::Permission(
                super::super::borrow::loan_permission(&self.head, borrowed.effect.loan)
                    .with_availability(PermissionAvailability::Consumed),
            ),
        )
        .map_err(|_| invalid())?;
        let loan = next.loan_mut(borrowed.effect.loan).ok_or_else(invalid)?;
        if !loan.remove_authority(borrowed.binding.permission) {
            return Err(invalid());
        }
        loan.add_authority(permission);
        next.predicates
            .inductive
            .get_mut(&self.holder)
            .unwrap()
            .construction
            .carrier_mut()
            .unwrap()
            .borrowing
            .as_mut()
            .unwrap()
            .binding
            .permission = permission;
        next.check_inductive_borrow(self.holder)
            .map_err(InductiveCheckError::Resource)?;
        Ok(next)
    }
}
