//! Atomic caller-side moves across a checked package summary.
//! The suspended state, including hidden children, never comes from an ensures
//! clause. This frame is not a callee certificate; the call adapter supplies it.
use super::*;

mod drain;
pub(in crate::verifier) mod factory;
#[cfg(test)]
mod tests;

#[derive(Debug)]
pub(in crate::verifier) struct PreparedCall {
    caller: ResourceState,
    positions: Option<composition::reader::Selection>,
    // Only the unchanged-owner adapter can resume a suspended decomposition.
    resume: Option<(ResourceState, ConcatenationWitness)>,
    holder: PredicateHolder,
    head: HeadCarrier,
    hidden: Vec<InductiveInstanceId>,
    borrowed: Option<super::super::borrow::ClosedBorrow>,
    // Caller-owned, never a second input or part of the callee footprint.
    detached: Option<PredicateHolder>,
}

pub(in crate::verifier) fn prepare_positions(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    binding: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<PreparedCall, PredicateError> {
    let selected = composition::reader::Selection::prepare(
        caller, memory, definition, parameters, binding, budget,
    )?;
    Ok(PreparedCall {
        caller: caller.clone(),
        resume: None,
        holder: PredicateHolder(binding.pointer.get()),
        head: selected.head.clone(),
        positions: Some(selected),
        hidden: vec![],
        borrowed: None,
        detached: None,
    })
}

/// Accept the returned SSA coordinate instead of the original allocating
/// pointer only while the very same folded step owns the supplied permission.
/// Do not try other carriers or repair a lost binding using pointer equality.
pub(in crate::verifier) fn prepare_successor_call(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<PreparedCall, InductiveCheckError> {
    let mut rebound = None;
    for (&holder, instance) in &caller.predicates.inductive {
        budget
            .charge(1)
            .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
        let Some(step) = instance.construction.step() else {
            continue;
        };
        if step.returned_root != Some(head.pointer)
            || !step
                .binding
                .is_some_and(|b| b.permission == head.permission && b.pointer != head.pointer)
        {
            continue;
        }
        if rebound.is_some() {
            return Err(InductiveCheckError::Resource(
                PredicateError::AliasedAuthority,
            ));
        }
        rebound = Some(step::transfer_step_with_budget(
            caller,
            memory,
            definition,
            definition.module,
            &StepEffect::Move {
                source: holder,
                destination: holder,
                instance: instance.id,
                head,
            },
            None,
            budget,
        )?);
    }
    prepare_call(
        rebound.as_ref().unwrap_or(caller),
        memory,
        definition,
        parameters,
        head,
        budget,
    )
}

pub(in crate::verifier) fn prepare_call(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    head: PredicateBinding,
    budget: &mut LogicBudget,
) -> Result<PreparedCall, InductiveCheckError> {
    prepare_with_frame::<false>(caller, memory, definition, parameters, head, budget)
}

pub(in crate::verifier) fn prepare_with_frame<const UNCHANGED: bool>(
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
    let mut has_base = false;
    let arguments = snapshot(caller, definition, parameters, budget)?;
    let mut detached = None;
    for (holder, instance) in &caller.predicates.inductive {
        if UNCHANGED && caller.has_detached_head(*holder) {
            if detached.replace(*holder).is_some()
                || instance.definition != *definition
                || instance.memory != *memory
            {
                return Err(invalid());
            }
            relink::check_detached_frame(caller, *holder, budget)?;
            continue;
        }
        closed::check(caller, instance, budget)?;
        has_base |= matches!(instance.construction, Construction::Base);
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
    // A base package is selected by logical arguments, not a carrier ID.
    // Different snapshots alone do not establish unequal runtime values.
    let holder = selected.ok_or(InductiveCheckError::Resource(if has_base {
        PredicateError::UnprovedRepresentation
    } else {
        PredicateError::NoMatchingCarrier
    }))?;
    check_argument(caller, memory, definition, holder, parameters, head, budget)?;
    let package = &caller.predicates.inductive[&holder];
    if detached.is_some() && package.construction.step().is_none() {
        return Err(invalid());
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
        resume: None,
        holder,
        head: argument_carrier(
            caller, memory, definition, package, parameters, head, budget,
        )?,
        hidden,
        positions: None,
        detached,
        borrowed: None,
    })
}

/// Prove the whole precondition in a private view. The verified leaf can
/// return only that unchanged whole, so the caller keeps its original cut
/// witness and both responsibilities. Never reconstruct a suffix from raw bits.
pub(in crate::verifier) fn prepare_concatenation(
    caller: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    parameters: &[VirValue],
    head: PredicateBinding,
    application: (
        u32,
        &crate::predicate_logic::auxiliary::CheckedDeclaration<VirMemoryAccess>,
        &[VirValue],
    ),
    budget: &mut LogicBudget,
) -> Result<PreparedCall, InductiveCheckError> {
    use super::super::transform::{
        PackageSelection, TransformEffect, TransformRequest, transfer_transform,
    };
    use crate::predicate_logic::auxiliary::Claim;
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let (id, helper, arguments) = application;
    let initial = budget.remaining();
    let Claim::Spatial(premise) = &helper.definition.premise else {
        return Err(invalid());
    };
    let [prefix, suffix] = premise.segments.as_slice() else {
        return Err(invalid());
    };
    let mut select = |slots: &[u32]| {
        let values = slots
            .iter()
            .map(|s| arguments.get(*s as usize).copied().ok_or_else(invalid))
            .collect::<Result<Vec<_>, _>>()?;
        let expected = snapshot(caller, definition, &values, budget)?;
        let mut found = None;
        for (holder, package) in &caller.predicates.inductive {
            budget
                .charge(1)
                .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
            if package.arguments == expected
                && package.definition == *definition
                && package.memory == *memory
                && found
                    .replace(PackageSelection {
                        holder: *holder,
                        instance: package.id,
                    })
                    .is_some()
            {
                return Err(invalid());
            }
        }
        found.ok_or(InductiveCheckError::Resource(PredicateError::MissingHolder))
    };
    let left = select(&prefix.arguments)?;
    let right = select(&suffix.arguments)?;
    let mut end = &caller.predicates.inductive[&left.holder];
    let original = end.construction.carrier().ok_or_else(invalid)?;
    while let Some(step) = end.construction.step() {
        budget
            .charge(1)
            .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
        end = caller
            .predicates
            .sealed_inductive
            .get(&step.tail)
            .ok_or_else(invalid)?;
    }
    let view = transfer_transform(
        caller,
        &TransformRequest {
            memory,
            definition,
            module: definition.module,
            helper,
            arguments,
            effect: TransformEffect::Concatenate {
                left,
                right,
                end: end.id,
                destination: left.holder,
            },
        },
        budget,
    )?;
    let mut frame = prepare_call(&view, memory, definition, parameters, head, budget)?;
    if frame.holder != left.holder || &frame.head != original {
        return Err(invalid());
    }
    frame.resume = Some((
        caller.clone(),
        ConcatenationWitness {
            helper: id,
            arguments: arguments.to_vec(),
            inputs: [left, right],
            boundary: end.id,
            whole: view.predicates.inductive[&left.holder].id,
            work: initial - budget.remaining(),
        },
    ));
    Ok(frame)
}

// Apply the definite post-state to exactly the argument previously checked
// by prepare_call, after opening its concrete constructor (if any).
fn retire_argument(
    state: &mut ResourceState,
    head: &HeadCarrier,
) -> Result<(), InductiveCheckError> {
    let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
    let binding = head.binding.ok_or_else(invalid)?;
    if state.value(binding.permission) != Some(&AbstractValue::Permission(head.permission))
        || state.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
    {
        return Err(invalid());
    }
    state
        .allocation_mut(head.allocation)
        .ok_or_else(invalid)?
        .mark_dead();
    *state.value_mut(binding.permission).ok_or_else(invalid)? = AbstractValue::Permission(
        head.permission
            .with_availability(PermissionAvailability::Consumed),
    );
    Ok(())
}

fn finish_base(
    input: &ResourceState,
    holder: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let base = &input.predicates.inductive[&holder];
    let instance = base.id;
    let apply = |state: &ResourceState, effect, budget: &mut LogicBudget| {
        empty::transfer_empty_with_budget(
            state,
            &base.memory,
            &base.definition,
            base.definition.module,
            &effect,
            None,
            budget,
        )
    };
    let opened = apply(input, EmptyEffect::Unfold { holder, instance }, budget)?;
    apply(&opened, EmptyEffect::Finish { holder, instance }, budget)
}

impl PreparedCall {
    pub(in crate::verifier) fn concatenation(&self) -> Option<&ConcatenationWitness> {
        self.resume.as_ref().map(|(_, witness)| witness)
    }

    /// Temporary root-only authority for ordinary contract checks. Interior
    /// permissions stay consumed; this view is never committed to the caller.
    pub(in crate::verifier) fn abi_view(&self) -> ResourceState {
        let mut view = self.caller.clone();
        if let Some(selected) = &self.positions {
            for (h, _, _) in &selected.members {
                view.predicates.compositions.remove(h);
            }
        }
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

    /// Only a directly forwarded opaque owner anchors a caller-relative
    /// footprint. A concrete client or temporary concatenation is not a relay.
    pub(in crate::verifier) fn forwarded_owner(&self) -> Option<AbstractPointer> {
        (self.positions.is_none()
            && self.resume.is_none()
            && self.borrowed.is_none()
            && matches!(
                self.caller.predicates.inductive[&self.holder].construction,
                Construction::Opaque(_)
            ))
        .then_some(self.head.pointer)
    }

    pub(in crate::verifier) fn has_attached_child(&self) -> bool {
        self.hidden
            .first()
            .and_then(|id| self.caller.predicates.sealed_inductive.get(id))
            .and_then(|child| child.construction.step())
            .is_some_and(|s| s.attached_to.is_some())
    }

    pub(in crate::verifier) fn root(&self) -> AbstractAllocationId {
        self.head.allocation
    }

    /// Instantiate the already replayed successor relation on the original
    /// concrete package. Read before retirement and commit only after the
    /// ordinary consumption checks. The result is never a permission.
    pub(in crate::verifier) fn consume_returning_successor(
        self,
        parameters: Vec<VirValue>,
        result: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
        let parent = &self.caller.predicates.inductive[&self.holder];
        let body = &parent.definition.body;
        let profile = crate::predicate_logic::auxiliary::induction::segment_shape(body)
            .ok_or_else(invalid)?;
        let (value, expected) = match &parent.construction {
            Construction::Base => {
                let end = parameters.get(profile.end).ok_or_else(invalid)?;
                (
                    actual(&self.caller, *end, LogicType::Address(profile.ty))?,
                    parent.arguments.get(profile.end),
                )
            }
            Construction::Step(step) => {
                let shape = body
                    .validate(
                        &crate::vir::inductive_schema::Schema(&parent.memory),
                        budget,
                    )
                    .map_err(InductiveCheckError::Definition)?;
                let observed = Observations {
                    state: &self.caller,
                    memory: &parent.memory,
                    shape: &shape,
                    head: Some(step.allocation),
                    retired_back_link: None,
                }
                .address_field(shape.root, profile.field)
                .map_err(|_| invalid())?;
                let child = self
                    .caller
                    .predicates
                    .sealed_inductive
                    .get(&step.tail)
                    .ok_or_else(invalid)?;
                (observed, child.arguments.get(profile.root))
            }
            _ => return Err(invalid()),
        };
        let BranchValue::Address { value: pointer, .. } = value else {
            return Err(invalid());
        };
        if expected != Some(&instance::snapshot_value(value, budget)?) {
            return Err(invalid());
        }
        let holder = self.holder;
        let mut state = self.consume_head(parameters, budget)?;
        state
            .define_value(result, AbstractValue::Pointer(pointer))
            .map_err(|_| invalid())?;
        if let Some(remaining) = state.predicates.inductive.get_mut(&holder) {
            let step = remaining.construction.step_mut().ok_or_else(invalid)?;
            if step.pointer != pointer || step.binding.is_none() || step.returned_root.is_some() {
                return Err(invalid());
            }
            step.returned_root = Some(result);
        }
        Ok(state)
    }

    /// Called only for a closed head-consuming leaf, after checking definite
    /// death in every world. Unpack the original concrete chain, never an ABI
    /// view or a clause-produced substitute. The remaining package takes the
    /// old visible holder but keeps its own instance and original SSA pair.
    pub(in crate::verifier) fn consume_head(
        self,
        parameters: Vec<VirValue>,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        let invalid = || InductiveCheckError::Resource(PredicateError::InvalidBinding);
        if self.borrowed.is_some()
            || self.resume.is_some()
            || self.detached.is_some()
            || !matches!(
                self.head.allocation,
                AbstractAllocationId::VirAllocationSite(_)
            )
        {
            return Err(invalid());
        }
        let holder = self.holder;
        let parent = &self.caller.predicates.inductive[&holder];
        if matches!(parent.construction, Construction::Base) {
            // prepare_call checked an independent, available endpoint Own.
            // Only this explicitly moved ABI owner is consumed, never a raw end.
            if !self.hidden.is_empty() {
                return Err(invalid());
            }
            let mut state = finish_base(&self.caller, holder, budget)?;
            retire_argument(&mut state, &self.head)?;
            cleanup::check_retired(&state, &self.head).map_err(InductiveCheckError::Resource)?;
            return Ok(state);
        }
        let head = parent.construction.step().ok_or_else(invalid)?;
        if self.hidden.first() != Some(&head.tail) || head.carrier != self.head {
            return Err(invalid());
        }
        let memory = &parent.memory;
        let definition = &parent.definition;
        let module = definition.module;
        let tail = (0..=MAX_PREDICATE_INSTANCES as u32)
            .map(PredicateHolder)
            .find(|h| !self.caller.predicates.contains(h))
            .ok_or_else(invalid)?;
        let mut state = step::transfer_step_with_budget(
            &self.caller,
            memory,
            definition,
            module,
            &StepEffect::Unfold {
                holder,
                instance: parent.id,
                parameters,
                witnesses: vec![None; definition.body.step.witnesses.len()],
                tail,
            },
            None,
            budget,
        )?;
        let opening = state.inductive_opening(holder).ok_or_else(invalid)?;
        retire_argument(&mut state, head)?;
        state = step::transfer_step_with_budget(
            &state,
            memory,
            definition,
            module,
            &StepEffect::Finish {
                holder,
                instance: parent.id,
                opening,
                tail: TailDisposition::Retain { holder: tail },
            },
            None,
            budget,
        )?;
        let child = state
            .inductive_predicate_instance(tail)
            .ok_or_else(invalid)?;
        if child.id != head.tail {
            return Err(invalid());
        }
        closed::check(&state, child, budget)?;
        let instance = child.id;
        match &child.construction {
            Construction::Step(next) => step::transfer_step_with_budget(
                &state,
                memory,
                definition,
                module,
                &StepEffect::Move {
                    source: tail,
                    destination: holder,
                    instance,
                    head: next.binding.ok_or_else(invalid)?,
                },
                None,
                budget,
            ),
            Construction::Base => finish_base(&state, tail, budget),
            _ => Err(invalid()),
        }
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
        if let Some(selected) = self.positions {
            if self.resume.is_some()
                || self.detached.is_some()
                || self.head != selected.head
                || !self.hidden.is_empty()
            {
                return Err(invalid());
            }
            return selected
                .resume(&self.caller, self.holder, result, budget)
                .map_err(InductiveCheckError::Resource);
        }
        let imported = matches!(
            self.head.allocation,
            AbstractAllocationId::SummaryInstance { .. }
        );
        if imported {
            factory::check_selection(&self).map_err(InductiveCheckError::Resource)?;
        }
        let mut output = self.resume.map_or(self.caller, |(state, _)| state);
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
        if imported {
            factory::check_frame(&output).map_err(InductiveCheckError::Resource)?;
        }
        if let Some(holder) = self.detached {
            relink::check_detached_frame(&output, holder, budget)?;
        }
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
        resume: None,
        holder,
        head: package.construction.carrier().unwrap().clone(),
        hidden,
        positions: None,
        detached: None,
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
