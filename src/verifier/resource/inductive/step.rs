//! One-layer resource construction and opening. Closed tails live by identity in
//! the shared ledger, never as a flattened finite resource list or recursive
//! Rust value. SSA permission moves preserve closed tokens or open head cleanup;
//! source actions and general boundary transport remain gated.
use super::cleanup::{Opening, check_finish, check_opening};
use super::instance::snapshot;
use super::package::ClosedPackage;
use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct HeadTail {
    pub(super) carrier: HeadCarrier,
    pub(super) tail: InductiveInstanceId,
    /// Exclusive alternative to an SSA or typed storage binding. Only the
    /// direct parent's permission slot can deliver this exact sealed child.
    pub(super) attached_to: Option<InductiveInstanceId>,
    /// Historical address only. Issued by the old parent's checked Finish
    /// for this exact retained step; never inherited by a fresh constructor.
    pub(super) retired_predecessor: Option<AbstractAllocationId>,
    /// Additional pointer coordinate issued only by a checked consuming
    /// return. Never substitutes for a missing permission or binding.
    pub(super) returned_root: Option<VirValueId>,
    /// Root-only provenance after a checked edit. The original physical
    /// SummaryInstance numbers are never renumbered to fill a removed slot
    /// or to transfer an owner between construction sites.
    pub(super) residual: Option<std::sync::Arc<super::extraction::Residual>>,
}

impl std::ops::Deref for HeadTail {
    type Target = HeadCarrier;
    fn deref(&self) -> &Self::Target {
        &self.carrier
    }
}
impl std::ops::DerefMut for HeadTail {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.carrier
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct HeadCarrier {
    pub allocation: AbstractAllocationId,
    // SSA and typed storage are exclusive. Absence of both is a lost
    // binding unless the enclosing step has a checked direct attachment.
    pub(super) binding: Option<PredicateBinding>,
    pub(super) storage: Option<(AbstractAllocationId, ResourcePayloadKey)>,
    pub(super) borrowing: Option<super::borrow::ClosedBorrow>,
    pub(super) pointer: AbstractPointer,
    pub(super) permission: AbstractPermission,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepEffect {
    Fold {
        holder: PredicateHolder,
        parameters: Vec<VirValue>,
        witnesses: Vec<Option<VirValue>>,
        head: PredicateBinding,
        tail: PredicateHolder,
        tail_instance: InductiveInstanceId,
    },
    Unfold {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
        parameters: Vec<VirValue>,
        witnesses: Vec<Option<VirValue>>,
        tail: PredicateHolder,
    },
    Refold {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
        opening: InductiveOpeningId,
        parameters: Vec<VirValue>,
        witnesses: Vec<Option<VirValue>>,
        tail: PredicateHolder,
    },
    /// Rebind the pointer and ghost holder after a checked runtime permission
    /// move. The permission must already be this package's tracked carrier.
    Move {
        source: PredicateHolder,
        destination: PredicateHolder,
        instance: InductiveInstanceId,
        head: PredicateBinding,
    },
    Finish {
        holder: PredicateHolder,
        instance: InductiveInstanceId,
        opening: InductiveOpeningId,
        tail: TailDisposition,
    },
}

/// On success only the real head permission and package ledger change. A tail
/// must already exist under its unique identity; its root address never supplies
/// ownership. Every failure leaves the caller's complete input state untouched.
pub fn transfer_step(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    effect: &StepEffect,
) -> Result<ResourceState, InductiveCheckError> {
    transfer_step_with_budget(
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
pub(super) fn transfer_step_with_budget(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    effect: &StepEffect,
    opened: Option<&[Option<instance::Argument>]>,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if module != definition.module {
        return Err(resource(PredicateError::PrivateRepresentation));
    }
    if !input.path_condition().is_reachable() {
        return Err(InductiveCheckError::Arguments);
    }
    memory
        .validate()
        .map_err(|_| resource(PredicateError::InvalidDefinition))?;
    definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(memory), budget)
        .map_err(InductiveCheckError::Definition)?;
    let mut output = input.clone();
    match effect {
        StepEffect::Fold {
            holder,
            parameters,
            witnesses,
            head,
            tail,
            tail_instance,
        } => {
            if input.predicates.contains(holder) {
                return Err(resource(PredicateError::HolderOccupied));
            }
            let child = ClosedPackage::visible(input, *tail, *tail_instance, budget)?;
            let evaluation = check_branch_inputs(
                input,
                memory,
                &BranchRequest {
                    definition: &definition.body,
                    branch: BranchId::Step,
                    parameters,
                    witnesses,
                    head: Some(*head),
                },
                None,
                opened,
                budget,
            )?;
            let child = child.matches(
                definition,
                memory,
                evaluation
                    .child_arguments
                    .ok_or(InductiveCheckError::Arguments)?,
                budget,
            )?;
            let arguments = snapshot(input, definition, parameters, budget)?;
            let frozen_witnesses = witness::freeze(evaluation.witnesses, budget)?;
            let Some(AbstractValue::Pointer(pointer)) = input.value(head.pointer).copied() else {
                unreachable!()
            };
            let Some(AbstractValue::Permission(permission)) = input.value(head.permission).copied()
            else {
                unreachable!()
            };
            let AbstractProvenance::Known(allocation) = pointer.provenance() else {
                unreachable!()
            };
            let id = output.fresh_inductive_id()?;
            // Fold replaces one visible tail by one visible parent. Hidden
            // concrete construction records do not consume explicit-holder
            // capacity; they are backed by the existing allocation-slot budget.
            child.seal(&mut output).map_err(resource)?;
            let Some(AbstractValue::Permission(p)) = output.value_mut(head.permission) else {
                unreachable!()
            };
            p.mark_consumed();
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
                    construction: instance::Construction::Step(HeadTail {
                        carrier: HeadCarrier {
                            allocation,
                            binding: Some(*head),
                            storage: None,
                            borrowing: None,
                            pointer,
                            permission,
                        },
                        tail: *tail_instance,
                        attached_to: None,
                        retired_predecessor: None,
                        returned_root: None,
                        residual: None,
                    }),
                },
            );
        }
        StepEffect::Unfold {
            holder,
            instance,
            parameters,
            witnesses,
            tail,
        } => {
            let parent = input
                .predicates
                .inductive
                .get(holder)
                .ok_or(resource(PredicateError::MissingHolder))?;
            if parent.id != *instance || parent.stale {
                return Err(resource(PredicateError::InvalidBinding));
            }
            if parent.definition != *definition || parent.memory != *memory {
                return Err(resource(PredicateError::WrongDeclaration));
            }
            if !parent.folded {
                return Err(resource(PredicateError::AlreadyUnfolded));
            }
            let head = parent
                .construction
                .step()
                .ok_or(resource(PredicateError::InvalidBinding))?;
            if input.predicates.contains(tail) {
                return Err(resource(PredicateError::HolderOccupied));
            }
            if input.predicates.len() >= MAX_PREDICATE_INSTANCES {
                return Err(resource(PredicateError::Budget));
            }
            let child = ClosedPackage::child(input, *holder, *instance, budget)?;
            let binding = head
                .binding
                .ok_or(resource(PredicateError::MissingAuthority))?;
            if input.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
                || input.value(binding.permission)
                    != Some(&AbstractValue::Permission(
                        head.permission
                            .with_availability(PermissionAvailability::Consumed),
                    ))
            {
                return Err(resource(PredicateError::MissingAuthority));
            }
            // Prepare a candidate with this parent's head restored. Removing
            // only the parent allows the normal preflight to check separation
            // against every other active or sealed resource responsibility.
            output.predicates.inductive.remove(holder);
            *output.value_mut(binding.permission).unwrap() =
                AbstractValue::Permission(head.permission);
            let evaluation = check_branch_with_witnesses(
                &output,
                memory,
                &BranchRequest {
                    definition: &definition.body,
                    branch: BranchId::Step,
                    parameters,
                    witnesses,
                    head: Some(binding),
                },
                Some(parent),
                budget,
            )?;
            if snapshot(&output, definition, parameters, budget)? != parent.arguments {
                return Err(resource(PredicateError::InvalidBinding));
            }
            let child = child.matches(
                definition,
                memory,
                evaluation
                    .child_arguments
                    .ok_or(InductiveCheckError::Arguments)?,
                budget,
            )?;
            child.expose(&mut output, *tail).map_err(resource)?;
            let mut opened = parent.clone();
            opened.construction.step_mut().unwrap().returned_root = None;
            opened.folded = false;
            let opening = InductiveOpeningId(output.next_predicate_scope);
            output.next_predicate_scope = output
                .next_predicate_scope
                .checked_add(1)
                .ok_or(resource(PredicateError::Budget))?;
            opened.opening = Some(Opening {
                id: opening,
                source_action: None,
                tail: cleanup::TailReceipt::Pending,
            });
            output.predicates.inductive.insert(*holder, opened);
        }
        StepEffect::Refold {
            holder,
            instance,
            opening,
            parameters,
            witnesses,
            tail,
        } => {
            let parent = checked_parent(input, memory, definition, *holder, *instance)?;
            let head = check_opening(parent, *opening).map_err(resource)?;
            if parent.stale
                || parent.opening.as_ref().unwrap().tail != cleanup::TailReceipt::Pending
            {
                return Err(resource(PredicateError::InvalidBinding));
            }
            let child = ClosedPackage::visible(input, *tail, head.tail, budget)?;
            let binding = head
                .binding
                .ok_or(resource(PredicateError::MissingAuthority))?;
            if input.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
                || input.value(binding.permission)
                    != Some(&AbstractValue::Permission(head.permission))
            {
                return Err(resource(PredicateError::MissingAuthority));
            }
            // Exclude only this parent's cleanup reservation. Every other
            // active/sealed head still participates in separation checking.
            output.predicates.inductive.remove(holder);
            let evaluation = check_branch_inputs(
                &output,
                memory,
                &BranchRequest {
                    definition: &definition.body,
                    branch: BranchId::Step,
                    parameters,
                    witnesses,
                    head: Some(binding),
                },
                None,
                opened,
                budget,
            )?;
            if snapshot(&output, definition, parameters, budget)? != parent.arguments {
                return Err(resource(PredicateError::InvalidBinding));
            }
            let child = child.matches(
                definition,
                memory,
                evaluation
                    .child_arguments
                    .ok_or(InductiveCheckError::Arguments)?,
                budget,
            )?;
            child.seal(&mut output).map_err(resource)?;
            let Some(AbstractValue::Permission(p)) = output.value_mut(binding.permission) else {
                unreachable!()
            };
            p.mark_consumed();
            let mut closed = parent.clone();
            closed.folded = true;
            closed.opening = None;
            closed.witnesses = witness::freeze(evaluation.witnesses, budget)?;
            output.predicates.inductive.insert(*holder, closed);
        }
        StepEffect::Move {
            source,
            destination,
            instance,
            head,
        } => {
            let parent = checked_parent(input, memory, definition, *source, *instance)?;
            if source != destination && input.predicates.contains(destination) {
                return Err(resource(PredicateError::HolderOccupied));
            }
            super::carrier::check_rebinding(input, *source, parent, *head, budget)
                .map_err(resource)?;
            output
                .predicates
                .relocate(*source, *destination)
                .map_err(resource)?;
            let carrier = output
                .predicates
                .inductive
                .get_mut(destination)
                .and_then(|moved| moved.construction.carrier_mut())
                .ok_or(resource(PredicateError::InvalidBinding))?;
            carrier.binding = Some(*head);
        }
        StepEffect::Finish {
            holder,
            instance,
            opening,
            tail,
        } => {
            let parent = checked_parent(input, memory, definition, *holder, *instance)?;
            let head = check_opening(parent, *opening).map_err(resource)?;
            check_finish(input, head, parent.opening.as_ref().unwrap(), *tail).map_err(resource)?;
            if let TailDisposition::Retain { holder: child } = *tail {
                cleanup::retain_predecessor(input, &mut output, parent, child, budget)?;
            }
            output.predicates.inductive.remove(holder);
            output.record_inductive_finish(*instance);
        }
    }
    Ok(output)
}

fn checked_parent<'a>(
    input: &'a ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    holder: PredicateHolder,
    instance: InductiveInstanceId,
) -> Result<&'a InductiveInstance, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    let parent = input
        .predicates
        .inductive
        .get(&holder)
        .ok_or(resource(PredicateError::MissingHolder))?;
    if parent.id != instance {
        return Err(resource(PredicateError::InvalidBinding));
    }
    if parent.definition != *definition || parent.memory != *memory {
        return Err(resource(PredicateError::WrongDeclaration));
    }
    Ok(parent)
}

impl ResourceState {
    /// Identity of the direct child from this currently open step. This is
    /// internal bookkeeping, not yet induction evidence or a public theorem.
    pub fn inductive_direct_child(&self, holder: PredicateHolder) -> Option<InductiveInstanceId> {
        let parent = self.inductive_predicate_instance(holder)?;
        if parent.folded {
            return None;
        }
        let head = parent.construction.step()?;
        if parent.opening.as_ref()?.tail != cleanup::TailReceipt::Pending {
            return None;
        }
        let child = head.tail;
        self.predicates
            .inductive
            .values()
            .any(|i| i.id == child)
            .then_some(child)
    }
}

#[cfg(test)]
mod tests;
