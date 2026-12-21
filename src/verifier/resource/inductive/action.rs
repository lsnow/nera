//! Bind a local action to the current linear ledger, then immediately execute
//! it. Source/IR callers name typed actuals and carrier locations, never runtime
//! instance or opening IDs. This adapter performs no recursive proof search.
use super::*;

/// A selected constructor and its actual carriers. Selection is untrusted:
/// branch preflight still checks the guard, representation and exact tail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActionCarrier {
    Base,
    Opaque {
        head: PredicateBinding,
        tail: Option<PredicateHolder>,
    },
    Step {
        head: PredicateBinding,
        tail: PredicateHolder,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InductiveActionKind {
    /// An ordinary refold preserves identity. A checked singleton
    /// replacement retires the old opening and constructs a fresh instance.
    Fold {
        carrier: ActionCarrier,
        witnesses: Vec<Option<VirValue>>,
    },
    Unfold {
        carrier: ActionCarrier,
        witnesses: Vec<Option<VirValue>>,
    },
    /// A tail holder retains that exact child; None requires its real finish
    /// receipt. Empty packages accept neither a head nor a tail carrier.
    Finish {
        head: Option<PredicateBinding>,
        tail: Option<PredicateHolder>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductiveAction {
    pub holder: PredicateHolder,
    pub parameters: Vec<VirValue>,
    pub kind: InductiveActionKind,
}

/// This is an internal resource entry point, not source/VIR admission. Binding
/// and transition use the same immutable input; no reusable bound certificate
/// escapes. Any error leaves permissions, holders and identity counters intact.
pub fn transfer_action(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    action: &InductiveAction,
) -> Result<ResourceState, InductiveCheckError> {
    transfer_action_with_budget(
        input,
        memory,
        definition,
        module,
        action,
        &mut LogicBudget::default(),
    )
}

// Binding and branch validation share one operation budget.
pub(super) fn transfer_action_with_budget(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    action: &InductiveAction,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    transfer_action_inputs(input, memory, definition, module, action, None, budget)
}

fn transfer_action_inputs(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    action: &InductiveAction,
    opened: Option<&[Option<instance::Argument>]>,
    budget: &mut LogicBudget,
) -> Result<ResourceState, InductiveCheckError> {
    let resource = InductiveCheckError::Resource;
    if module != definition.module {
        return Err(resource(PredicateError::PrivateRepresentation));
    }
    // snapshot() deliberately zips an already checked signature. Check arity
    // here as unfold/finish do not otherwise evaluate a fresh branch request.
    if action.parameters.len() != definition.body.parameters.len()
        || action.parameters.len() > MAX_PARAMETERS
    {
        return Err(InductiveCheckError::Arguments);
    }
    if let InductiveActionKind::Fold { witnesses, .. }
    | InductiveActionKind::Unfold { witnesses, .. } = &action.kind
        && witnesses.len() > crate::predicate_logic::MAX_EXISTENTIALS
    {
        return Err(InductiveCheckError::Arguments);
    }
    let old = input.predicates.inductive.get(&action.holder);
    if let Some(old) = old {
        if old.definition != *definition || old.memory != *memory {
            return Err(resource(PredicateError::WrongDeclaration));
        }
        if matches!(old.construction, instance::Construction::BorrowedTail(_)) {
            if opened.is_some() {
                return Err(InductiveCheckError::Arguments);
            }
            return super::checked_borrow::open::transfer(input, old, action, budget);
        }
        let supplied = instance::snapshot(input, definition, &action.parameters, budget)?;
        if supplied != old.arguments {
            if opened.is_none()
                && definition
                    .body
                    .local_address_change(&old.arguments, &supplied)
            {
                return super::relink::replace_singleton(input, old, action, budget);
            }
            return Err(resource(PredicateError::InvalidBinding));
        }
    } else if !matches!(action.kind, InductiveActionKind::Fold { .. }) {
        return Err(resource(PredicateError::MissingHolder));
    }
    if let InductiveActionKind::Fold {
        carrier: ActionCarrier::Opaque { head, tail },
        witnesses,
    }
    | InductiveActionKind::Unfold {
        carrier: ActionCarrier::Opaque { head, tail },
        witnesses,
    } = &action.kind
    {
        if !witnesses.is_empty() || opened.is_some() {
            return Err(InductiveCheckError::Arguments);
        }
        let parent = old.ok_or(resource(PredicateError::MissingHolder))?;
        return super::opaque::transfer(
            input,
            parent,
            action.holder,
            *head,
            *tail,
            &action.parameters,
            matches!(action.kind, InductiveActionKind::Unfold { .. }),
            budget,
        );
    }
    let holder = action.holder;
    let parameters = || action.parameters.clone();
    let empty = |effect| Ok(BoundAction::Empty(effect));
    let step = |effect| Ok(BoundAction::Step(effect));
    let bound = match &action.kind {
        InductiveActionKind::Fold { carrier, witnesses } => match (old, carrier) {
            (None, ActionCarrier::Base) => empty(EmptyEffect::Fold {
                holder,
                parameters: parameters(),
                witnesses: witnesses.clone(),
            }),
            (None, ActionCarrier::Step { head, tail }) => {
                let child = input
                    .predicates
                    .inductive
                    .get(tail)
                    .ok_or(resource(PredicateError::MissingHolder))?;
                step(StepEffect::Fold {
                    holder,
                    parameters: parameters(),
                    witnesses: witnesses.clone(),
                    head: *head,
                    tail: *tail,
                    tail_instance: child.id,
                })
            }
            (Some(old), _) if old.folded => Err(resource(PredicateError::AlreadyFolded)),
            (Some(old), ActionCarrier::Base) if old.branch() == Some(BranchId::Base) => {
                empty(EmptyEffect::Refold {
                    holder,
                    instance: old.id,
                    parameters: parameters(),
                    witnesses: witnesses.clone(),
                })
            }
            (Some(old), ActionCarrier::Step { head, tail }) => {
                check_head_binding(old, Some(*head))?;
                step(StepEffect::Refold {
                    holder,
                    instance: old.id,
                    opening: input
                        .inductive_opening(holder)
                        .ok_or(resource(PredicateError::InvalidBinding))?,
                    parameters: parameters(),
                    witnesses: witnesses.clone(),
                    tail: *tail,
                })
            }
            _ => Err(resource(PredicateError::InvalidBinding)),
        },
        InductiveActionKind::Unfold { carrier, witnesses } => {
            let old = old.ok_or(resource(PredicateError::MissingHolder))?;
            match carrier {
                ActionCarrier::Base if old.branch() == Some(BranchId::Base) => {
                    // Empty unfold restores the stored opening. Do not silently
                    // ignore an explicit argument or use it as a fresh proof.
                    if !witnesses.is_empty() {
                        return Err(InductiveCheckError::Arguments);
                    }
                    empty(EmptyEffect::Unfold {
                        holder,
                        instance: old.id,
                    })
                }
                ActionCarrier::Step { head, tail } => {
                    check_head_binding(old, Some(*head))?;
                    step(StepEffect::Unfold {
                        holder,
                        instance: old.id,
                        parameters: parameters(),
                        witnesses: witnesses.clone(),
                        tail: *tail,
                    })
                }
                _ => Err(resource(PredicateError::InvalidBinding)),
            }
        }
        InductiveActionKind::Finish { head, tail } => {
            let old = old.ok_or(resource(PredicateError::MissingHolder))?;
            check_head_binding(old, *head)?;
            if old.branch() == Some(BranchId::Base) {
                if tail.is_some() {
                    return Err(resource(PredicateError::InvalidBinding));
                }
                empty(EmptyEffect::Finish {
                    holder,
                    instance: old.id,
                })
            } else {
                step(StepEffect::Finish {
                    holder,
                    instance: old.id,
                    opening: input
                        .inductive_opening(holder)
                        .ok_or(resource(PredicateError::OutstandingCleanup))?,
                    tail: tail.map_or(TailDisposition::Finished, |holder| {
                        TailDisposition::Retain { holder }
                    }),
                })
            }
        }
    }?;
    match bound {
        BoundAction::Empty(effect) => empty::transfer_empty_with_budget(
            input, memory, definition, module, &effect, opened, budget,
        ),
        BoundAction::Step(effect) => step::transfer_step_with_budget(
            input, memory, definition, module, &effect, opened, budget,
        ),
    }
}

// Constructed and consumed within one call, against one immutable state.
enum BoundAction {
    Empty(EmptyEffect),
    Step(StepEffect),
}

fn check_head_binding(
    instance: &InductiveInstance,
    supplied: Option<PredicateBinding>,
) -> Result<(), InductiveCheckError> {
    match (instance.construction.carrier(), supplied) {
        (None, None) if instance.branch() == Some(BranchId::Base) => Ok(()),
        (Some(step), Some(head)) if step.storage.is_none() && step.binding == Some(head) => Ok(()),
        _ => Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding,
        )),
    }
}

/// Located requests resolve ghost inputs against the live opening before
/// transition. They never materialize a witness as a runtime SSA value.
pub fn transfer_located_action(
    input: &ResourceState,
    memory: &VirMemorySchema,
    definition: &InductiveResourceDefinition,
    module: u32,
    action_id: u32,
    action: &InductiveAction,
    sources: &[crate::InductiveOpenedInput],
) -> Result<ResourceState, InductiveCheckError> {
    let mut budget = LogicBudget::default();
    let mut resolved = None;
    if !sources.is_empty() {
        let InductiveActionKind::Fold { carrier, witnesses } = &action.kind else {
            return Err(InductiveCheckError::Arguments);
        };
        let branch = match carrier {
            ActionCarrier::Base => BranchId::Base,
            _ => BranchId::Step,
        };
        let body = match branch {
            BranchId::Base => &definition.body.base,
            BranchId::Step => &definition.body.step,
        };
        if sources.len() > crate::predicate_logic::MAX_EXISTENTIALS
            || witnesses.len() > crate::predicate_logic::MAX_EXISTENTIALS
            || witnesses.len() != body.witnesses.len()
        {
            return Err(InductiveCheckError::Arguments);
        }
        let parent = input
            .inductive_predicate_instance(action.holder)
            .ok_or(InductiveCheckError::Resource(PredicateError::MissingHolder))?;
        let opening = parent
            .opening
            .as_ref()
            .ok_or(InductiveCheckError::Resource(
                PredicateError::InvalidBinding,
            ))?;
        let mut values = vec![None; witnesses.len()];
        for source in sources {
            let index = source.binder as usize;
            if source.holder != action.holder.0
                || source.branch != branch
                || source.action >= action_id
                || opening.source_action != Some(source.action)
                || index >= values.len()
                || witnesses[index].is_some()
                || values[index].is_some()
            {
                return Err(InductiveCheckError::Resource(
                    PredicateError::InvalidBinding,
                ));
            }
            let reference = InductiveWitnessReference {
                holder: action.holder,
                instance: parent.id(),
                opening: opening.id,
                branch,
                binder: source.binder,
                ty: body.witnesses[index].binder.ty,
            };
            let value = input.opened_inductive_witness(
                memory,
                definition,
                module,
                reference,
                &mut budget,
            )?;
            values[index] = Some(instance::snapshot_value(value, &mut budget)?);
        }
        resolved = Some(values);
    }
    let mut output = transfer_action_inputs(
        input,
        memory,
        definition,
        module,
        action,
        resolved.as_deref(),
        &mut budget,
    )?;
    if matches!(action.kind, InductiveActionKind::Unfold { .. }) {
        output
            .predicates
            .inductive
            .get_mut(&action.holder)
            .unwrap()
            .opening
            .as_mut()
            .unwrap()
            .source_action = Some(action_id);
    }
    Ok(output)
}

#[cfg(test)]
mod tests;
