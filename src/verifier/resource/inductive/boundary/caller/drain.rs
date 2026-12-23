//! Instantiate a verified recursive disposition on the caller's actual
//! construction, not on the root-only ABI view or a chain of raw addresses.
use super::*;

fn invalid() -> InductiveCheckError {
    InductiveCheckError::Resource(PredicateError::InvalidBinding)
}

impl PreparedCall {
    /// Read-only call evidence after checking the attached input. Never used
    /// to discover owners or decide which allocations can be retired.
    pub(in crate::verifier) fn attached_descendants(&self) -> Vec<AbstractAllocationId> {
        self.hidden
            .iter()
            .filter_map(|id| {
                self.caller
                    .predicates
                    .sealed_inductive
                    .get(id)?
                    .construction
                    .step()
                    .map(|s| s.allocation)
            })
            .collect()
    }
    pub(in crate::verifier) fn check_attached_segment(
        &self,
        budget: &mut LogicBudget,
    ) -> Result<(), InductiveCheckError> {
        if self.borrowed.is_some()
            || self.detached.is_some()
            || self.resume.is_some()
            || !matches!(
                self.head.allocation,
                AbstractAllocationId::VirAllocationSite(_)
            )
        {
            return Err(invalid());
        }
        let state = &self.caller;
        let mut current = state
            .inductive_predicate_instance(self.holder)
            .ok_or_else(invalid)?;
        closed::check(state, current, budget)?;
        let body = &current.definition.body;
        let segment = crate::predicate_logic::auxiliary::induction::segment_shape(body)
            .ok_or_else(invalid)?;
        let schema = crate::vir::inductive_schema::Schema(&current.memory);
        let shape = body
            .validate(&schema, budget)
            .map_err(InductiveCheckError::Definition)?;
        let mut parent = None;
        let mut hidden = self.hidden.iter();
        loop {
            let parameters = current
                .arguments
                .iter()
                .map(|a| witness::value(a, budget))
                .collect::<Result<Vec<_>, _>>()?;
            let head = current.construction.step();
            let branch = match &current.construction {
                Construction::Step(s) => {
                    if s.attached_to != parent
                        || !matches!(s.allocation, AbstractAllocationId::VirAllocationSite(_))
                        || (parent.is_none() && s.carrier != self.head)
                        || current.arguments.get(segment.root)
                            != Some(&instance::snapshot_value(
                                BranchValue::Address {
                                    pointee: segment.ty,
                                    value: s.pointer,
                                },
                                budget,
                            )?)
                    {
                        return Err(invalid());
                    }
                    BranchId::Step
                }
                Construction::Base => BranchId::Base,
                _ => return Err(invalid()),
            };
            let observations = Observations {
                state,
                memory: &current.memory,
                shape: &shape,
                head: head.map(|s| s.allocation),
                retired_back_link: head
                    .and_then(|s| s.retired_predecessor)
                    .zip(segment.back_field)
                    .map(|(a, f)| (f, a)),
            };
            let checked = body
                .evaluate_branch(
                    &schema,
                    branch,
                    &parameters,
                    &vec![None; current.witnesses.len()],
                    &observations,
                    budget,
                )
                .map_err(InductiveCheckError::Branch)?;
            if witness::freeze(checked.witnesses, budget)? != current.witnesses {
                return Err(invalid());
            }
            let Some(head) = head else {
                if checked.child_arguments.is_some() || hidden.next().is_some() {
                    return Err(invalid());
                }
                return Ok(());
            };
            if hidden.next() != Some(&head.tail) {
                return Err(invalid());
            }
            let child = state
                .predicates
                .sealed_inductive
                .get(&head.tail)
                .ok_or_else(invalid)?;
            let actual = checked
                .child_arguments
                .ok_or_else(invalid)?
                .into_iter()
                .map(|a| instance::snapshot_value(a, budget))
                .collect::<Result<Vec<_>, _>>()?;
            if child.arguments != actual {
                return Err(invalid());
            }
            parent = Some(current.id);
            current = child;
        }
    }

    /// Commit on a private candidate. Each nonempty record contributes one
    /// distinct whole owner to the induction; Base contributes none. Direct
    /// empty input has an independently supplied owner, just as for pop.
    pub(in crate::verifier) fn consume_segment(
        self,
        budget: &mut LogicBudget,
    ) -> Result<ResourceState, InductiveCheckError> {
        self.check_attached_segment(budget)?;
        if self.hidden.is_empty() {
            let mut state = finish_base(&self.caller, self.holder, budget)?;
            retire_argument(&mut state, &self.head)?;
            cleanup::check_retired(&state, &self.head).map_err(InductiveCheckError::Resource)?;
            return Ok(state);
        }
        let mut state = self.caller;
        let mut parent = state
            .predicates
            .inductive
            .remove(&self.holder)
            .ok_or_else(invalid)?;
        // The removed root was sealed: closed::check validated its exact
        // consumed SSA reservation. Release that reservation once, as for
        // ordinary opening, before applying the verified death transition.
        let slot = self.head.binding.ok_or_else(invalid)?.permission;
        *state.value_mut(slot).ok_or_else(invalid)? =
            AbstractValue::Permission(self.head.permission);
        retire_argument(&mut state, &self.head)?;
        cleanup::check_retired(&state, &self.head).map_err(InductiveCheckError::Resource)?;
        for id in self.hidden {
            budget
                .charge(1)
                .map_err(|_| InductiveCheckError::Resource(PredicateError::Budget))?;
            let child = state
                .predicates
                .sealed_inductive
                .remove(&id)
                .ok_or_else(invalid)?;
            if let Some(head) = child.construction.step() {
                if head.attached_to != Some(parent.id)
                    || head.binding.is_some()
                    || head.storage.is_some()
                {
                    return Err(invalid());
                }
                state
                    .allocation_mut(head.allocation)
                    .ok_or_else(invalid)?
                    .mark_dead();
                cleanup::check_dead_exclusive(&state, head)
                    .map_err(InductiveCheckError::Resource)?;
            }
            parent = child;
        }
        if !matches!(parent.construction, Construction::Base) {
            return Err(invalid());
        }
        Ok(state)
    }
}
