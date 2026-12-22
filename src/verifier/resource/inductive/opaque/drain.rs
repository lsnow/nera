//! Structural induction over an owned segment, with the function entry as
//! the cut. The premise includes the attachment of every nonempty direct
//! child. A raw link supplies a coordinate, never this premise.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Progress {
    Open,
    /// The only legal use of this sealed SSA result is the tail jump in the
    /// very same block. No materialized abstract allocation for the child.
    Detached {
        binding: PredicateBinding,
        child: InductiveInstanceId,
        opening: InductiveOpeningId,
    },
}

fn sealed_token() -> AbstractValue {
    AbstractValue::Permission(
        AbstractPermission::new(
            AbstractProvenance::Unknown,
            AbstractByteRange::Unknown,
            AccessPermission::Read,
            FreeCapability::No,
        )
        .with_authority(PermissionAuthority::Unknown)
        .with_availability(PermissionAvailability::Consumed),
    )
}

fn child_branch(
    state: &ResourceState,
    parent: &InductiveInstance,
    child: &tail::Snapshot,
    budget: &mut LogicBudget,
) -> Result<BranchId, PredicateError> {
    let body = &parent.definition.body;
    let schema = crate::vir::inductive_schema::Schema(&parent.memory);
    let shape = body
        .validate(&schema, budget)
        .map_err(PredicateError::InductiveDefinition)?;
    let values = child
        .arguments
        .iter()
        .map(|v| witness::value(v, budget))
        .collect::<Result<Vec<_>, _>>()
        .map_err(PredicateError::from)?;
    body.select_branch(
        &schema,
        &values,
        &Observations {
            state,
            memory: &parent.memory,
            shape: &shape,
            head: None,
            retired_back_link: None,
        },
        budget,
    )
    .map_err(PredicateError::InductiveBranch)
}

impl ResourceState {
    pub(in crate::verifier) fn drain_exit_is_step(&self, holder: PredicateHolder) -> Option<bool> {
        let Construction::OpaqueOpen(view) =
            &self.inductive_predicate_instance(holder)?.construction
        else {
            return None;
        };
        (view.drain == Some(Progress::Open)).then_some(view.branch == BranchId::Step)
    }

    /// Coverage across the forward guard, not a join of open resources.
    /// Require identical full states and replay the live parent/child anchor.
    pub(in crate::verifier) fn covers_drain_guard(&self, incoming: &Self) -> bool {
        let Some(holder) = self.draining_holder() else {
            return false;
        };
        if self != incoming
            || self.predicate_instance_count() != 2
            || !self.predicates.sealed_inductive.is_empty()
        {
            return false;
        }
        let parent = &self.predicates.inductive[&holder];
        let Construction::OpaqueOpen(view) = &parent.construction else {
            return false;
        };
        let Some(child) = view.tail.as_ref() else {
            return false;
        };
        let mut budget = LogicBudget::default();
        parent.valid_opaque_origin(self.next_predicate_scope)
            && view.drain == Some(Progress::Open)
            && view.tail_holder == Some(child.holder)
            && self
                .allocation(view.carrier.allocation)
                .is_some_and(|a| view.restored(a))
            && tail::restore(self, parent, child, &mut budget).is_ok()
            && child_branch(self, parent, child, &mut budget).is_ok()
    }

    pub(in crate::verifier) fn begin_segment_drain(
        &mut self,
        holder: PredicateHolder,
    ) -> Result<(), PredicateError> {
        let parent = self
            .predicates
            .inductive
            .get_mut(&holder)
            .ok_or(PredicateError::MissingHolder)?;
        let Construction::OpaqueOpen(view) = &mut parent.construction else {
            return Err(PredicateError::InvalidBinding);
        };
        if view.drain.is_some() {
            return Err(PredicateError::InvalidBinding);
        }
        view.drain = Some(Progress::Open);
        Ok(())
    }

    pub(in crate::verifier::resource::inductive) fn draining_holder(
        &self,
    ) -> Option<PredicateHolder> {
        self.predicates.inductive.iter().find_map(|(&h, p)| {
            matches!(&p.construction,Construction::OpaqueOpen(v) if v.drain.is_some()).then_some(h)
        })
    }

    pub(in crate::verifier::resource::inductive) fn detach_opaque_child(
        &self,
        holder: PredicateHolder,
        parent_permission: VirValueId,
        pointer: VirValueId,
        result: VirValue,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        let invalid = PredicateError::InvalidBinding;
        let parent = self.inductive_predicate_instance(holder).ok_or(invalid)?;
        let Construction::OpaqueOpen(view) = &parent.construction else {
            return Err(invalid);
        };
        let child = view.tail.as_ref().ok_or(invalid)?;
        let head = &view.carrier;
        if !self.path_condition().is_reachable()
            || view.drain != Some(Progress::Open)
            || view.tail_holder != Some(child.holder)
            || head
                .binding
                .is_none_or(|b| b.permission != parent_permission)
            || result.ty != VirType::Permission
            || self.predicate_instance_count() != 2
            || !self.predicates.sealed_inductive.is_empty()
            || !self
                .allocation(head.allocation)
                .is_some_and(|a| view.restored(a))
        {
            return Err(invalid);
        }
        tail::restore(self, parent, child, budget).map_err(PredicateError::from)?;
        self.check_consumed_successor(holder, pointer, budget)?;
        if child_branch(self, parent, child, budget)? != BranchId::Step {
            return Err(invalid);
        }
        let mut next = self.clone();
        next.define_value(result.id, sealed_token())
            .map_err(|_| invalid)?;
        let Construction::OpaqueOpen(open) = &mut next
            .predicates
            .inductive
            .get_mut(&holder)
            .ok_or(invalid)?
            .construction
        else {
            return Err(invalid);
        };
        open.drain = Some(Progress::Detached {
            binding: PredicateBinding {
                pointer,
                permission: result.id,
            },
            child: child.id,
            opening: parent.opening.as_ref().ok_or(invalid)?.id,
        });
        Ok(next)
    }

    /// At a normal exit only Base or Step followed by Base may disappear.
    /// On a backedge prove the exact recursive tuple and the actual permission
    /// move before discharging the old head. The child is passed to the IH,
    /// not deleted and not authorized by the retired parent's pointer.
    pub(in crate::verifier) fn finish_segment_iteration(
        &self,
        entry: &Self,
        holder: PredicateHolder,
        back: Option<(PredicateBinding, &[VirValue])>,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        let invalid = PredicateError::InvalidBinding;
        let parent = self.inductive_predicate_instance(holder).ok_or(invalid)?;
        let Construction::OpaqueOpen(view) = &parent.construction else {
            return Err(invalid);
        };
        match (view.branch, view.drain, view.tail.as_ref(), back) {
            (BranchId::Base, Some(Progress::Open), None, None) => {}
            (BranchId::Step, Some(Progress::Open), Some(tail), None)
                if child_branch(self, parent, tail, budget)? == BranchId::Base => {}
            (
                BranchId::Step,
                Some(Progress::Detached {
                    binding,
                    child,
                    opening,
                }),
                Some(tail),
                Some((next, parameters)),
            ) => {
                if binding != next
                    || child != tail.id
                    || parent.opening.as_ref().is_none_or(|o| o.id != opening)
                    || self.value(next.permission) != Some(&sealed_token())
                    || parameters.len() != tail.arguments.len()
                    || instance::snapshot(self, &parent.definition, parameters, budget)
                        .map_err(PredicateError::from)?
                        != tail.arguments
                    || child_branch(self, parent, tail, budget)? != BranchId::Step
                {
                    return Err(invalid);
                }
                self.check_consumed_successor(holder, next.pointer, budget)?;
            }
            _ => return Err(PredicateError::OutstandingCleanup),
        }
        self.export_consumed_head(entry, holder)
    }
}
