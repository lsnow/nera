//! Whole-owner transport. The only admitted slot is an existing direct
//! sealed responsibility. No search by address or construction from raw bits.
use super::*;

enum Transfer {
    Attach(VirValueId),
    Detach {
        pointer: VirValueId,
        result: VirValue,
    },
}

impl ResourceState {
    pub(in crate::verifier) fn attach_permission(
        &self,
        parent: VirValueId,
        child: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        self.transport_child(parent, Transfer::Attach(child), budget)
    }

    pub(in crate::verifier) fn detach_permission(
        &self,
        parent: VirValueId,
        pointer: VirValueId,
        result: VirValue,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        if let Some(holder) = self.draining_holder() {
            return self.detach_opaque_child(holder, parent, pointer, result, budget);
        }
        self.transport_child(parent, Transfer::Detach { pointer, result }, budget)
    }

    fn transport_child(
        &self,
        parent: VirValueId,
        transfer: Transfer,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        if !self.path_condition().is_reachable() || self.inductive_carrier_claims(parent) != 1 {
            return Err(PredicateError::MissingAuthority);
        }
        // Follow actual edges from a visible root. This also permits bottom-up
        // attachment in an already sealed chain. Detached/unreachable records
        // and opaque obligations are not slots.
        for (&holder, root) in &self.predicates.inductive {
            let mut current = root;
            while let Some(head) = current.construction.step() {
                budget.charge(1).map_err(|_| PredicateError::Budget)?;
                let child = self
                    .predicates
                    .sealed_inductive
                    .get(&head.tail)
                    .ok_or(PredicateError::MissingHolder)?;
                if head.binding.is_some_and(|b| b.permission == parent) {
                    closed::check_transport(self, root, budget)?;
                    let next = child
                        .construction
                        .step()
                        .ok_or(PredicateError::MissingAuthority)?;
                    if ![head.allocation, next.allocation].iter().all(|id| {
                        matches!(id, AbstractAllocationId::VirAllocationSite(_))
                            && self.allocation(*id).is_some_and(|a| a.size_bytes() != 0)
                    }) || next.storage.is_some()
                        || next.returned_root.is_some()
                    {
                        return Err(PredicateError::InvalidBinding);
                    }
                    let mut candidate = self.clone();
                    let (binding, attachment) = match transfer {
                        Transfer::Attach(source) => {
                            if next.binding.is_none_or(|b| b.permission != source)
                                || next.attached_to.is_some()
                            {
                                return Err(PredicateError::MissingAuthority);
                            }
                            (None, Some(current.id))
                        }
                        Transfer::Detach { pointer, result } => {
                            if next.binding.is_some()
                                || next.attached_to != Some(current.id)
                                || result.ty != VirType::Permission
                                || self.value(pointer)
                                    != Some(&AbstractValue::Pointer(next.pointer))
                            {
                                return Err(PredicateError::InvalidBinding);
                            }
                            // The new SSA slot remains sealed; only a later
                            // checked opening makes this owner usable alone.
                            candidate
                                .define_value(
                                    result.id,
                                    AbstractValue::Permission(
                                        next.permission
                                            .with_availability(PermissionAvailability::Consumed),
                                    ),
                                )
                                .map_err(|_| PredicateError::InvalidBinding)?;
                            (
                                Some(PredicateBinding {
                                    pointer,
                                    permission: result.id,
                                }),
                                None,
                            )
                        }
                    };
                    let slot = candidate
                        .predicates
                        .sealed_inductive
                        .get_mut(&head.tail)
                        .and_then(|i| i.construction.step_mut())
                        .ok_or(PredicateError::MissingHolder)?;
                    slot.binding = binding;
                    slot.attached_to = attachment;
                    closed::check_transport(
                        &candidate,
                        &candidate.predicates.inductive[&holder],
                        budget,
                    )?;
                    return Ok(candidate);
                }
                current = child;
            }
        }
        Err(PredicateError::MissingAuthority)
    }
}
