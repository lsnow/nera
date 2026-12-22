//! A destructive leaf receives the ABI head, never a permission for the tail.
//! The checked opening and anchored child remain outstanding until exit replay.
use super::*;

impl ResourceState {
    pub(in crate::verifier) fn release_open_head(
        &mut self,
        holder: PredicateHolder,
    ) -> Result<(), PredicateError> {
        let invalid = PredicateError::InvalidBinding;
        let parent = self.inductive_predicate_instance(holder).ok_or(invalid)?;
        let Construction::OpaqueOpen(view) = &parent.construction else {
            return Err(invalid);
        };
        let head = &view.carrier;
        let binding = head.binding.ok_or(invalid)?;
        let profile =
            crate::predicate_logic::auxiliary::induction::segment_shape(&parent.definition.body)
                .ok_or(invalid)?;
        if check_node_owner(
            self,
            &parent.memory,
            profile.ty,
            head.pointer,
            head.permission,
            PermissionAvailability::Available,
        )? != head.allocation
            || self.value(binding.pointer) != Some(&AbstractValue::Pointer(head.pointer))
            || head.storage.is_some()
            || head.borrowing.is_some()
            || self.value(binding.permission) != Some(&AbstractValue::Permission(view.permission()))
        {
            return Err(invalid);
        }
        // Base has no predicate authority. Only the independently moved ABI
        // owner covers its endpoint. Step must also pin its original tail.
        match (view.branch, &view.tail) {
            (BranchId::Base, None) => {}
            (BranchId::Step, Some(child)) => {
                tail::restore(self, parent, child, &mut LogicBudget::default())
                    .map_err(PredicateError::from)?
            }
            _ => return Err(invalid),
        }
        let permission = head.permission;
        *self.value_mut(binding.permission).ok_or(invalid)? = AbstractValue::Permission(permission);
        Ok(())
    }

    /// The result of a consuming pointer leaf is the root of its exact
    /// suspended child (or the original endpoint on Base). Compare frozen
    /// identities: neither a guard equality nor a post-free heap read suffices.
    pub(in crate::verifier) fn check_consumed_successor(
        &self,
        holder: PredicateHolder,
        result: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<(), PredicateError> {
        let invalid = PredicateError::InvalidBinding;
        let parent = self.inductive_predicate_instance(holder).ok_or(invalid)?;
        let Construction::OpaqueOpen(view) = &parent.construction else {
            return Err(invalid);
        };
        let Some(AbstractValue::Pointer(pointer)) = self.value(result) else {
            return Err(invalid);
        };
        let body = &parent.definition.body;
        let segment =
            crate::predicate_logic::auxiliary::induction::segment_shape(body).ok_or(invalid)?;
        let returned = instance::snapshot_value(
            BranchValue::Address {
                pointee: segment.ty,
                value: *pointer,
            },
            budget,
        )
        .map_err(PredicateError::from)?;
        if parent.arguments.len() != body.parameters.len() {
            return Err(invalid);
        }
        match (&view.tail, view.branch) {
            (None, BranchId::Base) if returned == parent.arguments[segment.end] => Ok(()),
            (Some(child), BranchId::Step) => {
                let shape = body
                    .validate(
                        &crate::vir::inductive_schema::Schema(&parent.memory),
                        budget,
                    )
                    .map_err(PredicateError::InductiveDefinition)?;
                let (_, bytes, access) = Observations {
                    state: self,
                    memory: &parent.memory,
                    shape: &shape,
                    head: None,
                    retired_back_link: None,
                }
                .address_cell(segment.field)
                .map_err(|_| invalid)?;
                let origin = AddressOrigin::Snapshot {
                    epoch: parent.opening.as_ref().ok_or(invalid)?.id.0,
                    allocation: view.carrier.allocation,
                    bytes,
                    access,
                };
                if pointer.address_origin != Some(origin)
                    || view.exposed.address_content(bytes, access).as_ref() != Some(pointer)
                {
                    return Err(invalid);
                }
                // Reconstruct the next input tuple, not just its root. The
                // end and last coordinates stay fixed, and the retired head
                // becomes the historical predecessor of the shorter segment.
                let mut remaining = parent.arguments.clone();
                remaining[segment.root] = returned;
                if let Some((before, _)) = segment.predecessor {
                    remaining[before] = parent.arguments[segment.root].clone();
                }
                if remaining != child.arguments {
                    return Err(invalid);
                }
                Ok(())
            }
            _ => Err(invalid),
        }
    }

    pub(in crate::verifier) fn export_consumed_head(
        &self,
        entry: &Self,
        holder: PredicateHolder,
    ) -> Result<Self, PredicateError> {
        let invalid = PredicateError::InvalidBinding;
        let original = entry.inductive_predicate_instance(holder).ok_or(invalid)?;
        let parent = self.inductive_predicate_instance(holder).ok_or(invalid)?;
        let (Construction::Opaque(before), Construction::OpaqueOpen(view)) =
            (&original.construction, &parent.construction)
        else {
            return Err(invalid);
        };
        let head = &view.carrier;
        let opening = parent.opening.as_ref().ok_or(invalid)?;
        if parent.id != original.id
            || parent.opaque_origin != original.opaque_origin
            || parent.definition != original.definition
            || parent.memory != original.memory
            || parent.arguments != original.arguments
            || parent.stale
            || parent.folded
            || opening.tail != cleanup::TailReceipt::Pending
            || head.allocation != before.allocation
            || head.pointer != before.pointer
            || head.permission != before.permission
            || head.borrowing.is_some()
            || head.storage.is_some()
            || !self.predicates.sealed_inductive.is_empty()
        {
            return Err(invalid);
        }
        cleanup::check_retired(self, head)?;
        let mut output = self.clone();
        match (view.branch, &view.tail) {
            (BranchId::Base, None) => {}
            (BranchId::Step, Some(snapshot)) => {
                let child = output
                    .predicates
                    .inductive
                    .remove(&snapshot.holder)
                    .ok_or(invalid)?;
                if view.tail_holder != Some(snapshot.holder)
                    || child.id != snapshot.id
                    || child.id == parent.id
                    || child.opaque_origin.is_some()
                    || !child.witnesses.is_empty()
                    || child.arguments != snapshot.arguments
                    || child.definition != parent.definition
                    || child.memory != parent.memory
                    || child.stale
                    || !child.folded
                    || child.opening.is_some()
                    || child.construction
                        != (Construction::AnchoredTail {
                            parent: parent.id,
                            opening: opening.id,
                        })
                {
                    return Err(invalid);
                }
            }
            _ => return Err(invalid),
        }
        output.predicates.inductive.remove(&holder);
        if output.predicate_instance_count() != 0 {
            return Err(invalid);
        }
        Ok(output)
    }
}
