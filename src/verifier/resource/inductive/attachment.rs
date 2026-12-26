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

struct Edge<'a> {
    holder: PredicateHolder,
    parent: &'a InductiveInstance,
    child: &'a InductiveInstance,
    next: &'a step::HeadTail,
    detached: Option<PredicateHolder>,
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

    // Select by the actual permission binding. Even an exact raw address
    // cannot select an edge. The root audit includes every hidden owner.
    fn transport_edge(
        &self,
        parent: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<Edge<'_>, PredicateError> {
        if !self.path_condition().is_reachable() || self.inductive_carrier_claims(parent) != 1 {
            return Err(PredicateError::MissingAuthority);
        }
        // A removed head owes cleanup but its former child edge is retired.
        // Audit the receipt regardless of holder order, never descend through
        // it or use it as the transport slot. Recheck after rebinding too.
        let mut detached = None;
        for &holder in self.predicates.inductive.keys() {
            if self.has_detached_head(holder) {
                if detached.replace(holder).is_some() {
                    return Err(PredicateError::OpenBoundary);
                }
                relink::check_detached_frame(self, holder, budget)?;
            }
        }
        for (&holder, root) in &self.predicates.inductive {
            if Some(holder) == detached {
                continue;
            }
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
                    return Ok(Edge {
                        holder,
                        parent: current,
                        child,
                        next,
                        detached,
                    });
                }
                current = child;
            }
        }
        Err(PredicateError::MissingAuthority)
    }

    // Identity witness for optional step replay. The ordinary transfer still
    // checks the binding/slot and the resulting closed construction itself.
    pub(in crate::verifier) fn transport_instances(
        &self,
        parent: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<[InductiveInstanceId; 2], PredicateError> {
        let edge = self.transport_edge(parent, budget)?;
        Ok([edge.parent.id, edge.child.id])
    }

    // Read-only projection for one typed Load. The permission is borrowed
    // from the parent reservation for the access check only. Never put it
    // back in SSA, and never supply a value in lieu of a real field load.
    pub(in crate::verifier) fn attached_link_read(
        &self,
        memory: &VirMemorySchema,
        module: u32,
        parent: VirValueId,
        pointer: AbstractPointer,
        access: VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Option<AbstractPermission> {
        if !self.predicates.compositions.is_empty() {
            return self.position_link_read(memory, module, parent, pointer, access, budget);
        }
        let edge = self.transport_edge(parent, budget).ok()?;
        let head = edge.parent.construction.step()?;
        if edge.next.attached_to != Some(edge.parent.id)
            || edge.next.binding.is_some()
            || memory != &edge.parent.memory
            || pointer.provenance() != head.pointer.provenance()
        {
            return None;
        }
        let definition = &edge.parent.definition.body;
        let profile = crate::predicate_logic::auxiliary::induction::segment_shape(definition)?;
        let shape = definition
            .validate(&crate::vir::inductive_schema::Schema(memory), budget)
            .ok()?;
        let obs = Observations {
            retired_back_link: None,
            state: self,
            memory,
            shape: &shape,
            head: Some(head.allocation),
        };
        let (ty, range, cell) = obs.address_cell(profile.field).ok()?;
        if ty != profile.ty
            || cell != access
            || pointer.offset_bytes() != U64Interval::exact(range.start())
            || pointer.memory_access() != Some(access)
            || self
                .allocation(head.allocation)?
                .address_content(range, cell)
                != Some(edge.next.pointer)
        {
            return None;
        }
        // Authenticate the path independently of the transport slot: replay
        // the constructors, frozen arguments and witnesses up to this cut.
        let root = self.inductive_predicate_instance(edge.holder)?;
        let cut = decomposition::check_decomposition(
            self,
            decomposition::DecompositionRequest {
                holder: edge.holder,
                instance: root.id,
                cut: edge.child.id,
                module,
            },
            budget,
        )
        .ok()?;
        (cut.prefix.last()?.id == edge.parent.id).then_some(head.permission)
    }

    fn transport_child(
        &self,
        parent: VirValueId,
        transfer: Transfer,
        budget: &mut LogicBudget,
    ) -> Result<Self, PredicateError> {
        let edge = self.transport_edge(parent, budget)?;
        let next = edge.next;
        let mut candidate = self.clone();
        let (binding, attachment) = match transfer {
            Transfer::Attach(source) => {
                if next.binding.is_none_or(|b| b.permission != source) || next.attached_to.is_some()
                {
                    return Err(PredicateError::MissingAuthority);
                }
                (None, Some(edge.parent.id))
            }
            Transfer::Detach { pointer, result } => {
                if next.binding.is_some()
                    || next.attached_to != Some(edge.parent.id)
                    || result.ty != VirType::Permission
                    || self.value(pointer) != Some(&AbstractValue::Pointer(next.pointer))
                {
                    return Err(PredicateError::InvalidBinding);
                }
                // The new SSA slot remains sealed; only a later checked
                // opening makes this owner usable alone.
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
            .get_mut(&edge.child.id)
            .and_then(|i| i.construction.step_mut())
            .ok_or(PredicateError::MissingHolder)?;
        slot.binding = binding;
        slot.attached_to = attachment;
        closed::check_transport(
            &candidate,
            &candidate.predicates.inductive[&edge.holder],
            budget,
        )?;
        if let Some(frame) = edge.detached {
            relink::check_detached_frame(&candidate, frame, budget)?;
        }
        Ok(candidate)
    }
}
