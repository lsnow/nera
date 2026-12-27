//! Concrete local constructors with independent child positions. The ledger
//! is flat: edges carry generations, not recursively cloned packages. Folding
//! reserves a real owner but never changes the runtime attachment graph.
use super::*;
use crate::{VirInstruction as I, VirPredicateActionKind as Action};
use PredicateError as E;
pub(super) mod base;
mod descent;
pub(in crate::verifier) mod drain;
pub(in crate::verifier) mod factory;
mod footprint;
pub(in crate::verifier) mod graft;
pub(super) mod reader;
pub mod replacement;
mod storage;
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Edge {
    field: u32,
    // None is a proved Base at this position, not an unfilled obligation.
    target: Option<(PredicateHolder, InductiveInstanceId)>,
    // Separate from the structural edge: the original whole permission,
    // tied to the precise generation and consumed source at this position.
    slot: Option<Attachment>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Attachment {
    parent: InductiveInstanceId,
    field: u32,
    child: InductiveInstanceId,
    source: Option<VirValueId>,
    permission: AbstractPermission,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource) struct Node {
    pub(super) id: InductiveInstanceId,
    pub(super) allocation: AbstractAllocationId,
    declaration: std::sync::Arc<InductiveResourceDefinition>,
    memory: std::sync::Arc<VirMemorySchema>,
    arguments: Vec<VirValueId>,
    // Imported arguments have no callee SSA in this function. Only the
    // result root and actually recovered children have a local binding.
    frozen: Option<Vec<AbstractPointer>>,
    binding: Option<PredicateBinding>,
    pub(super) storage: Option<(AbstractAllocationId, ResourcePayloadKey)>,
    pointer: AbstractPointer,
    permission: AbstractPermission,
    parent: Option<(InductiveInstanceId, u32)>,
    // While attached the SSA binding is only a consumed historical record.
    attached: bool,
    children: Vec<Edge>,
    descent: descent::Reads,
}

const BAD: E = E::InvalidBinding;
fn branch_error(error: BranchError) -> E {
    InductiveCheckError::Branch(error).into()
}

impl Node {
    fn attachment(&self, parent: InductiveInstanceId, field: u32) -> Attachment {
        Attachment {
            parent,
            field,
            child: self.id,
            source: self.binding.map(|b| b.permission),
            permission: self.permission,
        }
    }

    fn matches_actuals(
        &self,
        state: &ResourceState,
        args: &[ActualBranchValue],
    ) -> Result<bool, E> {
        let actuals = self.parameters(state)?;
        Ok(args.len() == actuals.len()
            && args.iter().zip(actuals).all(|(a, b)| {
                let (
                    BranchValue::Address {
                        pointee: x,
                        value: p,
                    },
                    BranchValue::Address {
                        pointee: y,
                        value: q,
                    },
                ) = (a, b)
                else {
                    return false;
                };
                *x == y && current_address_equality(state, *p, q) == Some(true)
            }))
    }

    fn parameters(&self, state: &ResourceState) -> Result<Vec<ActualBranchValue>, E> {
        let params = &self.declaration.body.parameters;
        if let Some(values) = &self.frozen {
            if !self.arguments.is_empty() || values.len() != params.len() {
                return Err(BAD);
            }
            return values
                .iter()
                .zip(params)
                .map(|(&value, p)| {
                    let LogicType::Address(pointee) = p.ty else {
                        return Err(BAD);
                    };
                    Ok(BranchValue::Address { pointee, value })
                })
                .collect();
        }
        if self.arguments.len() != params.len() {
            return Err(BAD);
        }
        self.arguments
            .iter()
            .zip(params)
            .map(|(&id, p)| {
                let LogicType::Address(access) = p.ty else {
                    return Err(BAD);
                };
                actual(
                    state,
                    VirValue {
                        id,
                        ty: VirType::Pointer { access },
                    },
                    p.ty,
                )
                .map_err(E::from)
            })
            .collect()
    }

    fn replay(&self, state: &ResourceState, budget: &mut LogicBudget) -> Result<(), E> {
        let body = &self.declaration.body;
        let schema = crate::vir::inductive_schema::Schema(&self.memory);
        let positions = body
            .validate_positions(&schema, budget, false)
            .map_err(|e| E::from(InductiveCheckError::Definition(e)))?;
        let shape = &positions[0];
        let consumed = self
            .permission
            .with_availability(PermissionAvailability::Consumed);
        let root = shape.root as usize;
        match (&self.frozen, self.allocation) {
            (Some(args), id)
                if args.get(root) == Some(&self.pointer)
                    && (matches!(id, AbstractAllocationId::SummaryInstance { .. })
                        || self.storage.is_some()
                            && matches!(id, AbstractAllocationId::VirAllocationSite(_))) => {}
            (
                None,
                AbstractAllocationId::VirAllocationSite(_)
                | AbstractAllocationId::SummaryInstance { .. },
            ) if self.arguments.get(root) == Some(&self.binding.ok_or(BAD)?.pointer) => {}
            _ => return Err(BAD),
        }
        if let Some((storage, key)) = self.storage {
            self.check_storage(state, storage, key)?;
        } else if let Some(b) = self.binding {
            if state.value(b.pointer) != Some(&AbstractValue::Pointer(self.pointer))
                || state.value(b.permission) != Some(&AbstractValue::Permission(consumed))
            {
                return Err(E::MissingAuthority);
            }
        } else if !self.attached || self.frozen.is_none() {
            return Err(E::MissingAuthority);
        }
        if self.children.len() != positions.len()
            || self.permission.availability() != PermissionAvailability::Available
            || self.pointer.domain() != crate::VirPointerDomain::Allocation
            || self.pointer.memory_access() != Some(shape.pointee)
            || check_node_owner(
                state,
                &self.memory,
                shape.pointee,
                self.pointer,
                consumed,
                PermissionAvailability::Consumed,
            )? != self.allocation
        {
            return Err(E::MissingAuthority);
        }
        check_node_initialized(state, self.allocation)?;
        check_exclusive_except_storage(
            state,
            self.allocation,
            self.binding,
            self.pointer,
            self.storage,
        )?;
        let observations = Observations {
            state,
            memory: &self.memory,
            shape,
            head: Some(self.allocation),
            retired_back_link: None,
        };
        let step = body
            .evaluate_positions(
                &schema,
                BranchId::Step,
                &self.parameters(state)?,
                &observations,
                budget,
            )
            .map_err(branch_error)?;
        for ((edge, position), args) in self
            .children
            .iter()
            .zip(positions.iter())
            .zip(step.children)
        {
            if position.child_field != edge.field {
                return Err(BAD);
            }
            if let Some((holder, id)) = edge.target {
                let child = state
                    .predicates
                    .compositions
                    .get(&holder)
                    .ok_or(E::MissingHolder)?;
                if child.id != id
                    || id >= self.id
                    || child.parent != Some((self.id, edge.field))
                    || edge.slot
                        != child
                            .attached
                            .then(|| child.attachment(self.id, edge.field))
                    || child.declaration != self.declaration
                    || child.memory != self.memory
                    || !child.matches_actuals(state, &args)?
                {
                    return Err(BAD);
                }
            } else {
                if edge.slot.is_some() {
                    return Err(E::MissingAuthority);
                }
                // Recheck guard, witnesses and all pure Base clauses for
                // each position, even when several have the same null tuple.
                body.evaluate_positions(
                    &schema,
                    BranchId::Base,
                    &args,
                    &Observations {
                        head: None,
                        ..observations
                    },
                    budget,
                )
                .map_err(branch_error)?;
            }
        }
        Ok(())
    }
}

pub(super) fn audit(state: &ResourceState, budget: &mut LogicBudget) -> Result<(), E> {
    let ledger = &state.predicates;
    if !state.path_condition().is_reachable()
        || ledger.extraction.is_some()
        || !ledger.finite.is_empty()
        || !ledger.sealed_inductive.is_empty()
    {
        return Err(E::OpenBoundary);
    }
    if ledger.len() > MAX_PREDICATE_INSTANCES {
        return Err(E::Budget);
    }
    // A live view freezes this whole concrete frame. Check the reservation
    // first: the loan authority on an earlier child is not a second owner.
    if ledger
        .compositions
        .values()
        .any(|n| n.descent.active.is_some())
    {
        return Err(E::Borrowed);
    }
    let mut ids = BTreeSet::new();
    for (holder, record) in &ledger.inductive {
        base::replay(state, *holder, record, budget)?;
        if !ids.insert(record.id) || record.id.0 >= state.next_predicate_scope {
            return Err(BAD);
        }
        if let Some(open) = &record.opening
            && (open.id.0 <= record.id.0
                || open.id.0 >= state.next_predicate_scope
                || !ids.insert(InductiveInstanceId(open.id.0)))
        {
            return Err(BAD);
        }
    }
    let mut allocations = BTreeSet::new();
    let mut bindings = BTreeSet::new();
    let mut incoming = BTreeSet::new();
    for node in ledger.compositions.values() {
        budget.charge(1).map_err(|_| E::Budget)?;
        if !ids.insert(node.id)
            || node.id.0 >= state.next_predicate_scope
            || !allocations.insert(node.allocation)
            || node.binding.is_some_and(|b| !bindings.insert(b.permission))
        {
            return Err(E::AliasedAuthority);
        }
        node.replay(state, budget)?;
        for edge in &node.children {
            if let Some((holder, _)) = edge.target {
                if !incoming.insert(holder) {
                    return Err(E::AliasedAuthority);
                }
                // Only complete child packages may be nested. Edges at
                // visible roots may be in transit one at a time.
                if node.parent.is_some() && !ledger.compositions[&holder].attached {
                    return Err(E::MissingAuthority);
                }
            }
        }
    }
    for (holder, node) in &ledger.compositions {
        budget.charge(1).map_err(|_| E::Budget)?;
        if incoming.contains(holder) != node.parent.is_some()
            || node.attached && node.parent.is_none()
        {
            return Err(BAD);
        }
    }
    Ok(())
}

impl ResourceState {
    pub(in crate::verifier) fn compose(
        &self,
        memory: &VirMemorySchema,
        definition: &InductiveResourceDefinition,
        action: &Action,
        budget: &mut LogicBudget,
    ) -> Result<Self, E> {
        let Action::Compose {
            open,
            holder,
            head,
            arguments,
            children,
        } = action
        else {
            return Err(BAD);
        };
        let holder = PredicateHolder(*holder);
        let binding = PredicateBinding {
            pointer: head.pointer,
            permission: head.permission,
        };
        audit(self, budget)?;
        let mut next = self.transition_candidate();
        if *open {
            let node = next
                .predicates
                .compositions
                .remove(&holder)
                .ok_or(E::MissingHolder)?;
            if node.parent.is_some()
                || node.binding != Some(binding)
                || node.declaration.as_ref() != definition
                || node.memory.as_ref() != memory
                || !node.accepts_open(self, arguments)?
                || !node
                    .children
                    .iter()
                    .map(|e| e.target.map(|(h, _)| h.0))
                    .eq(children.iter().copied())
            {
                return Err(BAD);
            }
            for edge in node.children {
                if let Some((child, _)) = edge.target {
                    let n = next.predicates.compositions.get_mut(&child).ok_or(BAD)?;
                    if n.attached {
                        return Err(E::MissingAuthority);
                    }
                    n.parent = None;
                }
            }
            *next.value_mut(binding.permission).ok_or(BAD)? =
                AbstractValue::Permission(node.permission);
        } else {
            if self.predicates.contains(&holder) {
                return Err(E::HolderOccupied);
            }
            let positions = definition
                .body
                .validate_positions(&crate::vir::inductive_schema::Schema(memory), budget, false)
                .map_err(|e| E::from(InductiveCheckError::Definition(e)))?;
            if children.len() != positions.len() {
                return Err(BAD);
            }
            let allocation = check_head(self, memory, positions[0].pointee, binding)?;
            let Some(AbstractValue::Pointer(pointer)) = self.value(binding.pointer).copied() else {
                return Err(BAD);
            };
            let Some(AbstractValue::Permission(permission)) =
                self.value(binding.permission).copied()
            else {
                return Err(BAD);
            };
            let id = next.fresh_inductive_id().map_err(E::from)?;
            let mut edges = Vec::new();
            for (child, shape) in children.iter().zip(positions) {
                let field = shape.child_field;
                let target = if let Some(h) = child {
                    let h = PredicateHolder(*h);
                    let child = next
                        .predicates
                        .compositions
                        .get_mut(&h)
                        .ok_or(E::MissingHolder)?;
                    if child.parent.replace((id, field)).is_some() {
                        return Err(E::AliasedAuthority);
                    }
                    child.descent = Default::default();
                    Some((h, child.id))
                } else {
                    None
                };
                edges.push(Edge {
                    field,
                    target,
                    slot: None,
                });
            }
            let (declaration, memory) = match self.predicates.compositions.values().next() {
                Some(n) if n.declaration.as_ref() == definition && n.memory.as_ref() == memory => {
                    (n.declaration.clone(), n.memory.clone())
                }
                Some(_) => return Err(E::WrongDeclaration),
                None => (definition.clone().into(), memory.clone().into()),
            };
            next.predicates.compositions.insert(
                holder,
                Node {
                    id,
                    allocation,
                    declaration,
                    memory,
                    arguments: arguments.clone(),
                    frozen: None,
                    binding: Some(binding),
                    storage: None,
                    pointer,
                    permission,
                    parent: None,
                    attached: false,
                    children: edges,
                    descent: Default::default(),
                },
            );
            *next.value_mut(binding.permission).ok_or(BAD)? = AbstractValue::Permission(
                permission.with_availability(PermissionAvailability::Consumed),
            );
        }
        audit(&next, budget)?;
        Ok(next)
    }

    pub(in crate::verifier) fn composition_claims(&self, source: VirValueId) -> bool {
        self.predicates
            .compositions
            .values()
            .any(|node| node.binding.is_some_and(|b| b.permission == source))
    }

    // PermissionMove changes only the visible carrier. All nonempty direct
    // positions must already hold their exact, consumed child permissions.
    pub(in crate::verifier) fn move_composition(
        &self,
        source: VirValueId,
        dest: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<Self, E> {
        audit(self, budget)?;
        let mut next = self.transition_candidate();
        let node = next
            .predicates
            .compositions
            .values_mut()
            .find(|n| n.binding.is_some_and(|b| b.permission == source))
            .ok_or(E::MissingAuthority)?;
        if node.parent.is_some()
            || node
                .children
                .iter()
                .any(|e| e.target.is_some() && e.slot.is_none())
            || self.value(dest).is_some()
        {
            return Err(E::MissingAuthority);
        }
        node.descent = Default::default();
        node.binding.as_mut().ok_or(BAD)?.permission = dest;
        next.define_value(dest, *self.value(source).ok_or(BAD)?)
            .map_err(|_| BAD)?;
        audit(&next, budget)?;
        Ok(next)
    }

    // Observe the generation pair selected by the actual binding and field.
    // No authority is exported; transport_position rechecks the entire group.
    pub(in crate::verifier) fn position_instances(
        &self,
        parent: VirValueId,
        field: u32,
    ) -> Option<[InductiveInstanceId; 2]> {
        let mut roots =
            self.predicates.compositions.values().filter(|n| {
                n.parent.is_none() && n.binding.is_some_and(|b| b.permission == parent)
            });
        let root = roots.next()?;
        if roots.next().is_some() {
            return None;
        }
        let (_, child) = root.children.iter().find(|e| e.field == field)?.target?;
        Some([root.id, child])
    }

    pub(in crate::verifier) fn transport_position(
        &self,
        op: &I,
        budget: &mut LogicBudget,
    ) -> Result<Self, E> {
        let (parent, field) = match *op {
            I::PermissionAttachAt { parent, field, .. }
            | I::PermissionDetachAt { parent, field, .. } => (parent, field),
            _ => return Err(BAD),
        };
        audit(self, budget)?;
        let (root_holder, root) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| n.parent.is_none() && n.binding.is_some_and(|b| b.permission == parent))
            .ok_or(E::MissingAuthority)?;
        let index = root
            .children
            .iter()
            .position(|e| e.field == field)
            .ok_or(E::MissingAuthority)?;
        let edge = root.children[index];
        let (holder, _) = edge.target.ok_or(E::MissingAuthority)?;
        let node = &self.predicates.compositions[&holder];
        let mut next = self.transition_candidate();
        let mut entry = next.predicates.compositions.remove(&holder).ok_or(BAD)?;
        let mut destination = holder;
        let slot = match *op {
            I::PermissionAttachAt { child, .. }
                if !node.attached && node.binding.is_some_and(|b| child == b.permission) =>
            {
                entry.attached = true;
                Some(node.attachment(root.id, field))
            }
            I::PermissionDetachAt {
                pointer, result, ..
            } if node.attached
                && result.ty == VirType::Permission
                && self.value(pointer) == Some(&AbstractValue::Pointer(node.pointer)) =>
            {
                entry.attached = false;
                if let Some(b) = entry.binding.as_mut() {
                    b.permission = result.id;
                } else {
                    if !root
                        .descent
                        .direct(pointer, root.id, field, (holder, node.id))
                    {
                        return Err(BAD);
                    }
                    entry.binding = Some(PredicateBinding {
                        pointer,
                        permission: result.id,
                    });
                    destination = PredicateHolder(pointer.get());
                }
                next.define_value(
                    result.id,
                    AbstractValue::Permission(
                        edge.slot
                            .ok_or(E::MissingAuthority)?
                            .permission
                            .with_availability(PermissionAvailability::Consumed),
                    ),
                )
                .map_err(|_| BAD)?;
                None
            }
            _ => return Err(BAD),
        };
        if next.predicates.contains(&destination) {
            return Err(E::HolderOccupied);
        }
        next.predicates.compositions.insert(destination, entry);
        let root = next
            .predicates
            .compositions
            .get_mut(root_holder)
            .ok_or(BAD)?;
        if node.binding.is_none() {
            root.descent.retain_siblings(field);
        } else {
            root.descent = Default::default();
        }
        root.children[index].target = Some((destination, node.id));
        root.children[index].slot = slot;
        audit(&next, budget)?;
        Ok(next)
    }
}
