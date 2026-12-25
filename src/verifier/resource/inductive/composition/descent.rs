//! Read-only routes from a whole packed root. A route is built by successful
//! field loads, never by looking up a node with an equal raw address. Each
//! hop points to the preceding SSA read and an actual, attached child.
use super::*;
use crate::{VirLoanEffect, VirLoanId, VirLoanKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Hop {
    from: Option<VirValueId>,
    parent: InductiveInstanceId,
    field: u32,
    child: (PredicateHolder, InductiveInstanceId),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Reads {
    steps: BTreeMap<VirValueId, Hop>,
    pub(super) active: Option<(VirLoanId, VirValueId)>,
}

impl Reads {
    pub(super) fn direct(
        &self,
        id: VirValueId,
        parent: InductiveInstanceId,
        field: u32,
        child: (PredicateHolder, InductiveInstanceId),
    ) -> bool {
        self.steps.get(&id)
            == Some(&Hop {
                from: None,
                parent,
                field,
                child,
            })
    }
    pub(super) fn retain_siblings(&mut self, field: u32) {
        self.steps
            .retain(|_, h| h.from.is_none() && h.field != field);
    }
}
impl Node {
    pub(super) fn whole_root(&self) -> bool {
        self.parent.is_none()
            && !self.attached
            && self
                .children
                .iter()
                .all(|e| e.slot.is_some() == e.target.is_some())
    }

    fn link(
        &self,
        state: &ResourceState,
        pointer: AbstractPointer,
        access: VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Option<&Edge> {
        if pointer.provenance() != self.pointer.provenance()
            || pointer.memory_access() != Some(access)
        {
            return None;
        }
        let memory = &self.memory;
        let positions = self
            .declaration
            .body
            .validate_positions(&crate::vir::inductive_schema::Schema(memory), budget, false)
            .ok()?;
        let obs = Observations {
            state,
            memory,
            shape: positions.first()?,
            head: Some(self.allocation),
            retired_back_link: None,
        };
        for edge in &self.children {
            let (_, range, cell) = obs.address_cell(edge.field).ok()?;
            if cell == access && pointer.offset_bytes() == U64Interval::exact(range.start()) {
                return Some(edge);
            }
        }
        None
    }

    // Traverse the recorded predecessor chain, not the current pointer graph.
    // Audit has already checked exclusivity, actual memory and the whole frame.
    fn selected<'a>(
        &self,
        state: &'a ResourceState,
        source: VirValueId,
        budget: &mut LogicBudget,
    ) -> Result<&'a Node, E> {
        if !self.whole_root() {
            return Err(BAD);
        }
        let node = |key: &VirValueId| {
            let hop = self.descent.steps.get(key).ok_or(BAD)?;
            let child = state.predicates.compositions.get(&hop.child.0).ok_or(BAD)?;
            if child.id != hop.child.1
                || child.parent != Some((hop.parent, hop.field))
                || !child.attached
                || state.value(*key) != Some(&AbstractValue::Pointer(child.pointer))
            {
                return Err(BAD);
            }
            Ok(child)
        };
        let target = node(&source)?;
        let mut cursor = source;
        loop {
            budget.charge(1).map_err(|_| E::Budget)?;
            let hop = self.descent.steps.get(&cursor).ok_or(BAD)?;
            let parent = match hop.from {
                Some(prev) => node(&prev)?,
                None => self,
            };
            if parent.id != hop.parent
                || parent.id <= hop.child.1
                || !parent.children.iter().any(|e| {
                    e.field == hop.field && e.target == Some(hop.child) && e.slot.is_some()
                })
            {
                return Err(BAD);
            }
            let Some(prev) = hop.from else {
                return Ok(target);
            };
            cursor = prev;
        }
    }
}

impl ResourceState {
    pub(in super::super) fn position_link_read(
        &self,
        memory: &VirMemorySchema,
        module: u32,
        parent: VirValueId,
        pointer: AbstractPointer,
        access: VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Option<AbstractPermission> {
        let root = self
            .predicates
            .compositions
            .values()
            .find(|n| n.binding.is_some_and(|b| b.permission == parent))?;
        if !root.whole_root() || root.declaration.module != module || root.memory.as_ref() != memory
        {
            return None;
        }
        audit(self, budget).ok()?;
        root.link(self, pointer, access, budget)?;
        Some(root.permission)
    }

    pub(in crate::verifier) fn record_descent(
        &mut self,
        permission: VirValueId,
        pointer: VirValueId,
        access: VirMemoryAccess,
        result: VirValueId,
    ) {
        if self.predicates.compositions.is_empty() {
            return;
        }
        if let Some((holder, hop)) = self.loaded_hop(permission, pointer, access, result) {
            let root = self.predicates.compositions.get_mut(&holder).unwrap();
            root.descent.steps.insert(result, hop);
        }
    }

    fn loaded_hop(
        &self,
        permission: VirValueId,
        pointer: VirValueId,
        access: VirMemoryAccess,
        result: VirValueId,
    ) -> Option<(PredicateHolder, Hop)> {
        let AbstractValue::Permission(authority) = self.value(permission)? else {
            return None;
        };
        let AbstractValue::Pointer(pointer) = self.value(pointer)? else {
            return None;
        };
        let nodes = &self.predicates.compositions;
        let (holder, parent, from) = match authority.authority() {
            PermissionAuthority::Owner => {
                let (&holder, root) = nodes.iter().find(|(_, n)| {
                    n.binding.is_some_and(|b| b.permission == permission) && n.whole_root()
                })?;
                (holder, root, None)
            }
            PermissionAuthority::Loan(loan) => {
                let (&holder, root) = nodes
                    .iter()
                    .find(|(_, n)| n.descent.active.is_some_and(|(id, _)| id == loan))?;
                let (_, source) = root.descent.active?;
                let target = nodes.get(&root.descent.steps.get(&source)?.child.0)?;
                (holder, target, Some(source))
            }
            _ => return None,
        };
        let edge = parent.link(self, *pointer, access, &mut Default::default())?;
        let child = edge.target?;
        let target = nodes.get(&child.0)?;
        if edge.slot != Some(target.attachment(parent.id, edge.field))
            || self.value(result) != Some(&AbstractValue::Pointer(target.pointer))
        {
            return None;
        }
        Some((
            holder,
            Hop {
                from,
                parent: parent.id,
                field: edge.field,
                child,
            },
        ))
    }

    pub(in super::super) fn begin_position_read(
        &self,
        memory: &VirMemorySchema,
        effect: VirLoanEffect,
        access: VirMemoryAccess,
        budget: &mut LogicBudget,
    ) -> Result<(Self, AbstractPointer), E> {
        if effect.kind != VirLoanKind::Shared || effect.parent.is_some() {
            return Err(BAD);
        }
        audit(self, budget)?;
        let (holder, root) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| {
                n.binding
                    .is_some_and(|b| b.permission == effect.source_permission)
            })
            .ok_or(BAD)?;
        let child = root.selected(self, effect.source_pointer, budget)?;
        if memory != root.memory.as_ref()
            || child.pointer.memory_access() != Some(access)
            || effect.range.start_bytes != 0
            // Checked raw sites use a symbolic whole-address envelope. The
            // actual loan footprint is derived from the exact child access.
            || (effect.range.end_bytes != u64::MAX && effect.range.end_bytes != self.allocation(child.allocation).ok_or(BAD)?.size_bytes())
        {
            return Err(BAD);
        }
        let mut next = self.transition_candidate();
        next.predicates
            .compositions
            .get_mut(holder)
            .ok_or(BAD)?
            .descent
            .active = Some((effect.loan, effect.source_pointer));
        Ok((next, child.pointer))
    }

    pub(in super::super) fn end_position_read(&mut self, id: VirLoanId) -> Result<(), E> {
        let Some((holder, root)) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| n.descent.active.is_some_and(|(loan, _)| loan == id))
        else {
            return Ok(());
        };
        let (_, source) = root.descent.active.ok_or(BAD)?;
        let mut budget = LogicBudget::default();
        let child = root.selected(self, source, &mut budget)?;
        let loan = self.loan(id).ok_or(BAD)?;
        if loan.activity() != LoanActivity::Ended
            || !loan.authorities().is_empty()
            || loan.kind() != VirLoanKind::Shared
            || loan.provenance() != child.pointer.provenance()
            || loan.actual_range() != child.permission.range()
        {
            return Err(E::Borrowed);
        }
        let mut next = self.transition_candidate();
        next.predicates
            .compositions
            .get_mut(holder)
            .ok_or(BAD)?
            .descent
            .active = None;
        audit(&next, &mut budget)?;
        *self = next;
        Ok(())
    }
}
