//! A symbolic, nonempty physical spine. The bottom cell implements an
//! empty logical pool. At the cut `tail` denotes an arbitrary closed pool,
//! not the first iteration's heap. No instruction may inspect its contents.
//! A finite prefix above it carries the exact tokens consumed by Attach.
use super::super::cell::Cell;
use super::*;
use crate::{VirBlockId, VirPredicateId, VirValue};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Incoming {
    pub block: VirBlockId,
    pub case: usize,
    pub arm: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PoolProof {
    pub header: VirBlockId,
    pub predicate: VirPredicateId,
    /// For each frozen block case, the predecessor (block, case, arm).
    /// Both induction constructors start at the same preheader edge.
    pub routes: BTreeMap<(VirBlockId, usize), Option<Incoming>>,
    pub events: Vec<Record>,
    pub logic_steps: usize,
}
impl PoolProof {
    pub(in crate::verifier) fn weight(&self) -> usize {
        self.events.iter().fold(self.routes.len(), |n, r| {
            n.saturating_add(1).saturating_add(match &r.event {
                PoolEvent::Back { prefix, .. } => prefix.len(),
                PoolEvent::Consume { prefix, frame, .. } => {
                    prefix.len().saturating_add(frame.len())
                }
                _ => 0,
            })
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    pub location: VirLocation,
    pub case: usize,
    pub event: PoolEvent,
}
/// Local allocation names are binders, not process-wide identities. `prefix`
/// is ordered outermost first; `tail` binds the entire unenumerated remainder.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PoolEvent {
    Entry {
        root: PredicateBinding,
    },
    /// Either the sentinel or one member and a strictly smaller sealed pool.
    Open {
        head: Id,
        remainder: Option<Id>,
    },
    Fresh {
        binding: PredicateBinding,
    },
    Insert {
        member: Id,
        parent: VirValueId,
        child: VirValueId,
    },
    Take {
        member: Id,
        parent: VirValueId,
        rest: PredicateBinding,
    },
    Release {
        member: Id,
        permission: VirValueId,
    },
    Back {
        root: PredicateBinding,
        prefix: Vec<Id>,
        tail: Id,
    },
    Consume {
        root: PredicateBinding,
        prefix: Vec<Id>,
        tail: Id,
        callee: VirFunctionId,
        /// Live independent owners outside the delivered package.
        frame: Vec<Id>,
    },
    Return,
}

#[derive(Clone, Copy)]
pub(in crate::verifier) struct Schema {
    pub element: VirMemoryAccess,
    link: Cell,
    pub predicate: VirPredicateId,
}
impl Schema {
    pub(in crate::verifier) fn new(
        unit: &crate::VirUnit,
        predicate: VirPredicateId,
        b: &mut LogicBudget,
    ) -> Option<Self> {
        let decl = unit.specs.predicates().get(predicate.get() as usize)?;
        let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
            return None;
        };
        let shape = crate::predicate_logic::auxiliary::induction::segment_shape(body)?;
        if (shape.root, shape.end) != (0, 1) || shape.predecessor.is_some() {
            return None;
        }
        let element = shape.ty;
        let VirMemoryTypeKind::Struct { fields } = unit.memory.kind(element.ty)? else {
            return None;
        };
        let field = *fields.get(shape.field as usize)?;
        let links = Cell::all(&unit.memory, element, b).ok()?;
        if links.len() != 1 {
            return None;
        }
        let link = *links.values().next()?;
        (field == link.field).then_some(Self {
            element,
            link,
            predicate,
        })
    }
}

#[derive(Clone, Copy)]
struct Slot {
    id: Id,
    pointer: AbstractPointer,
    permission: AbstractPermission,
}
#[derive(Clone, Default)]
pub(in crate::verifier) struct Frame {
    // None only before the induction cut and after an actual consuming call.
    tail: Option<Id>,
    slots: BTreeMap<Id, Slot>,
    exposed: BTreeSet<Id>,
    sentinel: bool,
}
fn token(s: &ResourceState, v: VirValueId) -> Option<AbstractPermission> {
    let AbstractValue::Permission(p) = *s.value(v)? else {
        return None;
    };
    (p.availability() == PermissionAvailability::Available).then_some(p)
}
fn pointer(s: &ResourceState, v: VirValueId) -> Option<AbstractPointer> {
    let AbstractValue::Pointer(p) = *s.value(v)? else {
        return None;
    };
    Some(p)
}
fn identity(p: AbstractPermission) -> Option<Id> {
    let AbstractProvenance::Known(id) = p.provenance() else {
        return None;
    };
    Some(id)
}
fn direct(s: &ResourceState, m: &VirMemorySchema, schema: Schema, v: VirValueId) -> Option<Slot> {
    let permission = token(s, v)?;
    let id = identity(permission)?;
    let (ssa, pointer) = s.values().keys().find_map(|&k| {
        let p = pointer(s, k)?;
        (address(p) == Some(Address::Location(id, 0)) && p.memory_access() == Some(schema.element))
            .then_some((k, p))
    })?;
    if whole::check_head_owner(
        s,
        m,
        schema.element,
        PredicateBinding {
            pointer: ssa,
            permission: v,
        },
    )
    .ok()?
        != id
    {
        return None;
    }
    whole::check_node_initialized(s, id).ok()?;
    Some(Slot {
        id,
        pointer,
        permission,
    })
}
fn consume(s: &mut ResourceState, v: VirValueId) -> Option<()> {
    let AbstractValue::Permission(p) = s.value_mut(v)? else {
        return None;
    };
    p.mark_consumed();
    Some(())
}
pub(in crate::verifier::resource::owner_sets) fn dead(s: &ResourceState, id: Id) -> bool {
    s.allocation(id).is_some_and(|a| {
        a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
    })
}

impl Frame {
    pub(in crate::verifier) fn empty(&self) -> bool {
        self.tail.is_none() && self.slots.is_empty() && self.exposed.is_empty()
    }
    /// Only one live root may cross a header. No other address can name
    /// the old representative, and no assertion on its data is inherited.
    pub(in crate::verifier) fn cut(
        &self,
        s: &ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        params: &[VirValue],
        b: &mut LogicBudget,
    ) -> Option<(PredicateBinding, Vec<Id>)> {
        let mut root = None;
        let mut token = None;
        for p in params {
            b.charge(1).ok()?;
            match *s.value(p.id)? {
                AbstractValue::U64(_) | AbstractValue::Bool(_) => {}
                AbstractValue::Pointer(v) if v.is_exact_null() => {}
                AbstractValue::Pointer(_) if root.is_none() => root = Some(p.id),
                AbstractValue::Permission(_) if token.is_none() => token = Some(p.id),
                _ => return None,
            }
        }
        let binding = PredicateBinding {
            pointer: root?,
            permission: token?,
        };
        let id = whole::check_head_owner(s, m, schema.element, binding).ok()?;
        whole::check_node_initialized(s, id).ok()?;
        if self.tail.is_none() {
            if !self.empty()
                || s.allocations().len() != 1
                || schema.link.contents(s, id)? != Address::Null
            {
                return None;
            }
            return Some((binding, vec![]));
        }
        let mut prefix = self.prefix(s, m, schema, id, b)?;
        prefix.push(self.tail?);
        b.charge(s.allocations().len()).ok()?;
        if prefix.len() != self.exposed.len() + 1
            || s.allocations()
                .keys()
                .any(|&a| !dead(s, a) && self.tail != Some(a) && !self.exposed.contains(&a))
        {
            return None;
        }
        Some((binding, prefix))
    }
    /// The induction premise ranges over two constructors. Names are
    /// scoped to this cut, never the Allocate SSA of a previous iteration.
    /// The Step premise includes the original slot; its existence is proved
    /// by Entry/Back, not inferred from the value stored in the link.
    pub(in crate::verifier) fn arbitrary(
        s: &ResourceState,
        params: &[VirValue],
        binding: PredicateBinding,
        schema: Schema,
        nonempty: bool,
    ) -> Option<(Self, ResourceState, PoolEvent)> {
        let owner = token(s, binding.permission)?;
        let mut node = s.allocation(identity(owner)?)?.clone();
        node.clear_scalar_contents();
        let head = Id::External(0);
        let remainder = nonempty.then_some(Id::External(1));
        let address = |id| {
            AbstractPointer::new(
                AbstractProvenance::Known(id),
                U64Interval::exact(0),
                node.alignment(),
            )
            .with_memory_access(Some(schema.element))
        };
        let permission = |id| {
            AbstractPermission::new(
                AbstractProvenance::Known(id),
                owner.range(),
                owner.access(),
                owner.free_capability(),
            )
        };
        let mut out = ResourceState::new();
        let mut frame = Self {
            tail: Some(remainder.unwrap_or(head)),
            sentinel: !nonempty,
            ..Default::default()
        };
        if let Some(id) = remainder {
            out.define_allocation(id, node.clone()).ok()?;
            frame.slots.insert(
                head,
                Slot {
                    id,
                    pointer: address(id),
                    permission: permission(id),
                },
            );
            frame.exposed.insert(head);
        }
        for p in params {
            let value = if p.id == binding.pointer {
                AbstractValue::Pointer(address(head))
            } else if p.id == binding.permission {
                AbstractValue::Permission(permission(head))
            } else if matches!(p.ty, crate::VirType::U64 | crate::VirType::Bool) {
                crate::verifier::transfer::unknown_value(p.ty)
            } else {
                *s.value(p.id)?
            };
            out.define_value(p.id, value).ok()?;
        }
        let link = remainder.map(address).unwrap_or_else(AbstractPointer::null);
        node.record_address_content(schema.link.range, schema.link.access, link);
        out.define_allocation(head, node).ok()?;
        Some((frame, out, PoolEvent::Open { head, remainder }))
    }
    /// Validate the exact attachment spine down to, but not through, the
    /// quantified suffix. Every hidden cell has the actual saved authority.
    fn prefix(
        &self,
        s: &ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        mut parent: Id,
        b: &mut LogicBudget,
    ) -> Option<Vec<Id>> {
        let mut order = vec![];
        while parent != self.tail? {
            b.charge(1).ok()?;
            if !self.exposed.contains(&parent) || order.len() >= self.slots.len() {
                return None;
            }
            let slot = self.slots.get(&parent)?;
            if schema.link.contents(s, parent)? != Address::Location(slot.id, 0)
                || whole::check_node_owner(
                    s,
                    m,
                    schema.element,
                    slot.pointer,
                    slot.permission,
                    PermissionAvailability::Available,
                )
                .ok()?
                    != slot.id
            {
                return None;
            }
            whole::check_node_initialized(s, slot.id).ok()?;
            whole::check_exclusive(s, slot.id, None, slot.pointer).ok()?;
            order.push(parent);
            parent = slot.id;
        }
        (order.len() == self.slots.len()).then_some(order)
    }
    pub(in crate::verifier) fn transport(
        &mut self,
        s: &mut ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        op: &I,
        b: &mut LogicBudget,
    ) -> Option<PoolEvent> {
        let (parent, direction) = match *op {
            I::PermissionAttach { parent, .. } => (parent, Direction::Insert),
            I::PermissionDetach { parent, .. } => (parent, Direction::Take),
            _ => return None,
        };
        let member = direct(s, m, schema, parent)?.id;
        if !self.exposed.contains(&member) {
            return None;
        }
        let (law, proof) = Law::propose(schema.element, direction, b).ok()?;
        law.replay(&proof, b).ok()?;
        match *op {
            I::PermissionAttach { child, .. } => {
                let slot = direct(s, m, schema, child)?;
                // Allocate freshness or a preceding Take establishes
                // separation from the suffix. Compare the exposed prefix too.
                if member == slot.id
                    || self.slots.contains_key(&member)
                    || self.prefix(s, m, schema, slot.id, b)?.contains(&member)
                    || schema.link.contents(s, member)? != Address::Location(slot.id, 0)
                {
                    return None;
                }
                consume(s, child)?;
                self.slots.insert(member, slot);
                Some(PoolEvent::Insert {
                    member,
                    parent,
                    child,
                })
            }
            I::PermissionDetach {
                pointer: raw,
                result,
                ..
            } => {
                self.prefix(s, m, schema, member, b)?;
                let child = self.slots.remove(&member)?;
                if address(pointer(s, raw)?)? != Address::Location(child.id, 0) {
                    return None;
                }
                s.define_value(result.id, AbstractValue::Permission(child.permission))
                    .ok()?;
                let rest = PredicateBinding {
                    pointer: raw,
                    permission: result.id,
                };
                if whole::check_head_owner(s, m, schema.element, rest).ok()? != child.id {
                    return None;
                }
                Some(PoolEvent::Take {
                    member,
                    parent,
                    rest,
                })
            }
            _ => None,
        }
    }
    pub(in crate::verifier) fn ordinary(
        &self,
        s: &ResourceState,
        schema: Schema,
        op: &I,
    ) -> Option<()> {
        match *op {
            I::Allocate { element, .. } if element == schema.element => {}
            I::Constant { .. }
            | I::Compare { .. }
            | I::WordAdd { .. }
            | I::FieldAddress { .. }
            | I::PermissionMove { .. }
            | I::RawAddress { .. }
            | I::Check { .. }
            | I::PointerCompare { .. } => {}
            I::Load { permission, .. }
            | I::Initialize { permission, .. }
            | I::Write { permission, .. }
            | I::Store { permission, .. }
            | I::ObjectDrop { permission, .. }
            | I::Free { permission, .. } => {
                let id = identity(token(s, permission)?)?;
                let read = matches!(op, I::Load { .. });
                if (self.tail == Some(id) && !(self.sentinel && read))
                    || (self.slots.contains_key(&id) && !read)
                {
                    return None;
                }
            }
            _ => return None,
        }
        Some(())
    }
    pub(in crate::verifier) fn observe(
        &mut self,
        s: &ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        op: &I,
    ) -> Option<Option<PoolEvent>> {
        match *op {
            I::Allocate {
                pointer_result,
                permission_result,
                ..
            } => {
                let binding = PredicateBinding {
                    pointer: pointer_result.id,
                    permission: permission_result.id,
                };
                let id = whole::check_head_owner(s, m, schema.element, binding).ok()?;
                if id != Id::vir_allocation_site(binding.pointer) {
                    return None;
                }
                if s.allocation(id)?.alignment().bytes()
                    != m.layout(schema.element.layout)?.alignment
                {
                    return None;
                }
                if self.tail.is_some() && (self.tail == Some(id) || !self.exposed.insert(id)) {
                    return None;
                }
                Some(Some(PoolEvent::Fresh { binding }))
            }
            I::Free { permission, .. } => {
                let AbstractValue::Permission(p) = *s.value(permission)? else {
                    return None;
                };
                let member = identity(p)?;
                if p.availability() != PermissionAvailability::Consumed
                    || !dead(s, member)
                    || !self.exposed.remove(&member)
                {
                    return None;
                }
                Some(Some(PoolEvent::Release { member, permission }))
            }
            _ => Some(None),
        }
    }
    /// The slot walk checks every member of the delivered package. Remaining
    /// exposed names must still have their own, distinct available tokens.
    pub(in crate::verifier) fn independent(
        &self,
        s: &ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        b: &mut LogicBudget,
    ) -> Option<Vec<Id>> {
        b.charge(s.values().len() + self.exposed.len()).ok()?;
        let mut live = BTreeSet::new();
        for &v in s.values().keys() {
            if token(s, v).is_some() && !live.insert(direct(s, m, schema, v)?.id) {
                return None;
            }
        }
        (live == self.exposed).then(|| live.into_iter().collect())
    }
    pub(in crate::verifier) fn deliver(
        &mut self,
        s: &mut ResourceState,
        m: &VirMemorySchema,
        schema: Schema,
        binding: PredicateBinding,
        end: VirValueId,
        b: &mut LogicBudget,
    ) -> Option<(Vec<Id>, Id)> {
        if !pointer(s, end)?.is_exact_null() {
            return None;
        }
        let root = whole::check_head_owner(s, m, schema.element, binding).ok()?;
        whole::check_node_initialized(s, root).ok()?;
        let prefix = self.prefix(s, m, schema, root, b)?;
        let tail = self.tail.take()?;
        consume(s, binding.permission)?;
        for &id in prefix.iter().chain([&tail]) {
            b.charge(1).ok()?;
            if id != tail && !self.exposed.remove(&id) {
                return None;
            }
            s.allocation_mut(id)?.mark_dead();
            if !dead(s, id) {
                return None;
            }
        }
        self.slots.clear();
        Some((prefix, tail))
    }
}
