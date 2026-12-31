//! Evidence sampled from the actual CFG transfer, not the symbolic walker.
//! This is private comparison data; it cannot install a heap or an IH.
use super::*;
use crate::predicate_logic::delivery::word::{self, Cells, Side};
use crate::verifier::{PathCondition, summary::audit::ResourceSubstitution};
use step::Node;
mod selection;

#[cfg(test)]
mod tests;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Trace {
    // Nonempty direct suffix, then (only for selection on that suffix)
    // whether its own successor is nonempty. None is not a false test.
    occupied: bool,
    // Observed from actual pre-load cells, separately from entry slots.
    prefix: word::Prefix<Node>,
    // From the actual result, in reservation order. The first reservation
    // can be an ABI envelope rather than an in-memory link.
    pub(in crate::verifier::resource::inductive::extraction) transport: Vec<Node>,
    pub(in crate::verifier::resource::inductive::extraction) links: [VirFieldId; 2],
    next: Option<bool>,
    pub visits: Vec<(VirBlockId, usize)>,
    pub stores: Vec<Store>,
    pub(in crate::verifier::resource::inductive::extraction) accesses:
        Vec<(plan::Access, SummaryFootprint)>,
    pub cut: Option<Cut>,
    pub(in crate::verifier::resource::inductive::extraction) returned: Option<Node>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Cut {
    pub site: VirLocation,
    pub guard: PathCondition,
    pub arguments: Vec<(VirValueId, Option<AbstractValue>)>,
    pub child: ResourceSubstitution,
    pub exposed: ResourceSubstitution,
    pub detached: bool,
    pub results: Vec<AbstractValue>,
}

impl Trace {
    pub(in crate::verifier::resource::inductive::extraction) fn successor(
        &self,
        node: Node,
    ) -> Option<bool> {
        Some(self.prefix.read(node)?.is_some())
    }

    // Reconcile the access order and actual loaded links with the original
    // reservations. Occupancy alone must never supply an unread edge.
    fn input(&self, inverse: bool) -> Option<&[Node]> {
        use Node::*;
        let mut required = word::Prefix::new(Root);
        for &((write, owner, field), _) in &self.accesses {
            if write || field != self.links[0] {
                continue;
            }
            let next = match owner {
                Root => self.occupied.then_some(if inverse { Rest } else { Child }),
                Child if !inverse => self.next?.then_some(Rest),
                _ => return None,
            };
            required.record(owner, next)?;
        }
        if required != self.prefix
            || self.successor(Root)? != self.occupied
            || self.next.is_some() != (!inverse && self.occupied)
            || self.successor(Child) != self.next
        {
            return None;
        }
        Some(self.prefix.names())
    }

    pub(in crate::verifier) fn occupied(&self) -> bool {
        self.occupied
    }

    // Project only exposed originals. Opaque suffixes stay inside their
    // enclosing owner. Never derive an edge from the order of ABI roles.
    pub(in crate::verifier) fn envelope(
        &self,
        abi: &crate::VirAbiSignature,
    ) -> Option<Vec<ResourceName>> {
        let input = |parameter| ResourceName::Input {
            parameter,
            payload_offsets: vec![],
        };
        if self.transport.first().copied()? != self.returned? {
            return None;
        }
        let mut exposed = BTreeMap::new();
        match abi.parameters() {
            [_, other] if other.interface().transfer == VirInterfaceTransfer::Move => {
                let [[root, _], [item, _]] = owners(abi)?;
                exposed.insert(Node::Root, input(root));
                exposed.insert(Node::Child, input(item));
            }
            [_, other] if other.interface().transfer == VirInterfaceTransfer::Copy => {
                let [[root, _]] = owners(abi)?;
                if self
                    .cut
                    .as_ref()
                    .is_some_and(|cut| cut.child.formal != input(root))
                {
                    return None;
                }
                exposed.insert(Node::Root, input(root));
                let returned = self.returned?;
                if returned != Node::Root {
                    exposed.insert(returned, ResourceName::InductiveChild { parameter: root });
                }
            }
            _ => return None,
        }
        let out = self
            .transport
            .iter()
            .filter_map(|n| exposed.remove(n))
            .collect();
        exposed.is_empty().then_some(out)
    }

    // Bind only the observed original. In particular the two different
    // local proof variables may have the same projected child name.
    pub(in crate::verifier) fn bind_return(
        &self,
        abi: &crate::VirAbiSignature,
        names: &mut BTreeMap<AbstractAllocationId, ResourceName>,
        actual: AbstractAllocationId,
    ) -> Option<()> {
        let envelope = self.envelope(abi)?;
        let name = envelope.first()?;
        let expected = match self.returned? {
            Node::Root => return (names.get(&actual) == Some(name)).then_some(()),
            Node::Child => CHILD,
            Node::Selected => self.cut.as_ref()?.exposed.allocation,
            Node::Rest => return None,
        };
        if actual != expected
            || !matches!(name, ResourceName::InductiveChild { .. })
            || names.contains_key(&actual)
        {
            return None;
        }
        names.insert(actual, name.clone());
        Some(())
    }

    pub(in crate::verifier) fn placement(
        &self,
        suffix: bool,
    ) -> Option<crate::predicate_logic::delivery::word::Cut> {
        use word::Cut;
        if self.cut.is_some()
            || self.next.is_some()
            || self.occupied != suffix
            || self.returned != Some(Node::Root)
            || self.transport.first() != self.returned.as_ref()
        {
            return None;
        }
        let cut = Cut::recover(self.input(true)?, &[Node::Child], &self.transport)?;
        let expected = step::Boundary::insertion(suffix, cut)?;
        if self.accesses.iter().any(|&((write, owner, field), _)| {
            !write && (owner != Node::Root || field != self.links[0])
        }) {
            return None;
        }
        self.check_stores(expected.before, expected.after)?;
        Some(cut)
    }

    fn check_stores(&self, before: Cells<Node>, mut remaining: Cells<Node>) -> Option<()> {
        let [forward, backward] = self.links;
        remaining.retain(|cell, value| before.get(cell) != Some(value));
        let mut stores = self.stores.iter();
        for &((write, owner, field), _) in &self.accesses {
            if !write {
                continue;
            }
            let side = if field == forward {
                Side::Next
            } else if field == backward {
                Side::Previous
            } else {
                return None;
            };
            let store = stores.next()?;
            if store.owner != owner || remaining.remove(&(owner, side))? != store.address {
                return None;
            }
        }
        (stores.next().is_none() && remaining.is_empty()).then_some(())
    }
}

impl Path {
    // Inspect the exposed physical premise before the first instruction.
    // A missing slot requires a known null cell; a nonempty one requires
    // both directions and the exact reservation, not just a non-null link.
    pub(in crate::verifier) fn trace(&self, abi: &crate::VirAbiSignature) -> Option<Trace> {
        let occupied = |parent, child| match self.slots.get(&parent) {
            Some(token)
                if *token == self.expected_token(child)? && self.linked(parent, child)? =>
            {
                Some(true)
            }
            None if self
                .state
                .allocation(parent)?
                .address_content(self.forward, self.layout.raw)?
                .is_exact_null() =>
            {
                Some(false)
            }
            _ => None,
        };
        let (occupied, next) = match abi.parameters() {
            [_, other] if other.interface().transfer == VirInterfaceTransfer::Copy => {
                let present = occupied(self.root, self.member)?;
                (
                    present,
                    if present {
                        Some(occupied(self.member, REST)?)
                    } else {
                        None
                    },
                )
            }
            [_, other] if other.interface().transfer == VirInterfaceTransfer::Move => {
                (occupied(self.root, REST)?, None)
            }
            _ => return None,
        };
        Some(Trace {
            occupied,
            prefix: word::Prefix::new(Node::Root),
            transport: vec![],
            links: [self.layout.forward, self.layout.backward],
            next,
            visits: vec![],
            accesses: vec![],
            stores: vec![],
            cut: None,
            returned: None,
        })
    }

    // Freeze the return before any export. Neither the case label nor the
    // expected output slots may identify the carrier for this observation.
    pub(in crate::verifier) fn observe_return(
        &self,
        trace: &mut Trace,
        values: &[VirValueId],
    ) -> Option<()> {
        let [pointer, permission] = values else {
            return None;
        };
        let AbstractValue::Pointer(ptr) = *self.state.value(*pointer)? else {
            return None;
        };
        let actual = id(ptr.provenance())?;
        if trace.returned.is_some()
            || ptr != self.address(actual)
            || self.permission(*permission)? != self.expected_token(actual)?
        {
            return None;
        }
        let role = if actual == self.root {
            Node::Root
        } else {
            if self.slots.get(&actual) != Some(&self.expected_token(self.root)?) {
                return None;
            }
            if actual == self.member {
                Node::Child
            } else if actual == SELECTED && trace.cut.as_ref()?.exposed.allocation == actual {
                Node::Selected
            } else {
                return None;
            }
        };
        let mut cursor = actual;
        let mut transport = vec![role];
        while let Some(&token) = self.slots.get(&cursor) {
            let next = id(token.provenance())?;
            let node = if next == self.root {
                Node::Root
            } else if next == self.member {
                Node::Child
            } else if next == REST {
                Node::Rest
            } else {
                return None;
            };
            // The envelope is not a next pointer. Every incidence within
            // the remainder must still agree in both directions.
            let envelope = cursor == actual && next == self.root;
            if transport.contains(&node)
                || token != self.expected_token(next)?
                || (!envelope && !self.linked(cursor, next)?)
            {
                return None;
            }
            transport.push(node);
            cursor = next;
        }
        if transport.len() != self.state.allocations.len()
            || transport.len() != self.slots.len() + 1
            || !trace.transport.is_empty()
        {
            return None;
        }
        trace.transport = transport;
        trace.returned = Some(role);
        Some(())
    }

    // An access belongs to a formal root only if its real owner came from
    // that argument. Other exposed operands belong to the root's tail.
    pub(in crate::verifier) fn observe_access(
        &self,
        trace: &mut Trace,
        abi: &crate::VirAbiSignature,
        memory: &VirMemorySchema,
        block: VirBlockId,
        index: usize,
        op: &I,
    ) -> Option<()> {
        let (pointer, permission, access, write) = match *op {
            I::Load {
                pointer,
                permission,
                access,
                ..
            } => (pointer, permission, access, false),
            I::Write {
                pointer,
                permission,
                access,
                ..
            } => (pointer, permission, access, true),
            _ => return Some(()),
        };
        let AbstractValue::Pointer(p) = *self.state.value(pointer)? else {
            return None;
        };
        let owner = id(p.provenance())?;
        if self.permission(permission)? != self.expected_token(owner)?
            || p.memory_access() != Some(access)
        {
            return None;
        }
        let offset = p.offset_bytes().exact_value()?;
        let (field, range) = if access == self.layout.raw {
            [
                (self.layout.forward, self.forward),
                (self.layout.backward, self.backward),
            ]
            .into_iter()
            .find(|(_, r)| r.start() == offset)?
        } else {
            if write || Some(access) != self.layout.key || owner != self.member {
                return None;
            }
            let field = memory
                .layout(self.layout.node.layout)?
                .fields
                .iter()
                .find(|f| f.offset_bytes == offset)?
                .field;
            if memory.field(field)?.ty != access.ty {
                return None;
            }
            let range =
                ByteRange::from_start_and_length(offset, memory.layout(access.layout)?.size_bytes)
                    .ok()?;
            (field, range)
        };
        let role = if owner == self.root {
            step::Node::Root
        } else if owner == self.member {
            step::Node::Child
        } else if owner == REST {
            step::Node::Rest
        } else {
            return None;
        };
        if trace.cut.is_some() {
            let incidence = (role == Node::Root && field == self.layout.forward)
                || (role == Node::Child && field == self.layout.backward);
            if write || !incidence || !self.linked(self.root, self.member)? {
                return None;
            }
        } else if !write && field == self.layout.backward {
            let parent = match role {
                Node::Child => self.root,
                Node::Rest => self.member,
                _ => return None,
            };
            if self.inverse || !self.linked(parent, owner)? {
                return None;
            }
        }
        if !write && field == self.layout.forward {
            let ptr = self
                .state
                .allocation(owner)?
                .address_content(range, access)?;
            let next = if ptr.is_exact_null() {
                None
            } else {
                let target = id(ptr.provenance())?;
                if ptr != self.address(target) || self.state.allocation(target).is_none() {
                    return None;
                }
                Some(if target == self.member {
                    Node::Child
                } else if target == REST {
                    Node::Rest
                } else {
                    return None;
                })
            };
            trace.prefix.record(role, next)?;
        }
        let input = |i: usize| Some(*abi.parameters().get(i)?.parameter_slots().first()? as usize);
        let resource = if owner == self.root || (self.inverse && owner == self.member) {
            ResourceName::Input {
                parameter: input(usize::from(owner != self.root))?,
                payload_offsets: vec![],
            }
        } else {
            ResourceName::InductiveChild {
                parameter: input(0)?,
            }
        };
        trace.accesses.push((
            (write, role, field),
            SummaryFootprint {
                resource,
                range: SummaryRange::Exact(range),
            },
        ));
        if write {
            trace.stores.push(self.observe_store(block, index, op)?);
        }
        Some(())
    }

    // Called just after the IH transfer, with the instruction's frozen input.
    // The result, not a parent label, determines which original is exposed.
    pub(in crate::verifier) fn observe_cut(
        &self,
        trace: &mut Trace,
        site: VirLocation,
        abi: &crate::VirAbiSignature,
        before: &ResourceState,
        arguments: &[VirValueId],
        results: &[VirValue],
    ) -> Option<()> {
        let [a, p, _] = arguments else {
            return None;
        };
        let [r, q] = results else {
            return None;
        };
        let pointer = |state: &ResourceState, v| match *state.value(v)? {
            AbstractValue::Pointer(x)
                if x.offset_bytes() == U64Interval::exact(0)
                    && x.memory_access() == Some(self.layout.node) =>
            {
                id(x.provenance())
            }
            _ => None,
        };
        let child = pointer(before, *a)?;
        let result = pointer(&self.state, r.id)?;
        let detached = result != child;
        let token = self.expected_token(child)?;
        let framed = self.expected_token(self.root)?;
        let frame = |s: &ResourceState| {
            let mut keys = s
                .values
                .iter()
                .filter_map(|(&k, &v)| (v == AbstractValue::Permission(framed)).then_some(k));
            let key = keys.next()?;
            keys.next().is_none().then_some(key)
        };
        if trace.cut.is_some()
            || child != self.member
            || child == self.root
            || result == self.root
            || before.allocation(self.root)? != self.state.allocation(self.root)?
            || frame(before)? != frame(&self.state)?
            || before.value(*p) != Some(&AbstractValue::Permission(token))
            || self.state.value(*p)
                != Some(&AbstractValue::Permission(
                    token.with_availability(PermissionAvailability::Consumed),
                ))
            || self.permission(q.id)? != self.expected_token(result)?
            || before
                .allocation(child)?
                .address_content(self.forward, self.layout.raw)?
                != self.address(REST)
            || before
                .allocation(REST)?
                .address_content(self.backward, self.layout.raw)?
                != self.address(child)
            || !self.linked(self.root, child)?
        {
            return None;
        }
        // Independently check the entire surviving head and every old
        // suffix alias. The child itself is not a replacement allocation.
        let mut head = before.allocation(child)?.clone();
        if detached {
            head.forget_scalar_contents(self.forward);
        }
        if self.state.allocation(child)? != &head || self.slots.len() != 1 {
            return None;
        }
        for (&key, &value) in before.values() {
            if key == *p {
                continue;
            }
            let expected = match value {
                AbstractValue::Pointer(ptr)
                    if detached && ptr.provenance() == AbstractProvenance::Known(REST) =>
                {
                    crate::verifier::transfer::unknown_value(VirType::Pointer {
                        access: ptr.memory_access()?,
                    })
                }
                _ => value,
            };
            if self.state.value(key)? != &expected {
                return None;
            }
        }
        if self.state.values().len() != before.values().len().checked_add(results.len())? {
            return None;
        }
        self.check_forest()?;
        let exposed = if detached {
            // The wrapper edge conveys an owner, not a memory link. Check
            // the separate member now, even if it is never read by the body.
            for range in [self.forward, self.backward] {
                if !self
                    .state
                    .allocation(result)?
                    .address_content(range, self.layout.raw)?
                    .is_exact_null()
                {
                    return None;
                }
            }
            if self.state.allocation(REST).is_some()
                || self.slots.get(&result) != Some(&token)
                || before.allocation(result).is_some()
            {
                return None;
            }
            result
        } else {
            if before.allocations != self.state.allocations
                || self.slots.get(&child) != Some(&self.expected_token(REST)?)
            {
                return None;
            }
            REST
        };
        let [[parameter, _]] = owners(abi)?;
        let sub = |formal, allocation| {
            Some(ResourceSubstitution {
                formal,
                allocation,
                base: 0,
                size: self.state.allocation(allocation)?.size_bytes(),
            })
        };
        trace.cut = Some(Cut {
            site,
            guard: before.path_condition().clone(),
            arguments: arguments
                .iter()
                .map(|&v| (v, before.value(v).copied()))
                .collect(),
            child: sub(
                ResourceName::Input {
                    parameter,
                    payload_offsets: vec![],
                },
                child,
            )?,
            exposed: sub(ResourceName::InductiveChild { parameter }, exposed)?,
            detached,
            results: vec![*self.state.value(r.id)?, *self.state.value(q.id)?],
        });
        Some(())
    }
}
