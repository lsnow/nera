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
    // Reconciled with the physical reservations at entry, then with the
    // actual reads in input(). Neither check substitutes for the other.
    pub(in crate::verifier::resource::inductive::extraction) spine: Spine<Node>,
    // Identity witnesses from the actual input reservations and returned
    // permission chain. Neither is a template for installing a state.
    originals: BTreeMap<Node, AbstractAllocationId>,
    delivered: Vec<AbstractAllocationId>,
    // Observed from actual pre-load cells, separately from entry slots.
    prefix: word::Prefix<Node>,
    // From the actual result, in reservation order. The first reservation
    // can be an ABI envelope rather than an in-memory link.
    pub(in crate::verifier::resource::inductive::extraction) transport: Vec<Node>,
    pub(in crate::verifier::resource::inductive::extraction) links: [VirFieldId; 2],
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
    owner_slots: [usize; 2],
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
        use Node::Root;
        let mut required = word::Prefix::new(Root);
        for &((write, owner, field), _) in &self.accesses {
            if write || field != self.links[0] {
                continue;
            }
            required.record(owner, self.spine.prefix().read(owner)?)?;
        }
        if required != self.prefix || !self.spine.matches(&required) {
            return None;
        }
        let mut roles = required.names().iter().copied().collect::<BTreeSet<_>>();
        if inverse && !roles.insert(step::ITEM) {
            return None;
        }
        for (&role, &actual) in &self.originals {
            if !(role == Root
                || (inverse && role == step::ITEM)
                || matches!(actual, AbstractAllocationId::External(_)))
            {
                return None;
            }
        }
        let ids = self.originals.values().collect::<BTreeSet<_>>();
        (self.originals.keys().eq(roles.iter()) && ids.len() == roles.len())
            .then_some(self.prefix.names())
    }

    fn input_role(&self, actual: AbstractAllocationId) -> Option<Node> {
        let mut roles = self
            .originals
            .iter()
            .filter_map(|(&role, &id)| (id == actual).then_some(role));
        let role = roles.next()?;
        roles.next().is_none().then_some(role)
    }

    // Recover the strict application in this trace's namespace. There is
    // no way to infer a child from its numeric external id.
    pub(in crate::verifier) fn strict_input(&self) -> Option<Strict<AbstractAllocationId>> {
        self.input(false)?;
        Strict::bind(Node::Root, |n| self.spine.child(n))?
            .try_map(|n| self.originals.get(&n).copied())
    }

    pub(in crate::verifier) fn outcome(&self) -> Option<bool> {
        self.cut.as_ref()?.outcome(self.strict_input()?)
    }

    // Check the concrete chain before projecting physical operands to ABI
    // roles. Only an observed hit exchanges a hidden input for a member.
    fn check_transport(&self, inverse: bool) -> Option<()> {
        self.input(inverse)?;
        let mut live = self.originals.clone();
        if let Some(cut) = &self.cut {
            if inverse {
                return None;
            }
            if self.outcome()? {
                let result = Node::fresh(|n| live.contains_key(&n))?;
                live.remove(self.prefix.names().last()?)?;
                live.insert(result, cut.exposed.allocation);
            }
        }
        if self.transport.len() != self.delivered.len()
            || self.transport.first() != self.returned.as_ref()
        {
            return None;
        }
        for (role, &actual) in self.transport.iter().zip(&self.delivered) {
            if live.remove(role)? != actual {
                return None;
            }
        }
        live.is_empty().then_some(())
    }

    pub(in crate::verifier) fn occupied(&self) -> bool {
        self.spine.child(Node::Root).is_some()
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
                self.check_transport(true)?;
                let [[root, _], [item, _]] = owners(abi)?;
                exposed.insert(Node::Root, input(root));
                exposed.insert(step::ITEM, input(item));
            }
            [_, other] if other.interface().transfer == VirInterfaceTransfer::Copy => {
                self.check_transport(false)?;
                let [[root, perm]] = owners(abi)?;
                if self.cut.as_ref().is_some_and(|cut| {
                    cut.child.formal != input(root) || cut.owner_slots != [root, perm]
                }) {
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

    // Compare the exposed domain, not merely the projected return owner.
    // In particular a reinserted suffix has no separate ABI name, and a
    // successful descent hides a different domain than an unsuccessful one.
    pub(in crate::verifier) fn frozen_originals(
        &self,
        entry: &ResourceState,
        exit: &ResourceState,
    ) -> Option<()> {
        let exact = |state: &ResourceState, ids: BTreeSet<_>, count| {
            ids.len() == count && state.allocations.keys().copied().eq(ids)
        };
        (exact(
            entry,
            self.originals.values().copied().collect(),
            self.originals.len(),
        ) && exact(
            exit,
            self.delivered.iter().copied().collect(),
            self.delivered.len(),
        ))
        .then_some(())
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
        if self.delivered.first() != Some(&actual) {
            return None;
        }
        for (binding, role) in abi.parameters().iter().zip([Node::Root, step::ITEM]) {
            if binding.interface().transfer == VirInterfaceTransfer::Move {
                let id = self.originals.get(&role)?;
                if names.get(id)
                    != Some(&ResourceName::Input {
                        parameter: *binding.parameter_slots().first()? as usize,
                        payload_offsets: vec![],
                    })
                {
                    return None;
                }
            }
        }
        let returned = self.returned?;
        if returned == Node::Root {
            return (names.get(&actual) == Some(name)).then_some(());
        }
        if self.spine.child(Node::Root)? != returned && !self.outcome()? {
            return None;
        }
        if !matches!(actual, AbstractAllocationId::External(_))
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
        self.check_transport(true)?;
        if self.cut.is_some()
            || self.occupied() != suffix
            || self.returned != Some(Node::Root)
            || self.transport.first() != self.returned.as_ref()
        {
            return None;
        }
        let cut = Cut::recover(self.input(true)?, &[step::ITEM], &self.transport)?;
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
        self.check_forest()?;
        let mut originals = BTreeMap::from([(Node::Root, self.root)]);
        let [_, other] = abi.parameters() else {
            return None;
        };
        match (self.inverse, other.interface().transfer) {
            (true, VirInterfaceTransfer::Move) => {
                originals.insert(step::ITEM, self.original(step::ITEM)?);
            }
            (false, VirInterfaceTransfer::Copy) => (),
            _ => return None,
        }
        let mut actual = word::Prefix::new(Node::Root);
        let mut parent = self.root;
        while let Some(&token) = self.slots.get(&parent) {
            let child = id(token.provenance())?;
            let role = Node::fresh(|n| originals.contains_key(&n))?;
            if child != self.original(role)?
                || token != self.expected_token(child)?
                || !self.linked(parent, child)?
                || originals.insert(role, child).is_some()
            {
                return None;
            }
            actual.record(*actual.names().last()?, Some(role))?;
            parent = child;
        }
        if let Some(end) = self
            .state
            .allocation(parent)?
            .address_content(self.forward, self.layout.raw)
        {
            if !end.is_exact_null() {
                return None;
            }
            actual.record(*actual.names().last()?, None)?;
        }
        if !self.spine.matches(&actual)
            || originals.len() != self.state.allocations.len()
            || originals
                .values()
                .any(|n| self.state.allocation(*n).is_none())
        {
            return None;
        }
        Some(Trace {
            spine: self.spine.clone(),
            originals,
            delivered: Vec::new(),
            prefix: word::Prefix::new(Node::Root),
            transport: vec![],
            links: [self.layout.forward, self.layout.backward],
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
            if let Some(role) = trace.input_role(actual) {
                if role != self.spine.child(Node::Root)? {
                    return None;
                }
                role
            } else {
                let result = Node::fresh(|n| trace.originals.contains_key(&n))?;
                if actual != self.original(result)?
                    || trace.cut.as_ref()?.exposed.allocation != actual
                {
                    return None;
                }
                result
            }
        };
        let mut cursor = actual;
        let mut transport = vec![role];
        let mut delivered = vec![actual];
        while let Some(&token) = self.slots.get(&cursor) {
            let next = id(token.provenance())?;
            let node = trace.input_role(next)?;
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
            delivered.push(next);
            cursor = next;
        }
        if transport.len() != self.state.allocations.len()
            || transport.len() != self.slots.len() + 1
            || !trace.transport.is_empty()
            || !trace.delivered.is_empty()
        {
            return None;
        }
        trace.delivered = delivered;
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
            if write
                || Some(access) != self.layout.key
                || owner != self.original(self.spine.child(Node::Root)?)?
            {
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
        let role = trace.input_role(owner)?;
        if trace.cut.is_some() {
            let child = self.spine.child(Node::Root)?;
            let incidence = (role == Node::Root && field == self.layout.forward)
                || (role == child && field == self.layout.backward);
            if write || !incidence || !self.linked(self.root, self.original(child)?)? {
                return None;
            }
        } else if !write && field == self.layout.backward {
            let edge = self
                .spine
                .prefix()
                .names()
                .windows(2)
                .find(|w| w[1] == role)?;
            let parent = self.original(edge[0])?;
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
                Some(trace.input_role(target)?)
            };
            trace.prefix.record(role, next)?;
        }
        let input = |i: usize| Some(*abi.parameters().get(i)?.parameter_slots().first()? as usize);
        let resource =
            if owner == self.root || (self.inverse && owner == self.original(step::ITEM)?) {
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
        let [[parameter, permission]] = owners(abi)?;
        let a = arguments.get(parameter)?;
        let p = arguments.get(permission)?;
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
        // Recover the actual pre-call operands without consulting the
        // symbolic boundary, the submitted continuation or its handoff.
        let prior = Strict::bind(self.root, |owner| {
            let ptr = before
                .allocation(owner)?
                .address_content(self.forward, self.layout.raw)?;
            let target = id(ptr.provenance())?;
            (ptr == self.address(target)).then_some(target)
        })?;
        let inputs = [prior.parent, prior.child, prior.tail];
        if prior.child != child
            || trace.spine != self.spine
            || Strict::bind(Node::Root, |n| trace.spine.child(n))?
                .try_map(|n| trace.originals.get(&n).copied())?
                != prior
            || before.allocations.keys().any(|n| !inputs.contains(n))
        {
            return None;
        }
        for node in inputs {
            if !self.matches_storage(before.allocation(node)?) {
                return None;
            }
        }
        let tail = prior.tail;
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
                .allocation(tail)?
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
                    if detached && ptr.provenance() == AbstractProvenance::Known(tail) =>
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
            let mut member = self.state.allocation(result)?.clone();
            for range in [self.forward, self.backward] {
                if !member
                    .address_content(range, self.layout.raw)?
                    .is_exact_null()
                {
                    return None;
                }
                member.forget_scalar_contents(range);
            }
            // Apart from the two proved ends, an existential member has
            // only the declared shape, not facts from any particular input.
            let binder = Node::fresh(|n| trace.originals.contains_key(&n))?;
            if result != self.original(binder)?
                || member != self.prototype
                || !self.outside(&self.state, tail, true)
                || self.slots.get(&result) != Some(&token)
                || !self.outside(before, result, false)
            {
                return None;
            }
            result
        } else {
            if before.allocations != self.state.allocations
                || self.slots.get(&child) != Some(&self.expected_token(tail)?)
            {
                return None;
            }
            tail
        };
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
            owner_slots: [parameter, permission],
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
