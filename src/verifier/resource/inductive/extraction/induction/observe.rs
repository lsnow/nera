//! Evidence sampled from the actual CFG transfer, not the symbolic walker.
//! This is private comparison data; it cannot install a heap or an IH.
use super::*;
use crate::verifier::{PathCondition, summary::audit::ResourceSubstitution};
use step::Node;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Trace {
    // Nonempty direct suffix, then (only for selection on that suffix)
    // whether its own successor is nonempty. None is not a false test.
    occupied: bool,
    // Inverse step only: follow the exported allocation's actual reserved
    // tokens, independently of the symbolic transport and of link order.
    pub(in crate::verifier::resource::inductive::extraction) joined: Vec<Node>,
    links: [VirFieldId; 2],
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
    pub(in crate::verifier) fn selection(&self, case: Case) -> bool {
        let returned = match &self.cut {
            Some(c) if c.detached => Node::Selected,
            Some(_) => Node::Root,
            None if self.next == Some(true) => Node::Child,
            None => Node::Root,
        };
        self.joined.is_empty()
            && self.next.is_some() == self.occupied
            && case.enabled(self.occupied, self.next.unwrap_or(false))
            && self.cut.as_ref().map(|c| c.detached) == case.child_result()
            && self.returned == Some(returned)
    }

    pub(in crate::verifier) fn detached(&self) -> Option<bool> {
        Some(self.returned? != Node::Root)
    }
    pub(in crate::verifier) fn placement(
        &self,
        suffix: bool,
    ) -> Option<crate::predicate_logic::delivery::word::Cut> {
        use crate::predicate_logic::delivery::word::{Cut, Side};
        if self.cut.is_some()
            || self.next.is_some()
            || self.occupied != suffix
            || self.returned != Some(Node::Root)
            || self.joined.first() != self.returned.as_ref()
        {
            return None;
        }
        let mut spine = vec![Node::Root];
        if suffix {
            spine.push(Node::Rest);
        }
        let cut = Cut::recover(&spine, &[Node::Child], &self.joined)?;
        let expected = step::Boundary::insertion(suffix, cut)?;
        let [forward, backward] = self.links;
        let mut remaining = expected.after;
        remaining.retain(|cell, value| expected.before.get(cell) != Some(value));
        let mut stores = self.stores.iter();
        for &((write, owner, field), _) in &self.accesses {
            if !write {
                if owner != Node::Root || field != forward {
                    return None;
                }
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
        (stores.next().is_none() && remaining.is_empty()).then_some(cut)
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
            joined: vec![],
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
        if self.case.is_none() {
            let mut cursor = actual;
            trace.joined.push(role);
            while let Some(&token) = self.slots.get(&cursor) {
                let next = id(token.provenance())?;
                let node = if next == self.member {
                    Node::Child
                } else if next == REST {
                    Node::Rest
                } else {
                    return None;
                };
                if trace.joined.contains(&node)
                    || token != self.expected_token(next)?
                    || !self.linked(cursor, next)?
                {
                    return None;
                }
                trace.joined.push(node);
                cursor = next;
            }
            if trace.joined.len() != self.state.allocations.len()
                || trace.joined.len() != self.slots.len() + 1
            {
                return None;
            }
        }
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
        let input = |i: usize| Some(*abi.parameters().get(i)?.parameter_slots().first()? as usize);
        let resource = if owner == self.root || (self.case.is_none() && owner == self.member) {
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
        let exposed = if detached {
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
