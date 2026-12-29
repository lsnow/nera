//! Physical interpretation of a separated frontier. Input slots come only
//! from the constructor premise. At return, read the real cells and slots;
//! neither projection may repair the other. In particular an ABI envelope
//! need not be an in-memory edge.
use super::*;
use crate::predicate_logic::delivery::word::Side;
use step::{Node, Slot};
#[cfg(test)]
pub(super) mod tests;

impl Path {
    fn original(&self, node: Node) -> AbstractAllocationId {
        match node {
            Node::Root => self.root,
            Node::Child => self.member,
            Node::Rest => REST,
            Node::Selected => SELECTED,
        }
    }

    fn range(&self, side: Side) -> ByteRange {
        match side {
            Side::Previous => self.backward,
            Side::Next => self.forward,
        }
    }

    // Comparison pattern only, never a source of authority.
    pub(super) fn expected_token(&self, node: AbstractAllocationId) -> Option<AbstractPermission> {
        let allocation = self.state.allocation(node)?;
        if allocation.size_bytes() != self.prototype.size_bytes()
            || allocation.liveness() != LivenessState::Live
            || allocation.ownership() != OwnershipState::Owned
        {
            return None;
        }
        Some(AbstractPermission::new(
            AbstractProvenance::Known(node),
            crate::AbstractByteRange::Exact(ByteRange::new(0, allocation.size_bytes()).ok()?),
            AccessPermission::Write,
            FreeCapability::Yes,
        ))
    }

    pub(super) fn expose(&mut self, root: AbstractPermission) -> Option<()> {
        if self.expected_token(self.root)? != root || !self.slots.is_empty() {
            return None;
        }
        // Each attached input denotes one additional *formal* separated
        // operand. A preexisting physical input must not be reintroduced.
        for (&parent, &slot) in &self.boundary.input {
            let Slot::Attached(child) = slot else {
                continue;
            };
            let (from, to) = (self.original(parent), self.original(child));
            if from == to || !self.boundary.input.contains_key(&child) {
                return None;
            }
            self.state
                .define_allocation(to, self.prototype.clone())
                .ok()?;
            let token = AbstractPermission::new(
                AbstractProvenance::Known(to),
                root.range(),
                root.access(),
                root.free_capability(),
            );
            if self.slots.insert(from, token).is_some() {
                return None;
            }
        }
        if self.boundary.input.len() != self.state.allocations.len()
            || self
                .boundary
                .input
                .keys()
                .any(|&n| self.state.allocation(self.original(n)).is_none())
        {
            return None;
        }
        for (&(node, side), &value) in &self.boundary.before {
            let pointer =
                value.map_or_else(AbstractPointer::null, |n| self.address(self.original(n)));
            let id = self.original(node);
            let bytes = self.range(side);
            let allocation = self.state.allocation_mut(id)?;
            allocation.record_address_content(bytes, self.layout.raw, pointer);
            if allocation.address_content(bytes, self.layout.raw) != Some(pointer) {
                return None;
            }
        }
        Some(())
    }

    // Independent of the symbolic Frame: read the real permission and value
    // just before this write. Ordinary VIR transfer still checks the access.
    pub(in crate::verifier) fn observe_store(
        &self,
        block: VirBlockId,
        index: usize,
        op: &I,
    ) -> Option<Store> {
        let I::Write {
            pointer,
            permission,
            value,
            ..
        } = *op
        else {
            return None;
        };
        let at = |id| match *self.state.value(id)? {
            AbstractValue::Pointer(p) => Some(p),
            _ => None,
        };
        let role = |p: AbstractPointer| {
            let allocation = id(p.provenance())?;
            self.boundary
                .input
                .keys()
                .copied()
                .find(|&n| self.original(n) == allocation)
        };
        let owner = role(at(pointer)?)?;
        if self.permission(permission)? != self.expected_token(self.original(owner))? {
            return None;
        }
        let address = match at(value)? {
            p if p.is_exact_null() => None,
            p if p.offset_bytes().exact_value() == Some(0) => Some(role(p)?),
            _ => return None,
        };
        Some(Store {
            block,
            index,
            owner,
            address,
        })
    }

    pub fn export(&self, values: &[VirValueId]) -> Option<BTreeSet<AbstractAllocationId>> {
        let [address, permission] = values else {
            return None;
        };
        let AbstractValue::Pointer(actual) = *self.state.value(*address)? else {
            return None;
        };
        let result = self.original(self.boundary.result);
        if id(actual.provenance())? != result
            || actual.offset_bytes() != U64Interval::exact(0)
            || self.permission(*permission)? != self.expected_token(result)?
        {
            return None;
        }
        let mut hidden = BTreeSet::new();
        let mut cursor = self.boundary.result;
        while let Slot::Attached(child) = *self.boundary.output.get(&cursor)? {
            let node = self.original(child);
            if node == result
                || !hidden.insert(node)
                || self.slots.get(&self.original(cursor)) != Some(&self.expected_token(node)?)
            {
                return None;
            }
            cursor = child;
        }
        if hidden.len() != self.slots.len()
            || hidden.len() + 1 != self.state.allocations.len()
            || self.boundary.output.len() != self.state.allocations.len()
        {
            return None;
        }
        // Absence from the product means an opaque endpoint, never null.
        for (&(node, side), &target) in &self.boundary.after {
            let actual = self
                .state
                .allocation(self.original(node))?
                .address_content(self.range(side), self.layout.raw)?;
            let holds = match target {
                None => actual.is_exact_null(),
                Some(n) => {
                    let required = self.address(self.original(n));
                    match side {
                        Side::Next => actual == required,
                        Side::Previous => current_address_equality(&self.state, actual, required)?,
                    }
                }
            };
            if !holds {
                return None;
            }
        }
        Some(hidden)
    }
}
