//! Physical interpretation of a separated frontier. Input slots come only
//! from the constructor premise. At return, read the real cells and slots;
//! neither projection may repair the other. In particular an ABI envelope
//! need not be an in-memory edge.
use super::*;
use crate::predicate_logic::delivery::word::Side;
use step::{Node, Slot};
mod opening;
#[cfg(test)]
pub(super) mod tests;

impl Path {
    pub(super) fn original(&self, node: Node) -> Option<AbstractAllocationId> {
        self.bindings.get(&node).copied()
    }

    pub(super) fn range(&self, side: Side) -> ByteRange {
        match side {
            Side::Previous => self.backward,
            Side::Next => self.forward,
        }
    }

    // The Step supplies the same storage obligations for every operand,
    // not the root's observed field values. Check these before a name can
    // disappear behind the IH. Revisions and field facts stay object-local.
    pub(super) fn matches_storage(&self, object: &AbstractAllocation) -> bool {
        let shape = &self.prototype;
        object.region() == shape.region()
            && object.size_bytes() == shape.size_bytes()
            && object.alignment() == shape.alignment()
            && object.liveness() == LivenessState::Live
            && object.ownership() == OwnershipState::Owned
            && object.initialization() == shape.initialization()
            && object.valid_value_bytes() == shape.valid_value_bytes()
            && object.object_state() == shape.object_state()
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

    pub(super) fn expose(
        &mut self,
        unit: &ResolvedVirUnit<'_>,
        questions: &step::Questions,
        root: AbstractPermission,
        budget: &mut LogicBudget,
    ) -> Option<()> {
        let [decl] = unit.as_unit().specs.predicates() else {
            return None;
        };
        let Some(crate::PredicateBody::Inductive(definition)) = &decl.representation else {
            return None;
        };
        let opening = opening::Opening::derive(
            unit.runtime().memory,
            definition,
            self.layout,
            questions,
            self.inverse,
            budget,
        )?;
        if opening.spine != self.spine
            || self.original(Node::Root)? != self.root
            || self.bindings.values().collect::<BTreeSet<_>>().len() != self.bindings.len()
            || opening.slots != self.boundary.input
            || opening.cells != self.boundary.before
            || self.expected_token(self.root)? != root
            || !self.slots.is_empty()
        {
            return None;
        }
        // The prototype is a storage shape, never an observation about
        // another node. Do not propagate payload or link facts by cloning.
        self.prototype.clear_scalar_contents();
        // Each attached input denotes one additional *formal* separated
        // operand. A preexisting physical input must not be reintroduced.
        for (&parent, &slot) in &opening.slots {
            let Slot::Attached(child) = slot else {
                continue;
            };
            let (from, to) = (self.original(parent)?, self.original(child)?);
            if from == to || !opening.slots.contains_key(&child) {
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
        if opening.slots.len() != self.state.allocations.len()
            || opening.slots.keys().any(|&n| {
                self.original(n)
                    .and_then(|id| self.state.allocation(id))
                    .is_none()
            })
        {
            return None;
        }
        for (&(node, side), &value) in &opening.cells {
            let pointer = match value {
                Some(n) => self.address(self.original(n)?),
                None => AbstractPointer::null(),
            };
            let id = self.original(node)?;
            let bytes = self.range(side);
            let allocation = self.state.allocation_mut(id)?;
            allocation.record_address_content(bytes, self.layout.raw, pointer);
            if allocation.address_content(bytes, self.layout.raw) != Some(pointer) {
                return None;
            }
        }
        // Retain the substitution of the evaluated Step applications, not
        // the proposed route's names. This is not another owner ledger.
        self.direct = match Strict::bind(Node::Root, |n| opening.spine.child(n)) {
            Some(binding) => Some(binding.try_map(|n| self.original(n))?),
            None => None,
        };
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
                .find(|&n| self.original(n) == Some(allocation))
        };
        let owner = role(at(pointer)?)?;
        if self.permission(permission)? != self.expected_token(self.original(owner)?)? {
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
        self.check_forest()?;
        let [address, permission] = values else {
            return None;
        };
        let AbstractValue::Pointer(actual) = *self.state.value(*address)? else {
            return None;
        };
        let mut cursor = self.boundary.result?;
        let result = self.original(cursor)?;
        if id(actual.provenance())? != result
            || actual.offset_bytes() != U64Interval::exact(0)
            || self.permission(*permission)? != self.expected_token(result)?
        {
            return None;
        }
        let mut hidden = BTreeSet::new();
        while let Slot::Attached(child) = *self.boundary.output.get(&cursor)? {
            let node = self.original(child)?;
            if node == result
                || !hidden.insert(node)
                || self.slots.get(&self.original(cursor)?) != Some(&self.expected_token(node)?)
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
                .allocation(self.original(node)?)?
                .address_content(self.range(side), self.layout.raw)?;
            let holds = match target {
                None => actual.is_exact_null(),
                Some(n) => {
                    let required = self.address(self.original(n)?);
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
