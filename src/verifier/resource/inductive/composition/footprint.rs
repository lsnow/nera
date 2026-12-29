//! A closed forest is not a flat bag. Preserve the generation of each
//! attachment, including edges whose two allocations did not move.
use super::*;
use crate::verifier::resource::algebra::{self, Carrier, Failure, Owner, ResourceFootprint, Seal};

impl ResourceState {
    pub(in crate::verifier::resource) fn forest_footprint(
        &self,
        out: &mut ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        let nodes = &self.predicates.compositions;
        if nodes.is_empty() {
            return Ok(());
        }
        factory::check_packed(self, b).map_err(|e| {
            if e == E::Budget {
                Failure::Budget
            } else {
                Failure::Generation
            }
        })?;
        self.forest_rows(out, b)
    }

    /// Compare two audited forests. The carrier ledger checks the placement
    /// of each original; this checks the data it hides, including empty slots
    /// and untouched descendants *inside* a participating subproduct.
    pub(in crate::verifier::resource) fn closed_frame(
        &self,
        after: &Self,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        let old = &self.predicates.compositions;
        algebra::charge(b, old.len())?;
        for n in old.values() {
            algebra::charge(b, n.children.len())?;
        }
        self.check_rebinding(after)
    }

    // Compare dependencies in the two actual, audited forests. A parent
    // stamp can change while the incoming (parent original, field) does not.
    pub(super) fn check_rebinding(&self, after: &Self) -> Result<(), Failure> {
        let old = &self.predicates.compositions;
        let new = &after.predicates.compositions;
        let by_stamp = |nodes: &BTreeMap<PredicateHolder, Node>| {
            nodes
                .iter()
                .map(|(&h, n)| (n.id, h))
                .collect::<BTreeMap<_, _>>()
        };
        let prior = by_stamp(old);
        let current = by_stamp(new);
        if !old.keys().eq(new.keys()) || prior.len() != old.len() || current.len() != new.len() {
            return Err(Failure::Generation);
        }
        let mut renewed = 0;
        for (holder, before) in old {
            let next = &new[holder];
            if before.allocation != next.allocation
                || before.permission != next.permission
                || before.pointer != next.pointer
                || before.declaration != next.declaration
                || before
                    .children
                    .iter()
                    .map(|e| e.field)
                    .ne(next.children.iter().map(|e| e.field))
            {
                return Err(Failure::Generation);
            }
            // Presence of the physical slot and a structural edge must agree
            // in both products. A vacant slot has neither, never just one.
            for (node, forest) in [(before, old), (next, new)] {
                for edge in &node.children {
                    match (edge.target, edge.slot) {
                        (None, None) => (),
                        (Some((child, stamp)), Some(slot)) => {
                            let c = forest.get(&child).ok_or(Failure::Generation)?;
                            if c.id != stamp
                                || !c.attached
                                || c.parent != Some((node.id, edge.field))
                                || c.attachment(node.id, edge.field) != slot
                            {
                                return Err(Failure::Generation);
                            }
                        }
                        _ => return Err(Failure::Generation),
                    }
                }
            }
            let incoming = |n: &Node, by_stamp: &BTreeMap<InductiveInstanceId, PredicateHolder>| {
                n.parent
                    .map(|(stamp, field)| {
                        by_stamp
                            .get(&stamp)
                            .copied()
                            .map(|h| (h, field))
                            .ok_or(Failure::Generation)
                    })
                    .transpose()
            };
            let child = |e: &Edge| e.target.map(|(h, _)| h);
            let edited = incoming(before, &prior)? != incoming(next, &current)?
                || before
                    .children
                    .iter()
                    .map(child)
                    .ne(next.children.iter().map(child));
            if edited != (before.id != next.id) {
                return Err(Failure::Generation);
            }
            if edited {
                if !(self.next_predicate_scope..after.next_predicate_scope).contains(&next.id.0) {
                    return Err(Failure::Generation);
                }
                renewed += 1;
                continue;
            }
            if self.allocation(before.allocation) != after.allocation(next.allocation) {
                return Err(Failure::Frame(before.allocation));
            }
            let mut expected = before.clone();
            // A direct child can be reauthenticated by a renewed parent.
            // Its own stamp, descendants and stored parent address do not move.
            if let (Some((_, field)), Some((parent, _))) = (before.parent, next.parent) {
                expected.parent = Some((parent, field));
            }
            if before.binding.is_some() && next.storage.is_some() {
                expected.binding = None;
                expected.storage = next.storage;
                expected.descent = Default::default();
            }
            if expected != *next {
                return Err(Failure::Generation);
            }
        }
        if self.next_predicate_scope.checked_add(renewed) != Some(after.next_predicate_scope) {
            return Err(Failure::Generation);
        }
        Ok(())
    }

    pub(in crate::verifier) fn delivery_occupancy(
        &self,
        pointer: VirValueId,
        field: u32,
    ) -> Option<bool> {
        let root = self
            .predicates
            .compositions
            .get(&PredicateHolder(pointer.get()))?;
        if !root.whole_root() || root.binding?.pointer != pointer {
            return None;
        }
        let mut edges = root.children.iter().filter(|e| e.field == field);
        let occupied = edges.next()?.target.is_some();
        edges.next().is_none().then_some(occupied)
    }

    // The transfer checked the packed forest. Reconstruct its ordered input
    // domain independently of any reported member list or group boundary.
    pub(in crate::verifier::resource::inductive) fn forest_originals(
        &self,
        binding: PredicateBinding,
    ) -> Option<Vec<(AbstractPointer, AbstractPermission)>> {
        let nodes = &self.predicates.compositions;
        let holder = PredicateHolder(binding.pointer.get());
        let root = nodes.get(&holder)?;
        if root.binding != Some(binding) || !root.whole_root() {
            return None;
        }
        let mut seen = BTreeSet::new();
        let mut stack = vec![root];
        let mut out = Vec::new();
        while let Some(node) = stack.pop() {
            if !seen.insert(node.id) || node.id.0 >= self.next_predicate_scope {
                return None;
            }
            out.push((node.pointer, node.permission));
            for edge in node.children.iter().rev() {
                match (edge.target, edge.slot) {
                    (None, None) => (),
                    (Some((child, stamp)), Some(slot)) => {
                        let c = nodes.get(&child)?;
                        if c.id != stamp
                            || !c.attached
                            || c.parent != Some((node.id, edge.field))
                            || c.attachment(node.id, edge.field) != slot
                        {
                            return None;
                        }
                        stack.push(c);
                    }
                    _ => return None,
                }
            }
        }
        Some(out)
    }

    /// Project a forest already checked at this exact application boundary.
    /// Not a replacement for `check_packed` on a proposed or edited state.
    pub(in crate::verifier::resource) fn forest_rows(
        &self,
        out: &mut ResourceFootprint,
        b: &mut LogicBudget,
    ) -> Result<(), Failure> {
        let nodes = &self.predicates.compositions;
        algebra::charge(b, nodes.len())?;
        let parents = nodes
            .values()
            .map(|n| (n.id, n.allocation))
            .collect::<BTreeMap<_, _>>();
        for (&holder, n) in nodes {
            let carrier = match (n.parent, n.storage, n.binding) {
                (Some((generation, field)), None, _) => Carrier::Attached {
                    parent: *parents.get(&generation).ok_or(Failure::Generation)?,
                    generation,
                    field,
                },
                (None, Some((storage, key)), None) => Carrier::Stored(storage, key),
                (None, None, Some(binding)) => Carrier::Direct(binding),
                _ => return Err(Failure::Unsupported),
            };
            let AbstractByteRange::Exact(bytes) = n.permission.range() else {
                return Err(Failure::Range(n.allocation));
            };
            out.insert(
                n.allocation,
                Owner {
                    element: n.pointer.memory_access().ok_or(Failure::Storage)?,
                    bytes,
                    carrier,
                    seal: Seal::Recursive {
                        holder,
                        module: n.declaration.module,
                        predicate: n.declaration.declaration,
                        generation: n.id,
                    },
                    groups: BTreeMap::new(),
                },
            )?;
        }
        Ok(())
    }
}
