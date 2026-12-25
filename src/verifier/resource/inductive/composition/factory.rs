//! Closed, multi-position constructors across a zero-input call. Fresh names
//! follow constructor preorder, not allocation order or callee SSA numbers.
use super::*;
use crate::VirPredicateId;
use crate::verifier::summary::{LinkTarget, RawLink, ResourceName};
#[cfg(test)]
mod tests;
pub(in crate::verifier) use super::base::Base;
type Id = AbstractAllocationId;
type Result<T> = std::result::Result<T, E>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Group {
    nodes: Vec<(PredicateHolder, Node)>,
    links: Vec<RawLink>,
    // For a product, actual ABI payload key and preorder index of each
    // independent root. The result buffer is not a Fresh allocation.
    pub(in crate::verifier) pair: Option<[(usize, ResourcePayloadKey); 2]>,
}

impl Node {
    pub(super) fn accepts_open(
        &self,
        state: &ResourceState,
        arguments: &[VirValueId],
    ) -> Result<bool> {
        if self.frozen.is_none() {
            return Ok(self.arguments == arguments);
        }
        // The caller supplies actual coordinates; no callee SSA survives.
        let mut local = self.clone();
        local.frozen = None;
        local.arguments = arguments.to_vec();
        self.matches_actuals(state, &local.parameters(state)?)
    }
}

pub(in crate::verifier) fn check_frame(state: &ResourceState) -> Result<()> {
    if !state.loans().is_empty() {
        return Err(E::OpenBoundary);
    }
    check_packed(state, &mut LogicBudget::default())
}

pub(super) fn check_packed(state: &ResourceState, budget: &mut LogicBudget) -> Result<()> {
    audit(state, budget)?;
    // A caller may have finished shared observations before reassembly.
    // Keep their historical records; no outstanding authority may cross.
    if !state.loan_precision_losses.is_empty()
        || state
            .loans()
            .values()
            .any(|loan| loan.activity() != LoanActivity::Ended || !loan.authorities().is_empty())
        || state.predicates.inductive.values().any(|i| !i.folded)
        || state
            .predicates
            .compositions
            .values()
            .any(|n| !n.attached && !n.whole_root())
    {
        return Err(E::OpenBoundary);
    }
    Ok(())
}

// The substitution may only add fresh storage. Comparing a second valid
// forest in isolation would not detect deletion of a whole unrelated root.
pub(in crate::verifier) fn preserves_frame(
    before: &ResourceState,
    mapped: &ResourceState,
    resources: &[(Id, u64)],
) -> bool {
    before.predicates == mapped.predicates
        && before.next_predicate_scope == mapped.next_predicate_scope
        && before.allocations.len() + resources.len() == mapped.allocations.len()
        && resources
            .iter()
            .all(|(id, _)| !before.allocations.contains_key(id))
        && before
            .allocations
            .iter()
            .all(|(id, a)| mapped.allocation(*id) == Some(a))
        && before
            .values
            .iter()
            .all(|(id, v)| mapped.value(*id) == Some(v))
}

impl Group {
    pub(in crate::verifier) fn predicate(&self) -> VirPredicateId {
        self.nodes[0].1.declaration.declaration
    }
    pub(in crate::verifier) fn allocations(&self) -> impl Iterator<Item = Id> + '_ {
        self.nodes.iter().map(|(_, n)| n.allocation)
    }
    pub(in crate::verifier) fn covers(&self, links: &[RawLink]) -> bool {
        let mut actual = links.to_vec();
        actual.sort_unstable();
        !actual.is_empty() && actual == self.links
    }
    pub(in crate::verifier) fn export(
        state: &ResourceState,
        predicate: VirPredicateId,
        values: &[VirValueId],
    ) -> Result<(Self, ResourceState)> {
        if !state.predicates.inductive.is_empty() {
            return Err(BAD);
        }
        check_frame(state)?;
        let ledger = &state.predicates.compositions;
        let mut roots = ledger
            .iter()
            .filter(|(_, n)| n.parent.is_none())
            .collect::<Vec<_>>();
        roots.sort_by_key(|(_, n)| n.storage);
        let mut view = state.clone();
        let mut pair = vec![];
        if roots
            .iter()
            .any(|(_, n)| n.declaration.declaration != predicate)
        {
            return Err(BAD);
        }
        match (values, roots.as_slice()) {
            (&[pointer, permission], [(_, root)])
                if root.binding
                    == Some(PredicateBinding {
                        pointer,
                        permission,
                    })
                    && ledger.len() == state.allocations().len() =>
            {
                *view.value_mut(permission).ok_or(BAD)? =
                    AbstractValue::Permission(root.permission);
            }
            (&[permission], [_, _]) => {
                let Some(AbstractValue::Permission(p)) = state.value(permission) else {
                    return Err(BAD);
                };
                let buffer = Id::External(0);
                if p.provenance() != AbstractProvenance::Known(buffer)
                    || p.availability() != PermissionAvailability::Available
                    || p.free_capability() != FreeCapability::No
                    || state
                        .allocations()
                        .keys()
                        .filter(|id| !matches!(id, Id::VirLocalStorageSite(_)))
                        .count()
                        != ledger.len() + 1
                {
                    return Err(BAD);
                }
                for (_, root) in &roots {
                    let (id, key) = root.storage.ok_or(BAD)?;
                    if id != buffer {
                        return Err(BAD);
                    }
                    view.allocation_mut(id)
                        .ok_or(BAD)?
                        .set_resource_payload(
                            key,
                            MovePathState::available(TypedResourcePayload::new(
                                root.pointer,
                                root.permission,
                            )),
                        )
                        .map_err(|_| BAD)?;
                }
            }
            _ => return Err(BAD),
        }
        let mut nodes = vec![];
        let mut names = BTreeMap::new();
        let mut todo = roots.iter().rev().map(|(h, _)| **h).collect::<Vec<_>>();
        while let Some(h) = todo.pop() {
            let mut n = ledger.get(&h).ok_or(BAD)?.clone();
            if !matches!(n.allocation, Id::VirAllocationSite(_))
                || n.frozen.is_some() != n.storage.is_some()
                || n.binding.is_none() != n.storage.is_some()
                || n.descent != Default::default()
                || names.insert(n.allocation, nodes.len()).is_some()
            {
                return Err(BAD);
            }
            let args = n
                .parameters(state)?
                .into_iter()
                .map(|v| match v {
                    BranchValue::Address { value, .. } => Ok(value),
                    _ => Err(BAD),
                })
                .collect::<Result<Vec<_>>>()?;
            if args.first() != Some(&n.pointer)
                || n.parent.is_none() && args.iter().skip(1).any(|p| !p.is_exact_null())
            {
                return Err(BAD);
            }
            if let Some((_, key)) = n.storage {
                pair.push((nodes.len(), key));
            }
            n.arguments.clear();
            n.frozen = Some(args);
            todo.extend(
                n.children
                    .iter()
                    .rev()
                    .filter_map(|e| e.target.map(|(h, _)| h)),
            );
            nodes.push((h, n));
        }
        if nodes.len() != ledger.len() {
            return Err(BAD);
        }
        // A public RawLink alone loses the pointer domain. Require the exact
        // stored pointer for every captured field before freezing it.
        let mut links = vec![];
        for (index, (_, n)) in nodes.iter().enumerate() {
            for (range, access, p) in state
                .allocation(n.allocation)
                .ok_or(BAD)?
                .raw_observations(&n.memory)
            {
                let target = if p.is_exact_null() {
                    LinkTarget::Null
                } else {
                    let AbstractProvenance::Known(id) = p.provenance() else {
                        return Err(BAD);
                    };
                    let i = *names.get(&id).ok_or(BAD)?;
                    if p != nodes[i].1.pointer {
                        return Err(BAD);
                    }
                    LinkTarget::Base(ResourceName::Fresh(i))
                };
                links.push(RawLink {
                    source: ResourceName::Fresh(index),
                    range,
                    access,
                    target,
                });
            }
        }
        links.sort_unstable();
        view.predicates.compositions.clear();
        let pair = if pair.is_empty() {
            None
        } else {
            Some(pair.try_into().map_err(|_| BAD)?)
        };
        if !view.local_responsibilities_empty() || links.is_empty() {
            return Err(BAD);
        }
        Ok((Self { nodes, links, pair }, view))
    }

    pub(in crate::verifier) fn import(
        &self,
        state: &ResourceState,
        resources: &[(Id, u64)],
        results: &[VirValue],
        site: u64,
    ) -> Result<ResourceState> {
        let result = match (self.pair, results) {
            (None, [pointer, permission]) => Some(PredicateBinding {
                pointer: pointer.id,
                permission: permission.id,
            }),
            (Some(_), [_]) => None,
            _ => return Err(BAD),
        };
        let buffer = if result.is_none() {
            let Some(AbstractValue::Permission(q)) = state.value(results[0].id) else {
                return Err(BAD);
            };
            let AbstractProvenance::Known(id @ Id::VirLocalStorageSite(_)) = q.provenance() else {
                return Err(BAD);
            };
            if q.availability() != PermissionAvailability::Available
                || q.free_capability() != FreeCapability::No
            {
                return Err(BAD);
            }
            Some(id)
        } else {
            None
        };
        check_frame(state)?;
        if self.nodes.is_empty()
            || resources.len() != self.nodes.len()
            || state.predicates.len() + resources.len() > MAX_PREDICATE_INSTANCES
        {
            return Err(BAD);
        }
        // Recheck preorder independently of physical site numbering. In
        // particular every slot must name exactly one later record.
        let mut todo = vec![];
        if let Some([(0, a), (second, b)]) = self.pair {
            if a >= b || second == 0 {
                return Err(BAD);
            }
            let (h, n) = self.nodes.get(second).ok_or(BAD)?;
            todo.push((*h, n.id));
        } else if self.pair.is_some() {
            return Err(BAD);
        }
        todo.push((self.nodes[0].0, self.nodes[0].1.id));
        for (h, n) in &self.nodes {
            if todo.pop() != Some((*h, n.id)) {
                return Err(BAD);
            }
            todo.extend(n.children.iter().rev().filter_map(|e| e.target));
        }
        if !todo.is_empty() {
            return Err(BAD);
        }
        let mut next = state.clone();
        let mut names = BTreeMap::new();
        let mut holders = BTreeMap::new();
        let mut instances = BTreeMap::new();
        let root = result.map(|r| PredicateHolder(r.pointer.get()));
        if root.is_some_and(|h| state.predicates.contains(&h)) {
            return Err(E::HolderOccupied);
        }
        // Hidden holders are fresh private coordinates. A real detach will
        // replace one with the caller's verified direct field-load SSA.
        let mut vacant = (0..=u32::MAX)
            .rev()
            .map(PredicateHolder)
            .filter(|h| Some(*h) != root && !state.predicates.contains(h));
        for (i, (h, n)) in self.nodes.iter().enumerate().rev() {
            let (id, size) = resources[i];
            let key = if let Some(h) = root.filter(|_| i == 0) {
                h
            } else {
                vacant.next().ok_or(BAD)?
            };
            let slot = self
                .pair
                .and_then(|slots| slots.into_iter().find(|(index, _)| *index == i))
                .map(|(_, k)| (Id::External(0), k));
            let nested = i != 0 && slot.is_none();
            if id
                != (Id::SummaryInstance {
                    call_site: site,
                    resource: u32::try_from(i).map_err(|_| BAD)?,
                })
                || size != state.allocation(id).ok_or(BAD)?.size_bytes()
                || !matches!(n.allocation, Id::VirAllocationSite(_))
                || n.pointer.provenance() != AbstractProvenance::Known(n.allocation)
                || n.permission.provenance() != n.pointer.provenance()
                || n.attached != nested
                || n.parent.is_some() != nested
                || n.storage != slot
                || n.binding.is_none() != slot.is_some()
                || n.descent != Default::default()
                || names.insert(n.allocation, id).is_some()
                || holders.insert(*h, (key, i)).is_some()
                || instances
                    .insert(n.id, next.fresh_inductive_id().map_err(E::from)?)
                    .is_some()
            {
                return Err(BAD);
            }
        }
        let rename = |p: &mut AbstractPointer| -> Result<()> {
            if !p.is_exact_null() {
                let AbstractProvenance::Known(old) = p.provenance() else {
                    return Err(BAD);
                };
                if p.offset_bytes().exact_value() != Some(0) {
                    return Err(BAD);
                }
                p.provenance = AbstractProvenance::Known(*names.get(&old).ok_or(BAD)?);
            }
            Ok(())
        };
        for (h, original) in &self.nodes {
            let mut n = original.clone();
            n.id = instances[&n.id];
            n.allocation = names[&n.allocation];
            n.binding = None;
            rename(&mut n.pointer)?;
            n.permission.provenance = n.pointer.provenance();
            for p in n.frozen.as_mut().ok_or(BAD)? {
                rename(p)?;
            }
            if let Some((parent, _)) = &mut n.parent {
                *parent = *instances.get(parent).ok_or(BAD)?;
            }
            for e in &mut n.children {
                if let Some((child, id)) = e.target {
                    let &(key, index) = holders.get(&child).ok_or(BAD)?;
                    let target = &self.nodes[index].1;
                    if id != target.id
                        || id >= original.id
                        || e.slot != Some(target.attachment(original.id, e.field))
                    {
                        return Err(BAD);
                    }
                    let slot = e.slot.as_mut().ok_or(BAD)?;
                    slot.parent = n.id;
                    slot.child = instances[&id];
                    slot.source = None;
                    slot.permission.provenance =
                        AbstractProvenance::Known(names[&target.allocation]);
                    e.target = Some((key, slot.child));
                }
            }
            if n.parent.is_none() {
                if n.frozen
                    .as_ref()
                    .ok_or(BAD)?
                    .iter()
                    .skip(1)
                    .any(|p| !p.is_exact_null())
                {
                    return Err(BAD);
                }
                let consumed = n
                    .permission
                    .with_availability(PermissionAvailability::Consumed);
                if let Some(binding) = result {
                    if state.value(binding.pointer) != Some(&AbstractValue::Pointer(n.pointer))
                        || state.value(binding.permission)
                            != Some(&AbstractValue::Permission(n.permission))
                    {
                        return Err(BAD);
                    }
                    n.binding = Some(binding);
                    *next.value_mut(binding.permission).ok_or(BAD)? =
                        AbstractValue::Permission(consumed);
                } else {
                    let id = buffer.ok_or(BAD)?;
                    let (_, key) = n.storage.ok_or(BAD)?;
                    let a = next.allocation_mut(id).ok_or(BAD)?;
                    if a.resource_payload(key)
                        != MovePathState::available(TypedResourcePayload::new(
                            n.pointer,
                            n.permission,
                        ))
                    {
                        return Err(BAD);
                    }
                    a.set_resource_payload(
                        key,
                        MovePathState::available(TypedResourcePayload::new(n.pointer, consumed)),
                    )
                    .map_err(|_| BAD)?;
                    n.storage = Some((id, key));
                }
            }
            if next
                .predicates
                .compositions
                .insert(holders[h].0, n)
                .is_some()
            {
                return Err(BAD);
            }
        }
        for link in &self.links {
            let ResourceName::Fresh(source) = link.source else {
                return Err(BAD);
            };
            let a = next
                .allocation_mut(resources.get(source).ok_or(BAD)?.0)
                .ok_or(BAD)?;
            let actual = a.address_content(link.range, link.access).ok_or(BAD)?;
            match link.target {
                LinkTarget::Null if actual.is_exact_null() => {}
                LinkTarget::Base(ResourceName::Fresh(target)) => {
                    let mut p = self.nodes.get(target).ok_or(BAD)?.1.pointer;
                    rename(&mut p)?;
                    let raw = AbstractPointer::new(
                        p.provenance(),
                        U64Interval::exact(0),
                        GuaranteedAlignment::one(),
                    )
                    .with_domain(crate::VirPointerDomain::Unknown);
                    if actual != raw && actual != p {
                        return Err(BAD);
                    }
                    a.record_address_content(link.range, link.access, p);
                    if a.address_content(link.range, link.access) != Some(p) {
                        return Err(BAD);
                    }
                }
                _ => return Err(BAD),
            }
        }
        check_frame(&next)?;
        Ok(next)
    }
}
