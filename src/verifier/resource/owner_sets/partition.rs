//! One map, keyed by the original Allocate site. The owner is either loose or
//! assigned to exactly one set. Neither a raw link nor its removal edits it.
use super::*;
use Place::Independent;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Owner {
    element: VirMemoryAccess,
    claim: Claim,
    place: Place,
    dropping: bool,
}

#[derive(Clone, Default, Debug, PartialEq, Eq)]
pub(super) struct Partition {
    live: BTreeMap<Id, Owner>,
    types: BTreeMap<u32, VirMemoryAccess>,
}

impl Owner {
    fn verify(
        &self,
        state: &ResourceState,
        memory: &VirMemorySchema,
        site: VirLocation,
        id: Id,
    ) -> Result<(), E> {
        let got = whole::check_head_owner(state, memory, self.element, self.claim.binding)
            .map_err(|e| E::Owner(site, id, e))?;
        if got != id {
            return Err(E::Binding(site, id));
        }
        Ok(())
    }
}

impl Partition {
    pub(super) fn type_count(&self) -> usize {
        self.types.len()
    }
    pub(super) fn rows(&self) -> impl ExactSizeIterator<Item = (Id, Place, Claim)> + '_ {
        self.live
            .iter()
            .map(|(&id, row)| (id, row.place, row.claim))
    }
    pub(super) fn element(&self, id: Id) -> Option<VirMemoryAccess> {
        self.live.get(&id).map(|owner| owner.element)
    }

    pub(super) fn member(&self, id: Id) -> Option<access::Member> {
        let owner = self.live.get(&id)?;
        let Place::Set(set) = owner.place else {
            return None;
        };
        (!owner.dropping).then_some(access::Member {
            set,
            claim: owner.claim,
        })
    }

    pub(super) fn change(
        &mut self,
        state: &ResourceState,
        memory: &VirMemorySchema,
        c: &Change,
        budget: &mut LogicBudget,
    ) -> Result<Event, E> {
        let site = c.before;
        charge(budget, 1)?;
        if c.from == c.to || c.owners.is_empty() {
            return Err(E::InvalidChange(site));
        }
        let mut revisions = BTreeMap::new();
        let mut element = match c.to {
            Place::Set(set) => self.types.get(&set).copied(),
            Independent => None,
        };
        for claim in &c.owners {
            charge(budget, 1)?;
            // Only the actual Allocate result can name the owner. Even a
            // proven-equal raw alias is not this binding.
            let id = Id::vir_allocation_site(claim.binding.pointer);
            let owner = self.live.get(&id).ok_or(E::Binding(site, id))?;
            if owner.claim.binding != claim.binding || owner.dropping {
                return Err(E::Binding(site, id));
            }
            if owner.claim.revision != claim.revision {
                return Err(E::Stale(site, id));
            }
            if owner.place != c.from {
                return Err(E::Source(site, id));
            }
            if *element.get_or_insert(owner.element) != owner.element {
                return Err(E::Element(site, id));
            }
            let next = claim.revision.checked_add(1).ok_or(E::Budget)?;
            if revisions.insert(id, next).is_some() {
                return Err(E::Duplicate(site, id));
            }
            owner.verify(state, memory, site, id)?;
            whole::check_node_initialized(state, id).map_err(|e| E::Owner(site, id, e))?;
        }
        // No counter, type reservation, or member is published until *all*
        // entries pass, including the final budget charge. The frame is left
        // in place rather than reconstructed from the union of two sets.
        charge(budget, 1)?;
        if let Place::Set(set) = c.to {
            self.types
                .insert(set, element.ok_or(E::InvalidChange(site))?);
        }
        for (&id, &revision) in &revisions {
            let owner = self
                .live
                .get_mut(&id)
                .expect("preflight checked the same map");
            owner.place = c.to;
            owner.claim.revision = revision;
        }
        Ok(Event::Changed {
            from: c.from,
            to: c.to,
            revisions,
        })
    }

    pub(super) fn step(
        &mut self,
        memory: &VirMemorySchema,
        site: VirLocation,
        op: &I,
        before: &ResourceState,
        after: &ResourceState,
    ) -> Result<Option<Event>, E> {
        let permission = match *op {
            I::Allocate {
                pointer_result,
                permission_result,
                element,
                ..
            } => {
                let binding = PredicateBinding {
                    pointer: pointer_result.id,
                    permission: permission_result.id,
                };
                let id = Id::vir_allocation_site(binding.pointer);
                if before.allocation(id).is_some() || self.live.contains_key(&id) {
                    return Err(E::Duplicate(site, id));
                }
                let owner = Owner {
                    element,
                    claim: Claim {
                        binding,
                        revision: 0,
                    },
                    place: Independent,
                    dropping: false,
                };
                owner.verify(after, memory, site, id)?;
                self.live.insert(id, owner);
                return Ok(Some(Event::Acquired { id, binding }));
            }
            I::Free { permission, .. }
            | I::ObjectDrop { permission, .. }
            | I::Initialize { permission, .. }
            | I::Store { permission, .. }
            | I::Write { permission, .. }
            | I::Load { permission, .. } => permission,
            I::PermissionMove { source, .. }
            | I::RawAddress {
                source_permission: source,
                ..
            } => source,
            _ => {
                let mut resource = false;
                op.visit_results(|v| resource |= v.ty == crate::VirType::Permission);
                op.visit_operands(|v| {
                    resource |= matches!(before.value(v), Some(AbstractValue::Permission(_)))
                });
                return if resource {
                    Err(E::Unsupported)
                } else {
                    Ok(None)
                };
            }
        };
        let Some(AbstractValue::Permission(p)) = before.value(permission) else {
            return Err(E::Unsupported);
        };
        let AbstractProvenance::Known(id) = p.provenance() else {
            return Err(E::Unsupported);
        };
        let owner = self.live.get(&id).copied().ok_or(E::Binding(site, id))?;
        let binding = owner.claim.binding;
        if binding.permission != permission || (owner.dropping && !matches!(op, I::Free { .. })) {
            return Err(E::Binding(site, id));
        }
        owner.verify(before, memory, site, id)?;
        match *op {
            I::Free { pointer, .. } | I::ObjectDrop { pointer, .. } => {
                if owner.place != Independent {
                    return Err(E::NotIndependent(site, id));
                }
                if pointer != binding.pointer {
                    return Err(E::Binding(site, id));
                }
                if matches!(op, I::ObjectDrop { .. }) {
                    owner.verify(after, memory, site, id)?;
                    self.live.insert(
                        id,
                        Owner {
                            dropping: true,
                            ..owner
                        },
                    );
                    return Ok(None);
                }
                let Some(AbstractValue::Pointer(base)) = before.value(pointer) else {
                    return Err(E::Release(site, id));
                };
                let dead = after.allocation(id).ok_or(E::Release(site, id))?;
                if dead.liveness() != LivenessState::Dead
                    || dead.ownership() != OwnershipState::Unowned
                    || !consumed(after, permission, *p)
                    || whole::check_exclusive(after, id, None, *base).is_err()
                    || after.predicate_references_allocation(id)
                {
                    return Err(E::Release(site, id));
                }
                self.live.remove(&id);
                Ok(Some(Event::Released { id, binding }))
            }
            I::PermissionMove { result, .. } => {
                let mut next = owner;
                next.claim.binding.permission = result.id;
                next.verify(after, memory, site, id)?;
                if !consumed(after, permission, *p)
                    || before.value(permission) != after.value(result.id)
                {
                    return Err(E::Binding(site, id));
                }
                self.live.insert(id, next);
                Ok(Some(Event::Rebound {
                    id,
                    binding: next.claim.binding,
                }))
            }
            I::Initialize { access, .. } | I::Store { access, .. } | I::Write { access, .. }
                if matches!(
                    memory.kind(access.ty),
                    Some(VirMemoryTypeKind::Pointer {
                        kind: VirPointerKind::Raw,
                        ..
                    })
                ) =>
            {
                let (source, offset, previous, current) =
                    link(memory, op, before, after).ok_or(E::Observation(site))?;
                if source != id {
                    return Err(E::Observation(site));
                }
                Ok(Some(Event::Link {
                    source,
                    place: owner.place,
                    offset,
                    previous,
                    current,
                }))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn finish(self, state: &ResourceState) -> Result<(), E> {
        if let Some(&id) = self.live.keys().next() {
            return Err(E::Outstanding(id));
        }
        for (&id, a) in state.allocations() {
            if !matches!(id, Id::VirAllocationSite(_))
                || a.liveness() != LivenessState::Dead
                || a.ownership() != OwnershipState::Unowned
            {
                return Err(E::Outstanding(id));
            }
        }
        Ok(())
    }
}

fn consumed(state: &ResourceState, ssa: VirValueId, p: AbstractPermission) -> bool {
    state.value(ssa)
        == Some(&AbstractValue::Permission(
            p.with_availability(PermissionAvailability::Consumed),
        ))
}
