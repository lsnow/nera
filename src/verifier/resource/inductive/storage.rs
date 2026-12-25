//! Checked location transport for typed owner fields. Stored heads carry sealed
//! permissions even when open, so ordinary drop cannot discard tail cleanup.
use super::*;

impl ResourceState {
    pub(in crate::verifier) fn inductive_storage_claims(
        &self,
        allocation: AbstractAllocationId,
        key: ResourcePayloadKey,
    ) -> usize {
        self.predicates
            .inductive
            .values()
            .chain(self.predicates.sealed_inductive.values())
            .filter(|p| {
                p.construction
                    .carrier()
                    .is_some_and(|h| h.storage == Some((allocation, key)))
            })
            .count()
            + self
                .predicates
                .compositions
                .values()
                .filter(|n| n.storage == Some((allocation, key)))
                .count()
    }

    pub(in crate::verifier::resource) fn inductive_carrier_to_store(
        &self,
        source: VirValueId,
        pointer: AbstractPointer,
    ) -> Option<(PredicateHolder, AbstractPermission)> {
        if self.inductive_carrier_claims(source) != 1 || self.finite_carrier_claims(source) != 0 {
            return None;
        }
        let (&holder, parent) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .and_then(|h| h.binding)
                .is_some_and(|b| b.permission == source)
        })?;
        let head = parent.construction.carrier()?;
        if pointer != head.pointer {
            return None;
        }
        if parent.folded {
            super::carrier::check_rebinding(
                self,
                holder,
                parent,
                head.binding?,
                &mut LogicBudget::default(),
            )
            .ok()?;
        } else {
            super::carrier::check_open_carrier(self, holder, parent, head.binding?).ok()?;
        }
        Some((holder, head.permission))
    }

    pub(in crate::verifier::resource) fn store_inductive_carrier(
        &mut self,
        source: VirValueId,
        allocation: AbstractAllocationId,
        key: ResourcePayloadKey,
    ) -> bool {
        if self.inductive_storage_claims(allocation, key) != 0
            || self.finite_storage_claims(allocation, key) != 0
        {
            return false;
        }
        let Some((&holder, parent)) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .and_then(|h| h.binding)
                .is_some_and(|b| b.permission == source)
        }) else {
            return false;
        };
        let head = parent.construction.carrier().unwrap();
        if allocation == head.allocation
            || !owner_slot(parent, key)
            || self
                .inductive_carrier_to_store(source, head.pointer)
                .is_none()
        {
            return false;
        }
        let head = self
            .predicates
            .inductive
            .get_mut(&holder)
            .unwrap()
            .construction
            .carrier_mut()
            .unwrap();
        head.binding = None;
        head.storage = Some((allocation, key));
        true
    }

    pub(in crate::verifier) fn take_inductive_carrier(
        &mut self,
        allocation: AbstractAllocationId,
        key: ResourcePayloadKey,
        payload: TypedResourcePayload,
        destination: PredicateBinding,
    ) -> Result<PredicateCarrierMove, PredicateError> {
        if self.inductive_storage_claims(allocation, key) != 1
            || self.finite_storage_claims(allocation, key) != 0
        {
            return Err(PredicateError::AliasedAuthority);
        }
        if self
            .predicates
            .compositions
            .values()
            .any(|n| n.storage == Some((allocation, key)))
        {
            return self.take_composition(allocation, key, payload, destination);
        }
        let Some((&holder, parent)) = self.predicates.inductive.iter().find(|(_, p)| {
            p.construction
                .carrier()
                .is_some_and(|h| h.storage == Some((allocation, key)))
        }) else {
            return Err(PredicateError::UnsupportedStorage);
        };
        let head = parent.construction.carrier().unwrap();
        if head.binding.is_some()
            || !owner_slot(parent, key)
            || payload.pointer() != head.pointer
            || payload.permission()
                != head
                    .permission
                    .with_availability(PermissionAvailability::Consumed)
            || self.allocation(allocation).is_none_or(|a| {
                a.liveness() != LivenessState::Live
                    || a.resource_payload(key) != MovePathState::available(payload)
            })
            || destination.pointer == destination.permission
            || [destination.pointer, destination.permission]
                .into_iter()
                .any(|id| {
                    self.value(id).is_some()
                        || self.inductive_carrier_reserved(id)
                        || self.finite_carrier_claims(id) != 0
                        || self.loans.values().any(|loan| loan.has_value_authority(id))
                })
        {
            return Err(PredicateError::MissingAuthority);
        }
        let mode = if parent.folded {
            PredicateCarrierMove::Sealed
        } else {
            PredicateCarrierMove::Opened
        };
        // Only this exact payload is excluded from alias checks. Provisional SSA
        // values exist in a private candidate and cannot grant external authority.
        let mut candidate = self.clone();
        candidate
            .allocation_mut(allocation)
            .unwrap()
            .set_resource_payload(key, MovePathState::Moved)
            .map_err(|_| PredicateError::InvalidBinding)?;
        candidate
            .define_value(destination.pointer, AbstractValue::Pointer(head.pointer))
            .map_err(|_| PredicateError::InvalidBinding)?;
        candidate
            .define_value(
                destination.permission,
                AbstractValue::Permission(if parent.folded {
                    payload.permission()
                } else {
                    head.permission
                }),
            )
            .map_err(|_| PredicateError::InvalidBinding)?;
        let mut rebound = parent.clone();
        let h = rebound.construction.carrier_mut().unwrap();
        h.storage = None;
        h.binding = Some(destination);
        candidate
            .predicates
            .inductive
            .insert(holder, rebound.clone());
        if parent.folded {
            super::carrier::check_rebinding(
                &candidate,
                holder,
                &rebound,
                destination,
                &mut LogicBudget::default(),
            )?;
        } else {
            super::carrier::check_open_carrier(&candidate, holder, &rebound, destination)?;
        }
        self.predicates.inductive.insert(holder, rebound);
        Ok(mode)
    }

    /// Whole-object transport may relocate a hidden child's slot, but may not
    /// turn a broken closed responsibility into a usable package. Open heads
    /// retain their separate cleanup duty even if their old tail is invalid.
    pub(in crate::verifier) fn check_stored_inductive_transport(
        &self,
        allocation: AbstractAllocationId,
        key: ResourcePayloadKey,
        budget: &mut LogicBudget,
    ) -> Result<(), PredicateError> {
        if self
            .predicates
            .compositions
            .values()
            .any(|n| n.storage == Some((allocation, key)))
        {
            return super::composition::audit(self, budget);
        }
        let mut owners = self
            .predicates
            .inductive
            .values()
            .chain(self.predicates.sealed_inductive.values())
            .filter(|p| {
                p.construction
                    .carrier()
                    .is_some_and(|h| h.storage == Some((allocation, key)))
            });
        let Some(parent) = owners.next() else {
            return Ok(());
        };
        if owners.next().is_some() || self.finite_storage_claims(allocation, key) != 0 {
            return Err(PredicateError::AliasedAuthority);
        }
        if parent.folded {
            super::closed::check_transport(self, parent, budget)?;
        }
        Ok(())
    }

    pub(in crate::verifier::resource) fn move_stored_inductive_carrier(
        &mut self,
        source: AbstractAllocationId,
        source_key: ResourcePayloadKey,
        destination: AbstractAllocationId,
        destination_key: ResourcePayloadKey,
    ) {
        for n in self.predicates.compositions.values_mut() {
            if n.storage == Some((source, source_key)) {
                n.storage = Some((destination, destination_key));
            }
        }
        // The ordinary whole-object move has already checked its payloads and
        // destination. Preserve hidden child locations too, without exposing them.
        for parent in self
            .predicates
            .inductive
            .values_mut()
            .chain(self.predicates.sealed_inductive.values_mut())
        {
            if let Some(h) = parent.construction.carrier_mut()
                && h.storage == Some((source, source_key))
            {
                h.storage = Some((destination, destination_key));
            }
        }
    }
}

pub(super) fn owner_slot(parent: &InductiveInstance, key: ResourcePayloadKey) -> bool {
    matches!(parent.memory.kind(key.access().ty), Some(VirMemoryTypeKind::Pointer {
        pointee, kind: crate::VirPointerKind::Own, ..
    }) if parent.construction.carrier().and_then(|h| h.pointer.memory_access()).is_some_and(|a| a.ty == *pointee))
        && parent
            .memory
            .types
            .get(key.access().ty.index())
            .is_some_and(|t| t.layout == key.access().layout)
}
