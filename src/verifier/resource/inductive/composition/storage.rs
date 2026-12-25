//! Moving a sealed root through an aggregate never exposes a node permission.
//! The carrier is the exact typed payload, not the address stored in it.
use super::*;
type Id = AbstractAllocationId;

impl Node {
    fn owner_slot(&self, key: ResourcePayloadKey) -> bool {
        matches!(self.memory.kind(key.access().ty), Some(VirMemoryTypeKind::Pointer{kind:crate::VirPointerKind::Own,pointee,..}) if self.pointer.memory_access().is_some_and(|a|a.ty==*pointee))
            && self
                .memory
                .types
                .get(key.access().ty.index())
                .is_some_and(|t| t.layout == key.access().layout)
    }
    pub(super) fn check_storage(
        &self,
        state: &ResourceState,
        storage: Id,
        key: ResourcePayloadKey,
    ) -> Result<(), E> {
        let buffer = state.allocation(storage).ok_or(BAD)?;
        let layout = self.memory.layout(key.access().layout).ok_or(BAD)?;
        let end = key
            .offset_bytes()
            .checked_add(layout.size_bytes)
            .ok_or(BAD)?;
        let token = self
            .permission
            .with_availability(PermissionAvailability::Consumed);
        if !self.whole_root()
            || self.binding.is_some()
            || self.frozen.is_none()
            || !self.owner_slot(key)
            || storage == self.allocation
            || buffer.liveness() != LivenessState::Live
            || buffer.ownership() != OwnershipState::Unowned
            || !buffer.object_state().is_precise()
            || end > buffer.size_bytes()
            || !matches!(storage, Id::VirLocalStorageSite(_) | Id::External(_))
            || buffer.resource_payload(key)
                != MovePathState::available(TypedResourcePayload::new(self.pointer, token))
        {
            return Err(E::UnsupportedStorage);
        }
        Ok(())
    }
}

impl ResourceState {
    pub(in crate::verifier::resource) fn composition_to_store(
        &self,
        source: VirValueId,
        pointer: AbstractPointer,
    ) -> Option<(PredicateHolder, AbstractPermission)> {
        audit(self, &mut Default::default()).ok()?;
        let (&holder, n) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| n.binding.is_some_and(|b| b.permission == source))?;
        (n.whole_root() && n.pointer == pointer && n.storage.is_none() && n.frozen.is_none())
            .then_some((holder, n.permission))
    }
    pub(in crate::verifier::resource) fn store_composition(
        &mut self,
        source: VirValueId,
        storage: Id,
        key: ResourcePayloadKey,
    ) -> Result<(), E> {
        let mut budget = LogicBudget::default();
        audit(self, &mut budget)?;
        let (&holder, n) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| n.binding.is_some_and(|b| b.permission == source))
            .ok_or(BAD)?;
        if !n.whole_root()
            || n.frozen.is_some()
            || !matches!(storage, Id::VirLocalStorageSite(_))
            || !n.owner_slot(key)
            || self.inductive_storage_claims(storage, key) != 0
            || self.allocation(storage).ok_or(BAD)?.resource_payload(key) != MovePathState::Moved
        {
            return Err(BAD);
        }
        let args = n
            .parameters(self)?
            .into_iter()
            .map(|v| match v {
                BranchValue::Address { value, .. } => Ok(value),
                _ => Err(BAD),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let payload = TypedResourcePayload::new(
            n.pointer,
            n.permission
                .with_availability(PermissionAvailability::Consumed),
        );
        let mut next = self.transition_candidate();
        let node = next.predicates.compositions.get_mut(&holder).ok_or(BAD)?;
        node.arguments.clear();
        node.frozen = Some(args);
        node.binding = None;
        node.storage = Some((storage, key));
        node.descent = Default::default();
        next.allocation_mut(storage)
            .ok_or(BAD)?
            .set_resource_payload(key, MovePathState::available(payload))
            .map_err(|_| BAD)?;
        audit(&next, &mut budget)?;
        *self = next;
        Ok(())
    }
    pub(in crate::verifier::resource::inductive) fn take_composition(
        &mut self,
        storage: Id,
        key: ResourcePayloadKey,
        payload: TypedResourcePayload,
        dest: PredicateBinding,
    ) -> Result<PredicateCarrierMove, E> {
        let mut budget = LogicBudget::default();
        audit(self, &mut budget)?;
        let (&holder, n) = self
            .predicates
            .compositions
            .iter()
            .find(|(_, n)| n.storage == Some((storage, key)))
            .ok_or(BAD)?;
        let root = PredicateHolder(dest.pointer.get());
        if !matches!(n.allocation, Id::SummaryInstance { .. })
            || self.predicates.contains(&root)
            || self.allocation(storage).ok_or(BAD)?.resource_payload(key)
                != MovePathState::available(payload)
        {
            return Err(BAD);
        }
        let mut candidate = self.transition_candidate();
        let mut node = candidate
            .predicates
            .compositions
            .remove(&holder)
            .ok_or(BAD)?;
        node.storage = None;
        node.binding = Some(dest);
        candidate.predicates.compositions.insert(root, node);
        candidate
            .allocation_mut(storage)
            .ok_or(BAD)?
            .set_resource_payload(key, MovePathState::Moved)
            .map_err(|_| BAD)?;
        candidate
            .define_value(dest.pointer, AbstractValue::Pointer(payload.pointer()))
            .map_err(|_| BAD)?;
        candidate
            .define_value(
                dest.permission,
                AbstractValue::Permission(payload.permission()),
            )
            .map_err(|_| BAD)?;
        audit(&candidate, &mut budget)?;
        // resource_take commits the exact SSA values and clears that slot.
        self.predicates = candidate.predicates;
        Ok(PredicateCarrierMove::Sealed)
    }
}
