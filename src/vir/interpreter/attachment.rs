//! Whole-owner transport. A slot holds the actual consumed token, not an
//! allocation number from which a fresh token could later be reconstructed.
use super::*;

impl Interpreter {
    // A checked view may be several positions below this owner. The shadow
    // follows physical tokens only; it never interprets mutable raw links.
    pub(super) fn check_positioned_transport(
        &self,
        frame: &BlockFrame,
        shadow: &RuntimeLoanShadow,
        permission: VirValueId,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        if self.attachments.is_empty()
            || !shadow.has_live_loans()
            || frame.loan_authority(permission).is_some()
        {
            return Ok(());
        }
        let root = frame.permission(permission, span)?.allocation;
        if self
            .attachments
            .get(&root)
            .is_none_or(|slots| slots.contains_key(&None))
        {
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                return Err(error(VirExecutionErrorKind::InvalidRuntimeState, span));
            }
            shadow.check_transport_allocation(id, permission, span)?;
            if let Some(slots) = self.attachments.get(&id) {
                pending.extend(slots.values().map(|p| p.allocation));
            }
        }
        Ok(())
    }

    fn transport_owner(
        &self,
        frame: &BlockFrame,
        id: VirValueId,
        span: ByteSpan,
    ) -> Result<VirRuntimePermission, VirExecutionError> {
        let owner = frame.permission(id, span)?;
        let allocation = self.live_allocation(owner.allocation, span)?;
        if !matches!(allocation.kind, RuntimeAllocationKind::Heap)
            || !owner.can_free_when_complete
            || owner.start_bytes != 0
            || owner.end_bytes != allocation.size_bytes
            || owner.end_bytes == 0
        {
            return Err(error(
                VirExecutionErrorKind::PermissionTransportRequiresOwner(id),
                span,
            ));
        }
        Ok(owner)
    }

    pub(super) fn attach(
        &mut self,
        frame: &mut BlockFrame,
        parent: VirValueId,
        field: Option<u32>,
        child: VirValueId,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let owner = self.transport_owner(frame, parent, span)?;
        let nested = self.transport_owner(frame, child, span)?;
        if owner.allocation == nested.allocation {
            return Err(error(
                VirExecutionErrorKind::PermissionDuplicated(child),
                span,
            ));
        }
        if self
            .attachments
            .get(&owner.allocation)
            .is_some_and(|slots| {
                field.is_none() || slots.contains_key(&None) || slots.contains_key(&field)
            })
        {
            return Err(error(
                VirExecutionErrorKind::PermissionAttachmentOccupied(parent),
                span,
            ));
        }
        frame.consume_permission(child, span)?;
        self.attachments
            .entry(owner.allocation)
            .or_default()
            .insert(field, nested);
        Ok(())
    }

    pub(super) fn detach(
        &mut self,
        frame: &mut BlockFrame,
        parent: VirValueId,
        field: Option<u32>,
        pointer: VirValueId,
        result: VirValue,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let owner = self.transport_owner(frame, parent, span)?;
        let nested = *self
            .attachments
            .get(&owner.allocation)
            .and_then(|slots| slots.get(&field))
            .ok_or_else(|| {
                error(
                    VirExecutionErrorKind::PermissionAttachmentMissing(parent),
                    span,
                )
            })?;
        let target = pointer_value(frame, pointer, span)?;
        if target.offset_bytes != 0 || target.allocation != nested.allocation {
            return Err(error(
                VirExecutionErrorKind::PermissionMismatch {
                    allocation: target.allocation,
                    permission_allocation: nested.allocation,
                },
                span,
            ));
        }
        self.live_allocation(nested.allocation, span)?;
        frame.insert(result, VirRuntimeValue::Permission(nested), span)?;
        let slots = self
            .attachments
            .get_mut(&owner.allocation)
            .expect("checked above");
        slots.remove(&field);
        if slots.is_empty() {
            self.attachments.remove(&owner.allocation);
        }
        Ok(())
    }
}
