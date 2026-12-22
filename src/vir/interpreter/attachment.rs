//! Whole-owner transport. A slot holds the actual consumed token, not an
//! allocation number from which a fresh token could later be reconstructed.
use super::*;

impl Interpreter {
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
        if self.attachments.contains_key(&owner.allocation) {
            return Err(error(
                VirExecutionErrorKind::PermissionAttachmentOccupied(parent),
                span,
            ));
        }
        frame.consume_permission(child, span)?;
        self.attachments.insert(owner.allocation, nested);
        Ok(())
    }

    pub(super) fn detach(
        &mut self,
        frame: &mut BlockFrame,
        parent: VirValueId,
        pointer: VirValueId,
        result: VirValue,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let owner = self.transport_owner(frame, parent, span)?;
        let nested = *self.attachments.get(&owner.allocation).ok_or_else(|| {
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
        self.attachments.remove(&owner.allocation);
        Ok(())
    }
}
