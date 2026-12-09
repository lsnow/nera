//! Concrete resource carriers, independent of predicate tables and verifier facts.
//! Moving an owner never reads its pointee or follows raw links. Consumers still
//! recheck its nominal type, allocation lifetime and complete free authority.
use super::*;

impl Interpreter {
    fn check_owner_payload(
        &self,
        pointee: VirMemoryAccess,
        payload: RuntimeOwnedPayload,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let RuntimeOwnedPayload {
            pointer,
            permission,
            loan_authority,
        } = payload;
        if pointer.access != pointee {
            return Err(error(
                VirExecutionErrorKind::AddressTypeMismatch {
                    found: pointer.access,
                    expected: pointee,
                },
                span,
            ));
        }
        let allocation = self.live_allocation(pointer.allocation, span)?;
        if loan_authority.is_some()
            || pointer.offset_bytes != 0
            || permission.allocation != pointer.allocation
            || permission.start_bytes != 0
            || permission.end_bytes != allocation.size_bytes
            || !permission.can_free_when_complete
        {
            return Err(error(
                VirExecutionErrorKind::InvalidFree {
                    allocation: pointer.allocation,
                    offset_bytes: pointer.offset_bytes,
                },
                span,
            ));
        }
        Ok(())
    }

    // References keep the separate loan-shadow protocol. Raw links have no
    // resource payload and must never enter this owner-accounting set.
    pub(super) fn check_stored_owner(
        &self,
        memory: &VirMemorySchema,
        access: VirMemoryAccess,
        payload: RuntimeOwnedPayload,
        owners: &mut BTreeSet<u64>,
        span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let (pointee, kind) = runtime_storable_resource(memory, access, span)?;
        if kind == crate::VirPointerKind::Own {
            self.check_owner_payload(pointee, payload, span)?;
            if !owners.insert(payload.pointer.allocation) {
                return Err(error(
                    VirExecutionErrorKind::DuplicateOwnedPayload {
                        allocation: payload.pointer.allocation,
                    },
                    span,
                ));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn resource_initialize(
        &mut self,
        memory: &VirMemorySchema,
        destination: VirRuntimePointer,
        destination_permission: VirRuntimePermission,
        value: VirRuntimePointer,
        value_permission: VirRuntimePermission,
        loan_authority: Option<RuntimeLoanAuthority>,
        access: VirMemoryAccess,
        source_span: ByteSpan,
    ) -> Result<(), VirExecutionError> {
        let (pointee, kind) = runtime_storable_resource(memory, access, source_span)?;
        if value.access != pointee {
            return Err(error(
                VirExecutionErrorKind::AddressTypeMismatch {
                    found: value.access,
                    expected: pointee,
                },
                source_span,
            ));
        }
        match kind {
            crate::VirPointerKind::Own => {
                self.check_owner_payload(
                    pointee,
                    RuntimeOwnedPayload {
                        pointer: value,
                        permission: value_permission,
                        loan_authority,
                    },
                    source_span,
                )?;
            }
            crate::VirPointerKind::Reference => {
                if loan_authority.is_none()
                    || value_permission.can_free_when_complete
                    || value_permission.allocation != value.allocation
                    || value.offset_bytes < value_permission.start_bytes
                    || value.offset_bytes >= value_permission.end_bytes
                {
                    return Err(error(
                        VirExecutionErrorKind::InvalidRuntimeState,
                        source_span,
                    ));
                }
            }
            crate::VirPointerKind::Raw => {
                return Err(error(
                    VirExecutionErrorKind::UnsupportedObjectEffectType { access },
                    source_span,
                ));
            }
        }
        self.check_access(
            destination,
            destination_permission,
            MemoryAccessContext::new(memory, access, source_span),
        )?;
        let key = RuntimeResourcePayloadKey {
            offset_bytes: destination.offset_bytes,
            access,
        };
        let destination_allocation = &self.allocations[&destination.allocation];
        if !destination_allocation.resource_payloads.contains_key(&key)
            && destination_allocation.resource_payloads.len()
                >= VIR_INTERPRETER_MAX_RESOURCE_PAYLOADS
        {
            return Err(error(
                VirExecutionErrorKind::ResourcePayloadLimitExceeded {
                    allocation: destination.allocation,
                    limit: VIR_INTERPRETER_MAX_RESOURCE_PAYLOADS,
                },
                source_span,
            ));
        }
        self.write_memory(
            destination,
            destination_permission,
            opaque_runtime_pointer_bits(value),
            WriteKind::Initialize,
            MemoryAccessContext::new(memory, access, source_span),
        )?;
        self.allocations
            .get_mut(&destination.allocation)
            .expect("checked live resource destination")
            .resource_payloads
            .insert(
                key,
                RuntimeOwnedPayload {
                    pointer: value,
                    permission: value_permission,
                    loan_authority,
                },
            );
        Ok(())
    }

    pub(super) fn resource_take(
        &mut self,
        memory: &VirMemorySchema,
        source: VirRuntimePointer,
        source_permission: VirRuntimePermission,
        access: VirMemoryAccess,
        source_span: ByteSpan,
    ) -> Result<RuntimeOwnedPayload, VirExecutionError> {
        runtime_storable_resource(memory, access, source_span)?;
        let context = MemoryAccessContext::new(memory, access, source_span);
        let _physical_bits = self.load_memory(source, source_permission, context)?;
        let key = RuntimeResourcePayloadKey {
            offset_bytes: source.offset_bytes,
            access,
        };
        let payload = self.allocations[&source.allocation]
            .resource_payloads
            .get(&key)
            .copied()
            .ok_or_else(|| {
                error(
                    VirExecutionErrorKind::MissingResourcePayload {
                        allocation: source.allocation,
                        offset_bytes: source.offset_bytes,
                        access,
                    },
                    source_span,
                )
            })?;
        self.check_stored_owner(memory, access, payload, &mut BTreeSet::new(), source_span)?;
        let width = memory
            .layout(access.layout)
            .ok_or_else(|| error(VirExecutionErrorKind::InvalidRuntimeState, source_span))?
            .size_bytes;
        let allocation = self
            .allocations
            .get_mut(&source.allocation)
            .expect("checked live resource source");
        allocation.resource_payloads.remove(&key);
        for offset in source.offset_bytes..source.offset_bytes + width {
            allocation.remove_byte(&offset);
        }
        Ok(payload)
    }

    pub(super) fn active_resource_payloads(
        &self,
        memory: &VirMemorySchema,
        pointer: VirRuntimePointer,
        shape: &VirObjectShape,
        source_span: ByteSpan,
    ) -> Result<Vec<(u64, VirMemoryAccess, RuntimeOwnedPayload)>, VirExecutionError> {
        let mut payloads = Vec::new();
        let mut owner_allocations = BTreeSet::new();
        for leaf in shape.resource_leaves() {
            if self
                .path_inactive_variant(memory, pointer, shape, leaf.path(), source_span)?
                .is_some()
            {
                continue;
            }
            let key = RuntimeResourcePayloadKey {
                offset_bytes: pointer.offset_bytes + leaf.bytes().start_bytes(),
                access: leaf.access(),
            };
            if leaf.kind() == crate::VirPointerKind::Raw {
                if !self.allocations[&pointer.allocation]
                    .raw_payloads
                    .contains_key(&key)
                {
                    return Err(error(
                        VirExecutionErrorKind::InvalidObjectRepresentation {
                            allocation: pointer.allocation,
                            offset_bytes: key.offset_bytes,
                            access: key.access,
                        },
                        source_span,
                    ));
                }
                continue;
            }
            let payload = self.allocations[&pointer.allocation]
                .resource_payloads
                .get(&key)
                .copied()
                .ok_or_else(|| {
                    error(
                        VirExecutionErrorKind::MissingResourcePayload {
                            allocation: pointer.allocation,
                            offset_bytes: key.offset_bytes,
                            access: key.access,
                        },
                        source_span,
                    )
                })?;
            self.check_stored_owner(
                memory,
                leaf.access(),
                payload,
                &mut owner_allocations,
                source_span,
            )?;
            payloads.push((leaf.bytes().start_bytes(), leaf.access(), payload));
        }
        Ok(payloads)
    }
}

#[cfg(test)]
mod tests;
