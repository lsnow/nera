//! Opaque fallback: invalidate the frame before applying checked guarantees.
use super::*;

impl TransferBuilder<'_> {
    pub(super) fn finish_opaque_call(
        &mut self,
        site: CallSite<'_>,
        before: &ResourceState,
        pre: Preconditions,
        transfers: Transfers,
        mode: Fallback,
    ) -> Result<(), TransferError> {
        let CallSite {
            target,
            arguments,
            results,
            contract,
        } = site;
        let Preconditions {
            mapping: instantiation,
            interface_available,
        } = pre;
        let preserved_instances = contract
            .zip(instantiation.as_ref())
            .map(|(contract, mapping)| contract.mapped_postcondition_instances(mapping))
            .unwrap_or_default();
        self.invalidate_opaque_frame(before, arguments, target)?;
        let summary_results = if mode == Fallback::FreshInstanceFailure
            || (contract.is_some_and(|c| c.has_explicit_contract())
                && (!interface_available || !self.obligations.iter().all(|o| o.is_proven())))
        {
            None
        } else if let (Some(contract), Some(mapping), Some(context)) =
            (contract, instantiation, self.contract_context)
        {
            match apply_postconditions(&self.state, contract, mapping, context.call_site) {
                Ok((state, values)) => {
                    self.state = state;
                    Some(values)
                }
                Err(ContractApplicationError::StateDefinition(error)) => {
                    self.instance_failure(error)?;
                    None
                }
                Err(error) => return Err(error.into()),
            }
        } else {
            None
        };
        transfers.retire_unpreserved(
            &mut self.state,
            summary_results.as_ref().map(|_| &preserved_instances),
        );

        if summary_results.is_some() {
            self.install_opaque_aggregates(site)?;
        }
        self.define_opaque_results(
            site,
            summary_results.as_deref(),
            &transfers.values,
            &transfers.words,
        )?;
        if summary_results.is_some()
            && let Some(contract) = contract
        {
            self.import_predicate_postconditions(contract, results, arguments, before);
        }
        Ok(())
    }

    fn install_opaque_aggregates(&mut self, site: CallSite<'_>) -> Result<(), TransferError> {
        let CallSite {
            target, arguments, ..
        } = site;
        if let Some(abi) = &target.abi {
            for (result_index, binding) in abi.results().iter().enumerate() {
                if binding.interface().transfer != crate::VirInterfaceTransfer::Move {
                    continue;
                }
                let crate::VirAbiValue::IndirectAggregate { access } = binding.value() else {
                    continue;
                };
                let [pointer_slot, _permission_slot] = binding.parameter_slots() else {
                    return Err(site.shape_error());
                };
                let pointer = *arguments
                    .get(*pointer_slot as usize)
                    .ok_or_else(|| site.shape_error())?;
                let result_index =
                    u32::try_from(result_index).map_err(|_| TransferError::InvalidDerivedRange)?;
                let call_site = self
                    .contract_context
                    .expect("summary results require a contract context")
                    .call_site;
                let installation = install_aggregate_abi_payloads(
                    &mut self.state,
                    self.memory,
                    pointer,
                    *access,
                    |leaf| AbstractAllocationId::abi_call_payload(call_site, result_index, leaf),
                );
                match installation {
                    Ok(true) => {}
                    Ok(false) => self.obligations.push(ResourceObligation::aggregate(
                        ResourceObligationKind::AggregateAbiPayloadValid {
                            allocation: None,
                            offset_bytes: None,
                            access: *access,
                        },
                        (
                            ObligationStatus::Unknown,
                            ResourceFailure::PayloadInstallation,
                        ),
                        self.source_span,
                    )),
                    Err(TransferError::StateDefinition(error)) => self.instance_failure(error)?,
                    Err(error) => return Err(error),
                }
            }
        }

        Ok(())
    }

    fn define_opaque_results(
        &mut self,
        site: CallSite<'_>,
        summary_results: Option<&[AbstractValue]>,
        abi_permission_restorations: &BTreeMap<usize, AbstractValue>,
        abi_word_restorations: &BTreeMap<usize, crate::AffineExpression>,
    ) -> Result<(), TransferError> {
        let CallSite {
            target, results, ..
        } = site;
        for (index, (result, &expected)) in
            results.iter().zip(&target.signature.results).enumerate()
        {
            if result.ty != expected {
                return Err(TransferError::InvalidValidatedCallResultType {
                    value: result.id,
                    declared: result.ty,
                    expected,
                });
            }
            let fact = abi_permission_restorations
                .get(&index)
                .copied()
                .or_else(|| {
                    summary_results
                        .as_ref()
                        .and_then(|values| values.get(index))
                        .copied()
                })
                .unwrap_or_else(|| unknown_value(result.ty));
            self.define(*result, fact)?;
            if let Some(expression) = abi_word_restorations.get(&index) {
                self.state.set_word_expression(result.id, *expression);
            }
        }
        Ok(())
    }
}

impl TransferBuilder<'_> {
    /// Unknown effects are not a read-only frame. Forget all writable extents,
    /// then retain only the complete-value guarantee of an admitted borrowed
    /// ABI. Explicit ensures are installed separately by apply_postconditions.
    fn invalidate_opaque_frame(
        &mut self,
        before: &ResourceState,
        arguments: &[VirValueId],
        target: &VirCallTarget,
    ) -> Result<(), TransferError> {
        // Dense, pointer-free borrowed values have an independently checked
        // ABI restoration guarantee. Their initialized/valid bytes (including
        // symbolic prefixes) survive a call, but their contents/object facts do
        // not. This is a type guarantee, not an inferred empty write footprint.
        let mut restored_values = BTreeSet::new();
        if let Some(abi) = &target.abi {
            for binding in abi.parameters() {
                if !binding.interface().transfer.is_borrow() {
                    continue;
                }
                let access = match binding.value() {
                    crate::VirAbiValue::Pointer { pointee, .. } => *pointee,
                    crate::VirAbiValue::Slice { element, .. } => *element,
                    _ => continue,
                };
                let shape = self
                    .memory
                    .object_shape(access)
                    .map_err(|_| TransferError::InvalidValidatedMemoryAccess(access))?;
                if shape.resource_leaves().is_empty()
                    && shape.variants().is_empty()
                    && shape.value_bytes().len() == 1
                    && shape.value_bytes()[0].start_bytes() == 0
                    && shape.value_bytes()[0].end_bytes() == shape.size_bytes()
                {
                    restored_values.extend(
                        binding
                            .parameter_slots()
                            .iter()
                            .map(|slot| arguments[*slot as usize]),
                    );
                }
            }
        }
        let mut writes = Vec::new();
        for argument in arguments {
            let Some(AbstractValue::Permission(permission)) = before.value(*argument) else {
                continue;
            };
            if permission.access() == AccessPermission::Read {
                continue;
            }
            let ids = match permission.provenance() {
                AbstractProvenance::Known(id) => vec![id],
                AbstractProvenance::Null | AbstractProvenance::Unknown => {
                    before.allocations().keys().copied().collect()
                }
            };
            for id in ids {
                let Some(allocation) = before.allocation(id) else {
                    continue;
                };
                let whole = ByteRange::new(0, allocation.size_bytes())
                    .map_err(|_| TransferError::InvalidDerivedRange)?;
                let range = Self::call_effect_envelope(permission.range())
                    .and_then(|r| r.intersection(whole))
                    .unwrap_or(whole);
                writes.push((id, range, restored_values.contains(argument)));
            }
        }
        for (id, range, restored) in &writes {
            if let Some(allocation) = self.state.allocation_mut(*id) {
                if !restored {
                    allocation.forget_initialization(*range)?;
                    allocation.forget_validity(*range)?;
                }
                allocation.forget_object_state(*range)?;
            }
        }
        if let Some(abi) = &target.abi {
            for binding in abi.parameters() {
                if !binding.interface().transfer.is_borrow() {
                    continue;
                }
                let Some(&slot) = binding.parameter_slots().first() else {
                    continue;
                };
                if restored_values.contains(&arguments[slot as usize]) {
                    continue;
                }
                let Some(AbstractValue::Pointer(pointer)) = before.value(arguments[slot as usize])
                else {
                    continue;
                };
                let (AbstractProvenance::Known(id), Some(base)) =
                    (pointer.provenance(), pointer.offset_bytes().exact_value())
                else {
                    continue;
                };
                let Some(old) = before.allocation(id) else {
                    continue;
                };
                let mut guaranteed = Vec::new();
                match binding.value() {
                    crate::VirAbiValue::Pointer { pointee, .. } => {
                        let shape = self
                            .memory
                            .object_shape(*pointee)
                            .map_err(|_| TransferError::InvalidValidatedMemoryAccess(*pointee))?;
                        for bytes in shape.value_bytes() {
                            if let (Some(start), Some(end)) = (
                                base.checked_add(bytes.start_bytes()),
                                base.checked_add(bytes.end_bytes()),
                            ) && let Ok(range) = ByteRange::new(start, end)
                            {
                                guaranteed.push(range);
                            }
                        }
                    }
                    crate::VirAbiValue::Slice { element, .. } => {
                        let shape = self
                            .memory
                            .object_shape(*element)
                            .map_err(|_| TransferError::InvalidValidatedMemoryAccess(*element))?;
                        if shape.value_bytes().len() == 1
                            && shape.value_bytes()[0].start_bytes() == 0
                            && shape.value_bytes()[0].end_bytes() == shape.size_bytes()
                        {
                            guaranteed.extend(
                                writes.iter().filter_map(|(owner, range, _)| {
                                    (*owner == id).then_some(*range)
                                }),
                            );
                        }
                    }
                    _ => {}
                }
                if let Some(allocation) = self.state.allocation_mut(id) {
                    for range in guaranteed {
                        for old_range in old.initialization().initialized().ranges() {
                            if let Some(part) = range.intersection(*old_range) {
                                allocation.mark_initialized(part)?;
                            }
                        }
                        for old_range in old.valid_value_bytes().ranges() {
                            if let Some(part) = range.intersection(*old_range) {
                                allocation.mark_valid(part)?;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }
}
