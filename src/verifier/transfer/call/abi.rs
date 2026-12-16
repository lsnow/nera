//! Physical ABI preflight and linear input consumption, in parameter order.
use super::*;

impl TransferBuilder<'_> {
    pub(super) fn plan_call_abi(
        &mut self,
        site: CallSite<'_>,
        exports: &PredicateExports,
    ) -> Result<AbiPlan, TransferError> {
        let CallSite {
            target, arguments, ..
        } = site;
        let mut plan = AbiPlan::default();
        if let Some(abi) = &target.abi {
            self.require_borrow_projection_range(abi, arguments)?;
            for (parameter_index, binding) in abi.parameters().iter().enumerate() {
                // Pointer-to-container entries import the same finite payload
                // profile as predicates. Check the actual fields before any
                // summary or contract can use those entry guarantees.
                if (binding.interface().transfer.is_borrow()
                    || binding.interface().transfer == crate::VirInterfaceTransfer::Move)
                    && let crate::VirAbiValue::Pointer { pointee, .. } = binding.value()
                    && let Some(fields) =
                        crate::vir::predicate_resource_fields(self.memory, *pointee)
                    && !fields.is_empty()
                {
                    let pointer = pointer_fact(
                        &self.state,
                        arguments[binding.parameter_slots()[0] as usize],
                    )?;
                    for mut field in fields {
                        let at = pointer
                            .offset_bytes()
                            .exact_value()
                            .and_then(|base| base.checked_add(field.offset));
                        let allocation = match pointer.provenance() {
                            AbstractProvenance::Known(id) => Some(id),
                            _ => None,
                        };
                        let checked = match allocation.zip(at) {
                            Some((id, offset)) => {
                                field.offset = offset;
                                self.state.bounded_field_payload(id, &field).map(|_| ())
                            }
                            None => Err(crate::verifier::PredicateError::UnprovedRepresentation),
                        };
                        self.require_predicate(
                            ResourceObligationKind::AggregateAbiPayloadValid {
                                allocation,
                                offset_bytes: at,
                                access: field.access,
                            },
                            checked,
                        );
                    }
                }
                if binding.interface().transfer.is_borrow()
                    && self.plan_call_borrow(site, abi, parameter_index, exports, &mut plan)?
                {
                    continue;
                }
                self.plan_call_move(site, binding, exports, &mut plan)?;
                if matches!(
                    binding.interface().transfer,
                    crate::VirInterfaceTransfer::BorrowShared
                        | crate::VirInterfaceTransfer::BorrowMutable
                ) && matches!(binding.value(), crate::VirAbiValue::Slice { .. })
                {
                    let [_, _, permission_slot] = binding.parameter_slots() else {
                        return Err(site.shape_error());
                    };
                    // An unproved borrow with a returned view has no separate restoration slot.
                    if binding.result_slots().is_empty()
                        && abi.borrow_result_parameter() == Some(parameter_index)
                    {
                        continue;
                    }
                    let [result_slot] = binding.result_slots() else {
                        return Err(site.shape_error());
                    };
                    let argument = arguments
                        .get(*permission_slot as usize)
                        .ok_or_else(|| site.shape_error())?;
                    plan.transfers.values.insert(
                        *result_slot as usize,
                        AbstractValue::Permission(permission_fact(&self.state, *argument)?),
                    );
                }
            }
        }
        Ok(plan)
    }

    /// True only for a loan-backed argument. A missing loan still needs the
    /// slice ABI fallback, but never grants new authority.
    fn plan_call_borrow(
        &mut self,
        site: CallSite<'_>,
        abi: &crate::VirAbiSignature,
        parameter_index: usize,
        exports: &PredicateExports,
        plan: &mut AbiPlan,
    ) -> Result<bool, TransferError> {
        let CallSite {
            target,
            arguments,
            contract,
            ..
        } = site;
        let binding = &abi.parameters()[parameter_index];
        let permission_slot = *binding
            .parameter_slots()
            .last()
            .ok_or(TransferError::InvalidDerivedRange)? as usize;
        let argument = arguments[permission_slot];
        let permission = permission_fact(&self.state, argument)?;
        let safe_interface = matches!(binding.value(), crate::VirAbiValue::Pointer { .. })
            || contract
                .is_some_and(|contract| contract.borrow_parameters.contains(&parameter_index));
        if safe_interface && !matches!(permission.authority(), PermissionAuthority::Loan(_)) {
            self.require(
                ResourceObligationKind::LoanCompatible {
                    loan: None,
                    permission: argument,
                    access: exact_abstract_range(permission.range()),
                    required: if binding.interface().transfer
                        == crate::VirInterfaceTransfer::BorrowShared
                    {
                        AccessPermission::Read
                    } else {
                        AccessPermission::Write
                    },
                },
                if permission.authority() == PermissionAuthority::Owner {
                    ObligationStatus::Refuted
                } else {
                    ObligationStatus::Unknown
                },
            );
        }
        if let PermissionAuthority::Loan(loan_id) = permission.authority() {
            self.require(
                ResourceObligationKind::CallContractAvailable {
                    contract: target.contract,
                },
                if contract
                    .is_some_and(|contract| contract.borrow_parameters.contains(&parameter_index))
                {
                    ObligationStatus::Proven
                } else {
                    ObligationStatus::Unknown
                },
            );
            plan.borrowed_permission_slots.insert(permission_slot);
            let pointer_id = arguments[binding.parameter_slots()[0] as usize];
            let pointer = pointer_fact(&self.state, pointer_id)?;
            let required =
                if binding.interface().transfer == crate::VirInterfaceTransfer::BorrowShared {
                    AccessPermission::Read
                } else {
                    AccessPermission::Write
                };
            let range = permission.range().bounds().and_then(|(start, end)| {
                ByteRange::new(start.interval().lower(), end.interval().upper()).ok()
            });
            self.require(
                ResourceObligationKind::LoanCompatible {
                    loan: Some(loan_id),
                    permission: argument,
                    access: range,
                    required,
                },
                combine_statuses([
                    loan_authority_access_status(
                        &self.state,
                        loan_id,
                        argument,
                        LoanAccess {
                            pointer,
                            envelope: range,
                            range: permission.range(),
                            required,
                        },
                        self.relation_limits,
                        &self.relations,
                    ),
                    if self.state.loan(loan_id).is_some_and(|loan| {
                        (loan.kind() == VirLoanKind::Shared)
                            == (binding.interface().transfer
                                == crate::VirInterfaceTransfer::BorrowShared)
                    }) {
                        ObligationStatus::Proven
                    } else {
                        ObligationStatus::Refuted
                    },
                ]),
            );
            if let crate::VirAbiValue::Pointer { pointee, .. } = binding.value() {
                let object = self.object_access_facts(pointer_id, argument, *pointee, required)?;
                let mask = active_object_mask(&object);
                if !exports.arguments.contains(&argument) {
                    self.require_object_initialization(
                        &object,
                        &mask.possible_value_bytes,
                        InitializationRequirement::Initialized,
                    );
                    self.require_object_validity(&object, &mask.possible_value_bytes);
                }
            }
            if let crate::VirAbiValue::Slice { element, .. } = binding.value() {
                self.require_slice_argument(
                    pointer_id,
                    argument,
                    arguments[binding.parameter_slots()[1] as usize],
                    *element,
                )?;
            }
            let mut permission_results = binding.result_slots().to_vec();
            if abi.borrow_result_parameter() == Some(parameter_index) {
                if binding.interface().transfer == crate::VirInterfaceTransfer::BorrowShared {
                    let limits = self
                        .loan_context
                        .ok_or(TransferError::MissingLoanTransferContext)?
                        .limits;
                    if !self.require_alias_budget(loan_id, limits).is_proven()
                        && let Some(loan) = self.state.loan_mut(loan_id)
                    {
                        loan.set_activity(LoanActivity::MaybeActive);
                    }
                }
                let result_binding = &abi.results()[0];
                for (slot, input_slot) in result_binding
                    .result_slots()
                    .iter()
                    .zip(binding.parameter_slots())
                {
                    if abi.borrow_result().is_some_and(|relation| {
                        relation.projection != crate::BorrowProjection::Whole
                    }) && target.signature.results.get(*slot as usize)
                        != Some(&VirType::Permission)
                    {
                        continue;
                    }
                    plan.transfers.values.insert(
                        *slot as usize,
                        *self
                            .state
                            .value(arguments[*input_slot as usize])
                            .ok_or(TransferError::InvalidDerivedRange)?,
                    );
                    let input = arguments[*input_slot as usize];
                    if let Some(AbstractValue::U64(value)) = self.state.value(input)
                        && let Some(expression) = word_expression(&self.state, input, *value)
                    {
                        plan.transfers.words.insert(*slot as usize, expression);
                    }
                }
                permission_results.push(
                    *result_binding
                        .result_slots()
                        .last()
                        .ok_or(TransferError::InvalidDerivedRange)?,
                );
            }
            for slot in &permission_results {
                plan.transfers
                    .values
                    .insert(*slot as usize, AbstractValue::Permission(permission));
            }
            plan.borrowed_authority_results
                .push((loan_id, argument, permission_results));
            return Ok(true);
        }
        Ok(false)
    }

    // Moving a permission between SSA slots is not a memory access, but
    // handing its owner to another body permits writes and destruction.
    // Check the caller's loans before any summary or fallback takes over.
    fn moved_owner_loan_status(
        &self,
        pointer: AbstractPointer,
        permission: AbstractPermission,
    ) -> ObligationStatus {
        super::super::owner_loan_access_status(
            &self.state,
            LoanAccess {
                pointer,
                envelope: exact_abstract_range(permission.range()),
                range: permission.range(),
                required: AccessPermission::Write,
            },
            self.relation_limits,
            &self.relations,
        )
    }

    fn plan_call_move(
        &mut self,
        site: CallSite<'_>,
        binding: &crate::VirAbiBinding,
        exports: &PredicateExports,
        plan: &mut AbiPlan,
    ) -> Result<(), TransferError> {
        let CallSite {
            target, arguments, ..
        } = site;
        if binding.interface().transfer != crate::VirInterfaceTransfer::Move {
            return Ok(());
        }
        plan.moved_permission_slots.extend(
            binding
                .parameter_slots()
                .iter()
                .copied()
                .filter(|slot| {
                    target.signature.parameters.get(*slot as usize) == Some(&VirType::Permission)
                })
                .map(|slot| slot as usize),
        );
        if matches!(
            binding.value(),
            crate::VirAbiValue::Pointer { .. } | crate::VirAbiValue::Slice { .. }
        ) && (!self.state.loans().is_empty() || !self.state.loan_precision_losses().is_empty())
        {
            let [pointer_slot, .., permission_slot] = binding.parameter_slots() else {
                return Err(site.shape_error());
            };
            let pointer = pointer_fact(&self.state, arguments[*pointer_slot as usize])?;
            let argument = arguments[*permission_slot as usize];
            let permission = permission_fact(&self.state, argument)?;
            self.require(
                ResourceObligationKind::LoanCompatible {
                    loan: None,
                    permission: argument,
                    access: exact_abstract_range(permission.range()),
                    required: AccessPermission::Write,
                },
                self.moved_owner_loan_status(pointer, permission),
            );
        }
        if let crate::VirAbiValue::IndirectAggregate { access } = binding.value() {
            let [pointer_slot, permission_slot] = binding.parameter_slots() else {
                return Err(site.shape_error());
            };
            let pointer = *arguments
                .get(*pointer_slot as usize)
                .ok_or_else(|| site.shape_error())?;
            let permission = *arguments
                .get(*permission_slot as usize)
                .ok_or_else(|| site.shape_error())?;
            let object =
                self.object_access_facts(pointer, permission, *access, AccessPermission::Write)?;
            let mask = active_object_mask(&object);
            self.require(
                ResourceObligationKind::ObjectMoveSupported { access: *access },
                movable_object_status(self.memory, &object.shape),
            );
            self.require_active_variants(&object, &mask);
            self.require_object_initialization(
                &object,
                &mask.possible_value_bytes,
                InitializationRequirement::Initialized,
            );
            self.require_object_validity(&object, &mask.possible_value_bytes);
            self.require_object_resource_payloads(&object, &mask);
            for leaf in &mask.guaranteed_resource_leaves {
                if leaf.kind() == VirPointerKind::Raw {
                    continue;
                }
                let payload = object
                    .allocation
                    .as_ref()
                    .zip(object.pointer.offset_bytes().exact_value())
                    .and_then(|(allocation, base)| {
                        base.checked_add(leaf.bytes().start_bytes()).map(|offset| {
                            allocation
                                .resource_payload(ResourcePayloadKey::new(offset, leaf.access()))
                        })
                    });
                let offset = object
                    .pointer
                    .offset_bytes()
                    .exact_value()
                    .and_then(|base| base.checked_add(leaf.bytes().start_bytes()));
                let mut check = aggregate_payload_check(
                    &self.state,
                    self.memory,
                    leaf.access(),
                    payload.as_ref(),
                    object.allocation_id.zip(offset),
                    &exports.payloads,
                );
                if leaf.kind() == VirPointerKind::Own
                    && let Some(MovePathState::Available(payload)) = payload
                    && let AbstractProvenance::Known(allocation) = payload.pointer().provenance()
                {
                    // The storage check above covers the aggregate, not the
                    // allocation owned by this field.
                    check = super::super::combine_checks([
                        check,
                        (
                            self.moved_owner_loan_status(payload.pointer(), payload.permission()),
                            ResourceFailure::PayloadOwnership,
                        ),
                    ]);
                    plan.transfers.aggregate.insert(allocation);
                }
                self.obligations.push(ResourceObligation::aggregate(
                    ResourceObligationKind::AggregateAbiPayloadValid {
                        allocation: object.allocation_id,
                        offset_bytes: offset,
                        access: leaf.access(),
                    },
                    check,
                    self.source_span,
                ));
            }
        }
        Ok(())
    }

    pub(super) fn consume_call_inputs(
        &mut self,
        site: CallSite<'_>,
        plan: AbiPlan,
    ) -> Result<Transfers, TransferError> {
        let CallSite {
            target,
            results,
            arguments,
            ..
        } = site;
        let AbiPlan {
            borrowed_permission_slots,
            borrowed_authority_results,
            moved_permission_slots,
            mut transfers,
        } = plan;
        let mut permission_arguments = Vec::new();
        for (index, (&argument, &expected)) in arguments
            .iter()
            .zip(&target.signature.parameters)
            .enumerate()
        {
            ensure_fact_type(&self.state, argument, expected)?;
            if matches!(expected, VirType::Permission) {
                let permission = permission_fact(&self.state, argument)?;
                self.require(
                    ResourceObligationKind::PermissionAvailable {
                        permission: argument,
                    },
                    permission_availability_status(permission.availability()),
                );
                self.require(
                    ResourceObligationKind::LoanCompatible {
                        loan: match permission.authority() {
                            PermissionAuthority::Loan(loan) => Some(loan),
                            PermissionAuthority::Owner | PermissionAuthority::Unknown => None,
                        },
                        permission: argument,
                        access: exact_abstract_range(permission.range()),
                        required: AccessPermission::Read,
                    },
                    if borrowed_permission_slots.contains(&index) {
                        ObligationStatus::Proven
                    } else {
                        owner_authority_status(permission.authority())
                    },
                );
                for &previous in &permission_arguments {
                    self.require(
                        ResourceObligationKind::PermissionOperandsDistinct {
                            left: previous,
                            right: argument,
                        },
                        if previous == argument {
                            ObligationStatus::Refuted
                        } else {
                            ObligationStatus::Proven
                        },
                    );
                }
                permission_arguments.push(argument);
                if moved_permission_slots.contains(&index)
                    && let AbstractProvenance::Known(allocation) = permission.provenance()
                {
                    transfers.direct.insert(allocation);
                }
            }
        }

        for argument in permission_arguments.into_iter().collect::<BTreeSet<_>>() {
            mark_permission_consumed(&mut self.state, argument)?;
        }
        for (loan_id, argument, slots) in borrowed_authority_results {
            if let Some(loan) = self.state.loan_mut(loan_id) {
                loan.remove_authority(argument);
                for slot in slots {
                    loan.add_authority(results[slot as usize].id);
                }
            }
        }

        Ok(transfers)
    }
}
