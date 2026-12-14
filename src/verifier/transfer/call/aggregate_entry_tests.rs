use super::*;

#[test]
fn reference_entry_payloads_own_stored_loans_without_free_or_implicit_initialization() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "reference-entry.nera",
        include_str!("../../../../spec/cases/aggregate/owning-abi.nera"),
    ));
    let unit = output.vir().unwrap().as_unit();
    let access = unit
        .runtime
        .abis
        .functions
        .iter()
        .flat_map(|f| f.signature.parameters())
        .find_map(|b| match b.value() {
            crate::VirAbiValue::IndirectAggregate { access } => Some(*access),
            _ => None,
        })
        .unwrap();
    for mutability in [crate::VirMutability::Const, crate::VirMutability::Mutable] {
        // A memory-only schema fixture: no callable reference-field ABI is
        // admitted by changing these pointer kinds.
        let mut memory = unit.memory.clone();
        for ty in &mut memory.types {
            if let crate::VirMemoryTypeKind::Pointer {
                kind,
                mutability: mode,
                ..
            } = &mut ty.kind
                && *kind == VirPointerKind::Own
            {
                *kind = VirPointerKind::Reference;
                *mode = mutability;
            }
        }
        memory.assign_canonical_type_capabilities().unwrap();
        memory.validate().unwrap();
        let shape = memory.object_shape(access).unwrap();
        let storage = AbstractAllocationId::new(0);
        let pointer_id = VirValueId::new(0);
        let mut before = ResourceState::new();
        before
            .define_allocation(
                storage,
                AbstractAllocation::new_local(shape.size_bytes() + 8, shape.alignment()).unwrap(),
            )
            .unwrap();
        before
            .define_value(
                pointer_id,
                AbstractValue::Pointer(
                    AbstractPointer::new(
                        AbstractProvenance::Known(storage),
                        U64Interval::exact(8),
                        GuaranteedAlignment::new(shape.alignment()).unwrap(),
                    )
                    .with_memory_access(Some(access)),
                ),
            )
            .unwrap();
        let fields: BTreeMap<_, _> = shape
            .resource_leaves()
            .iter()
            .enumerate()
            .map(|(index, leaf)| {
                (
                    ResourcePayloadKey::new(leaf.bytes().start_bytes(), leaf.access()),
                    AggregateEntryLoan {
                        region: crate::VirBorrowRegionId::new(index as u32),
                        loan: crate::vir::interface_loan_id(3 + index as u32),
                        initialized: index == 0,
                    },
                )
            })
            .collect();
        assert_eq!(fields.len(), 2);
        let mut supplied = before.clone();
        assert!(
            install_aggregate_parameter_payloads(
                &mut supplied,
                &memory,
                pointer_id,
                access,
                &fields,
                |leaf| AbstractAllocationId::new(100 + leaf)
            )
            .unwrap()
        );
        for (index, (key, binding)) in fields.iter().enumerate() {
            let actual = ResourcePayloadKey::new(8 + key.offset_bytes(), key.access());
            let MovePathState::Available(payload) = supplied
                .allocation(storage)
                .unwrap()
                .resource_payload(actual)
            else {
                panic!("stored reference");
            };
            assert_eq!(
                aggregate_abi_payload_status(
                    &supplied,
                    &memory,
                    actual.access(),
                    &payload,
                    Some((storage, actual)),
                    true
                ),
                ObligationStatus::Proven
            );
            assert_eq!(
                aggregate_abi_payload_status(
                    &supplied,
                    &memory,
                    actual.access(),
                    &payload,
                    Some((storage, actual)),
                    false
                )
                .is_proven(),
                index == 0
            );
            assert_eq!(
                aggregate_abi_payload_status(
                    &supplied,
                    &memory,
                    actual.access(),
                    &payload,
                    None,
                    true
                ),
                ObligationStatus::Unknown
            );
            for mutation in 0..9 {
                let mut corrupt = supplied.clone();
                let mut bad = *payload;
                let permission = payload.permission();
                match mutation {
                    0 => corrupt
                        .loan_mut(binding.loan)
                        .unwrap()
                        .set_activity(LoanActivity::Ended),
                    1 => corrupt
                        .loan_mut(binding.loan)
                        .unwrap()
                        .add_authority(VirValueId::new(999)),
                    2 => {
                        bad = TypedResourcePayload::new(
                            payload.pointer(),
                            permission.with_authority(PermissionAuthority::Owner),
                        )
                    }
                    3 => {
                        bad = TypedResourcePayload::new(
                            payload.pointer(),
                            AbstractPermission::new(
                                permission.provenance(),
                                permission.range(),
                                permission.access(),
                                FreeCapability::Yes,
                            )
                            .with_authority(permission.authority()),
                        )
                    }
                    4 => {
                        bad = TypedResourcePayload::new(
                            payload.pointer(),
                            permission
                                .with_availability(super::super::PermissionAvailability::Consumed),
                        )
                    }
                    5 => {
                        bad = TypedResourcePayload::new(
                            payload.pointer(),
                            AbstractPermission::new(
                                permission.provenance(),
                                permission.range(),
                                if permission.access() == AccessPermission::Read {
                                    AccessPermission::Write
                                } else {
                                    AccessPermission::Read
                                },
                                FreeCapability::No,
                            )
                            .with_authority(permission.authority()),
                        )
                    }
                    6 => {
                        bad = TypedResourcePayload::new(
                            AbstractPointer::new(
                                payload.pointer().provenance(),
                                U64Interval::exact(1),
                                GuaranteedAlignment::one(),
                            )
                            .with_memory_access(payload.pointer().memory_access()),
                            permission,
                        )
                    }
                    7 => {
                        corrupt
                            .loan_mut(binding.loan)
                            .unwrap()
                            .move_stored_authority(
                                storage,
                                actual,
                                storage,
                                ResourcePayloadKey::new(actual.offset_bytes() + 1, actual.access()),
                            );
                    }
                    8 => {
                        bad = TypedResourcePayload::new(
                            payload
                                .pointer()
                                .with_domain(crate::VirPointerDomain::Restricted(
                                    AbstractByteRange::Exact(ByteRange::new(0, 0).unwrap()),
                                )),
                            permission,
                        )
                    }
                    _ => unreachable!(),
                }
                corrupt
                    .allocation_mut(storage)
                    .unwrap()
                    .set_resource_payload(actual, MovePathState::available(bad))
                    .unwrap();
                assert_eq!(
                    aggregate_abi_payload_status(
                        &corrupt,
                        &memory,
                        actual.access(),
                        &bad,
                        Some((storage, actual)),
                        true
                    ),
                    ObligationStatus::Refuted,
                    "mutation {mutation}"
                );
            }
            let pointee = payload.pointer().memory_access().unwrap();
            let allowed = BTreeSet::from([(storage, actual)]);
            let predicates = BTreeSet::from([AbstractAllocationId::new(100 + index as u32)]);
            let export_status = |state: &ResourceState, allowed: &BTreeSet<_>| {
                crate::verifier::borrow_interface::stored::stored_export_status(
                    state,
                    &memory,
                    binding.loan,
                    pointee,
                    allowed,
                    &predicates,
                )
            };
            assert_eq!(export_status(&supplied, &allowed), ObligationStatus::Proven);
            assert_eq!(
                export_status(&supplied, &BTreeSet::new()),
                ObligationStatus::Refuted
            );
            let wrong_leaf = BTreeSet::from([(
                storage,
                ResourcePayloadKey::new(actual.offset_bytes() + 1, actual.access()),
            )]);
            assert_eq!(
                export_status(&supplied, &wrong_leaf),
                ObligationStatus::Refuted
            );
            let mut duplicate = supplied.clone();
            let duplicate_storage = AbstractAllocationId::new(900);
            duplicate
                .define_allocation(
                    duplicate_storage,
                    AbstractAllocation::new_local(shape.size_bytes() + 8, shape.alignment())
                        .unwrap(),
                )
                .unwrap();
            duplicate
                .allocation_mut(duplicate_storage)
                .unwrap()
                .set_resource_payload(actual, MovePathState::available(*payload))
                .unwrap();
            assert_eq!(
                export_status(&duplicate, &allowed),
                ObligationStatus::Refuted
            );
            let mut ended = supplied.clone();
            ended
                .loan_mut(binding.loan)
                .unwrap()
                .set_activity(LoanActivity::Ended);
            assert_eq!(export_status(&ended, &allowed), ObligationStatus::Refuted);
            ended
                .loan_mut(binding.loan)
                .unwrap()
                .remove_stored_authority(storage, actual);
            assert_eq!(export_status(&ended, &allowed), ObligationStatus::Refuted);
            ended
                .allocation_mut(storage)
                .unwrap()
                .set_resource_payload(actual, MovePathState::Moved)
                .unwrap();
            assert_eq!(
                export_status(&ended, &BTreeSet::new()),
                ObligationStatus::Proven
            );
            // A stale SSA carrier is still a leak even after the loan says Ended.
            ended
                .define_value(
                    VirValueId::new(999),
                    AbstractValue::Permission(payload.permission()),
                )
                .unwrap();
            assert_eq!(
                export_status(&ended, &BTreeSet::new()),
                ObligationStatus::Refuted
            );
            assert_eq!(
                payload.permission().authority(),
                PermissionAuthority::Loan(binding.loan)
            );
            assert_eq!(payload.permission().free_capability(), FreeCapability::No);
            assert_eq!(
                payload.permission().access(),
                if mutability == crate::VirMutability::Const {
                    AccessPermission::Read
                } else {
                    AccessPermission::Write
                }
            );
            let loan = supplied.loan(binding.loan).unwrap();
            assert!(loan.authorities().contains(
                &crate::verifier::resource::AbstractLoanAuthority::stored(storage, actual)
            ));
            let allocation = supplied
                .allocation(AbstractAllocationId::new(100 + index as u32))
                .unwrap();
            assert_eq!(
                allocation.ownership(),
                crate::verifier::OwnershipState::Unowned
            );
            assert_eq!(
                allocation.initialization().initialized().is_empty(),
                index != 0
            );
            if index != 0 {
                assert!(allocation.initialization().uninitialized().is_empty());
            }
        }
        // Raw ABI fixture: canonical field IDs and actual hidden result
        // slots are checked without admitting this ABI to a validated unit.
        let function = unit
            .runtime
            .functions
            .iter()
            .find(|function| {
                unit.runtime
                    .abis
                    .function(function.id)
                    .unwrap()
                    .signature
                    .parameters()
                    .len()
                    == 3
            })
            .unwrap();
        let abi = &unit.runtime.abis.function(function.id).unwrap().signature;
        let accesses = abi
            .parameters()
            .iter()
            .map(|b| b.value().access().unwrap())
            .collect::<Vec<_>>();
        let planned = crate::vir::plan_parameter_reference_entries(&memory, &accesses).unwrap();
        let regions = crate::VirBorrowEnvironment::from_tables(
            planned
                .iter()
                .enumerate()
                .map(|(i, field)| crate::VirBorrowRegion {
                    id: crate::VirBorrowRegionId::new(i as u32),
                    owner: function.id,
                    origin: crate::VirBorrowRegionOrigin::ParameterField {
                        index: field.parameter,
                        slot: field.slot,
                    },
                    scope: crate::VirBorrowRegionScope::Function,
                    source_origin: crate::VirOriginId::new(0),
                })
                .collect(),
            vec![],
        );
        let mut inputs = vec![VirValueId::new(9998); abi.physical().parameters.len()];
        inputs[abi.results()[0].parameter_slots()[0] as usize] = pointer_id;
        let result = VirValueId::new(9997);
        let mut exported = supplied.clone();
        exported
            .define_value(
                result,
                AbstractValue::Permission(AbstractPermission::new(
                    AbstractProvenance::Known(storage),
                    AbstractByteRange::Exact(ByteRange::new(8, 8 + shape.size_bytes()).unwrap()),
                    AccessPermission::Write,
                    FreeCapability::No,
                )),
            )
            .unwrap();
        let predicates = BTreeSet::from([
            AbstractAllocationId::new(100),
            AbstractAllocationId::new(101),
        ]);
        let check = |state: &ResourceState| {
            crate::verifier::borrow_interface::stored::field_export_statuses(
                state,
                function.id,
                &regions,
                abi,
                &memory,
                &inputs,
                &[result],
                &predicates,
            )
            .unwrap()
        };
        let exported_statuses = check(&exported);
        for binding in fields.values() {
            assert_eq!(exported_statuses[&binding.loan], ObligationStatus::Proven);
        }
        if let Some(AbstractValue::Permission(permission)) = exported.value_mut(result) {
            permission.mark_consumed();
        }
        let rejected = check(&exported);
        for binding in fields.values() {
            assert_eq!(rejected[&binding.loan], ObligationStatus::Refuted);
        }
        // Restore through the parameter's own ABI return slot, with no
        // hidden result destination available. This is not an address alias.
        let parameter = &abi.parameters()[1];
        let mut parameter_inputs = vec![VirValueId::new(9998); abi.physical().parameters.len()];
        parameter_inputs[parameter.parameter_slots()[0] as usize] = pointer_id;
        let mut parameter_results = vec![VirValueId::new(9998); abi.physical().results.len()];
        parameter_results[parameter.result_slots()[0] as usize] = result;
        let root_permission = AbstractPermission::new(
            AbstractProvenance::Known(storage),
            AbstractByteRange::Exact(ByteRange::new(8, 8 + shape.size_bytes()).unwrap()),
            AccessPermission::Write,
            FreeCapability::No,
        );
        let mut in_place = supplied.clone();
        in_place
            .define_value(result, AbstractValue::Permission(root_permission))
            .unwrap();
        let check_in_place = |state: &ResourceState| {
            crate::verifier::borrow_interface::stored::field_export_statuses(
                state,
                function.id,
                &regions,
                abi,
                &memory,
                &parameter_inputs,
                &parameter_results,
                &predicates,
            )
            .unwrap()
        };
        for binding in fields.values() {
            assert_eq!(
                check_in_place(&in_place)[&binding.loan],
                ObligationStatus::Proven
            );
        }
        for mutation in 0..5 {
            let bad_permission = match mutation {
                0 => root_permission
                    .with_availability(super::super::PermissionAvailability::Consumed),
                1 => AbstractPermission::new(
                    root_permission.provenance(),
                    AbstractByteRange::Exact(ByteRange::new(8, 9).unwrap()),
                    AccessPermission::Write,
                    FreeCapability::No,
                ),
                2 => AbstractPermission::new(
                    AbstractProvenance::Known(AbstractAllocationId::new(900)),
                    root_permission.range(),
                    AccessPermission::Write,
                    FreeCapability::No,
                ),
                3 => AbstractPermission::new(
                    root_permission.provenance(),
                    root_permission.range(),
                    AccessPermission::Read,
                    FreeCapability::No,
                ),
                4 => root_permission.with_authority(PermissionAuthority::Loan(
                    fields.values().next().unwrap().loan,
                )),
                _ => unreachable!(),
            };
            let mut bad = in_place.clone();
            *bad.value_mut(result).unwrap() = AbstractValue::Permission(bad_permission);
            for binding in fields.values() {
                assert_eq!(
                    check_in_place(&bad)[&binding.loan],
                    ObligationStatus::Refuted
                );
            }
        }
        let existing = supplied.clone();
        assert!(
            !install_aggregate_parameter_payloads(
                &mut supplied,
                &memory,
                pointer_id,
                access,
                &fields,
                |leaf| AbstractAllocationId::new(200 + leaf)
            )
            .unwrap()
        );
        assert_eq!(supplied, existing);
        for collision in [false, true] {
            let mut broken_fields = fields.clone();
            if !collision {
                let first = broken_fields.values().next().unwrap().loan;
                broken_fields.values_mut().last().unwrap().loan = first;
            }
            let mut broken = before.clone();
            assert!(
                install_aggregate_parameter_payloads(
                    &mut broken,
                    &memory,
                    pointer_id,
                    access,
                    &broken_fields,
                    |leaf| if collision && leaf == 1 {
                        storage
                    } else {
                        AbstractAllocationId::new(100 + leaf)
                    }
                )
                .is_err()
            );
            assert_eq!(broken, before);
        }
    }
}

#[test]
fn aggregate_payload_installation_is_atomic_and_preserves_existing_owners() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "aggregate-entry.nera",
        include_str!("../../../../spec/cases/aggregate/owning-abi.nera"),
    ));
    let unit = output.vir().unwrap().as_unit();
    let access = unit
        .runtime
        .abis
        .functions
        .iter()
        .flat_map(|f| f.signature.parameters())
        .find_map(|b| match b.value() {
            crate::VirAbiValue::IndirectAggregate { access } => Some(*access),
            _ => None,
        })
        .unwrap();
    let layout = unit.memory.layout(access.layout).unwrap();
    let storage = AbstractAllocationId::new(0);
    let pointer = VirValueId::new(0);
    let make = |size| {
        let mut state = ResourceState::new();
        if let Some(size) = size {
            state
                .define_allocation(
                    storage,
                    AbstractAllocation::new_local(size, layout.alignment).unwrap(),
                )
                .unwrap();
        }
        state
            .define_value(
                pointer,
                AbstractValue::Pointer(
                    AbstractPointer::new(
                        AbstractProvenance::Known(storage),
                        U64Interval::exact(0),
                        GuaranteedAlignment::new(layout.alignment).unwrap(),
                    )
                    .with_memory_access(Some(access)),
                ),
            )
            .unwrap();
        state
    };
    for size in [None, Some(8)] {
        let mut state = make(size);
        let before = state.clone();
        assert!(
            !install_aggregate_abi_payloads(&mut state, &unit.memory, pointer, access, |index| {
                AbstractAllocationId::new(index + 1)
            })
            .unwrap()
        );
        assert_eq!(state, before);
    }
    let mut state = make(Some(layout.size_bytes));
    let before = state.clone();
    // The second allocation collides after the first was introduced.
    assert!(
        install_aggregate_abi_payloads(&mut state, &unit.memory, pointer, access, |_| {
            AbstractAllocationId::new(1)
        })
        .is_err()
    );
    assert_eq!(state, before);
    assert!(
        install_aggregate_abi_payloads(&mut state, &unit.memory, pointer, access, |index| {
            AbstractAllocationId::new(index + 1)
        })
        .unwrap()
    );
    let initialized = state.clone();
    assert!(
        !install_aggregate_abi_payloads(&mut state, &unit.memory, pointer, access, |index| {
            AbstractAllocationId::new(index + 10)
        })
        .unwrap()
    );
    assert_eq!(state, initialized);
}
