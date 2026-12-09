use super::*;
mod transport;
use crate::{VirObjectDestinationMode, VirObjectSourceMode};

#[test]
fn opaque_parameter_roundtrips_a_real_owner_field_without_exposing_its_tail() {
    use crate::verifier::resource::inductive::boundary::{assume_parameter, return_parameter};
    let (f, d, input, mut parameters, head) = super::super::opaque::frame();
    let (opaque, assumption) = assume_parameter(
        &input,
        &f.memory,
        &d,
        PredicateHolder(1),
        &parameters,
        head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    let input = local(&opaque, &f, 20);
    let stored = checked(&input, &f, put(&f, 20, head));
    assert_eq!(
        stored.predicates.inductive[&PredicateHolder(1)].branch(),
        None
    );
    assert_eq!(
        return_parameter(
            &stored,
            &assumption,
            PredicateHolder(1),
            &parameters,
            &mut LogicBudget::default()
        ),
        error(PredicateError::UnsupportedStorage)
    );
    let taken = checked(&stored, &f, take(&f, 20, 30));
    assert_failed_take(&taken, &f, 20, 40);
    parameters[0].id = id(30);
    let returned = return_parameter(
        &taken,
        &assumption,
        PredicateHolder(1),
        &parameters,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(
        returned.value(id(31)),
        input
            .value(head.permission)
            .map(|v| {
                let AbstractValue::Permission(p) = *v else {
                    panic!()
                };
                AbstractValue::Permission(p.with_availability(PermissionAvailability::Available))
            })
            .as_ref()
    );
    assert!(returned.predicates.inductive.is_empty());
    assert!(returned.predicates.sealed_inductive.is_empty());
}

fn slot_shape(f: &Fixture) -> (VirMemoryAccess, crate::VirFieldId, VirMemoryAccess) {
    for ty in &f.memory.types {
        if let VirMemoryTypeKind::Struct { fields } = &ty.kind
            && fields.len() == 1
        {
            let field = f.memory.field(fields[0]).unwrap();
            if matches!(f.memory.kind(field.ty), Some(VirMemoryTypeKind::Pointer { kind: crate::VirPointerKind::Own, pointee, .. }) if *pointee == f.node.ty)
            {
                return (
                    VirMemoryAccess::new(ty.id, ty.layout),
                    fields[0],
                    VirMemoryAccess::new(field.ty, f.memory.types[field.ty.index()].layout),
                );
            }
        }
    }
    panic!("Carrier schema")
}
fn value(n: u32, ty: VirType) -> VirValue {
    VirValue { id: id(n), ty }
}
fn checked(s: &ResourceState, f: &Fixture, op: VirInstruction) -> ResourceState {
    let result = instruction(s, f, op);
    assert!(
        result.all_obligations_proven(),
        "{:?}",
        result.obligations()
    );
    assert!(result.state().path_condition().is_reachable());
    result.state().clone()
}
// A real struct field, with ordinary local storage and field projection.
fn local(s: &ResourceState, f: &Fixture, base: u32) -> ResourceState {
    let (owner, field, access) = slot_shape(f);
    let state = checked(
        s,
        f,
        VirInstruction::LocalStorage {
            pointer_result: value(base, VirType::Pointer { access: owner }),
            permission_result: value(base + 1, VirType::Permission),
            access: owner,
        },
    );
    checked(
        &state,
        f,
        VirInstruction::FieldAddress {
            result: value(base + 2, VirType::Pointer { access }),
            base: id(base),
            field,
            owner,
            field_access: access,
            offset_bytes: 0,
        },
    )
}
fn put(f: &Fixture, base: u32, head: PredicateBinding) -> VirInstruction {
    VirInstruction::ResourceInitialize {
        destination: id(base + 2),
        destination_permission: id(base + 1),
        value: head.pointer,
        value_permission: head.permission,
        access: slot_shape(f).2,
    }
}
fn take(f: &Fixture, base: u32, out: u32) -> VirInstruction {
    VirInstruction::ResourceTake {
        pointer_result: value(out, VirType::Pointer { access: f.node }),
        permission_result: value(out + 1, VirType::Permission),
        source: id(base + 2),
        source_permission: id(base + 1),
        access: slot_shape(f).2,
    }
}
fn location(s: &ResourceState, holder: u32) -> (AbstractAllocationId, ResourcePayloadKey) {
    s.predicates.inductive[&PredicateHolder(holder)]
        .construction
        .step()
        .unwrap()
        .storage
        .unwrap()
}
fn assert_failed_take(s: &ResourceState, f: &Fixture, base: u32, out: u32) {
    let result = instruction(s, f, take(f, base, out));
    assert!(!result.all_obligations_proven());
    assert!(result.obligations().iter().any(|o| matches!(
        o.kind(),
        crate::verifier::ResourceObligationKind::ResourcePayloadAvailable { .. }
    ) && !o.status().is_proven()));
}

#[test]
fn closed_and_open_heads_roundtrip_real_owner_fields_without_copying_authority() {
    for opened in [false, true] {
        let (mut f, d, closed) = closed();
        let input = if opened {
            run(&closed, &f, &d, &open(&f, &closed)).unwrap()
        } else {
            closed
        };
        let input = local(&input, &f, 20);
        let stored = checked(&input, &f, put(&f, 20, f.head));
        assert_eq!(token(&stored, 1), token(&input, 1));
        assert_eq!(
            stored.inductive_opening(PredicateHolder(1)),
            input.inductive_opening(PredicateHolder(1))
        );
        assert_eq!(binding(&stored, 1), None);
        assert_eq!(
            stored.check_predicate_boundary(&[]),
            Err(PredicateError::OutstandingCleanup)
        );
        let (allocation, key) = location(&stored, 1);
        let MovePathState::Available(payload) =
            stored.allocation(allocation).unwrap().resource_payload(key)
        else {
            panic!()
        };
        assert_eq!(
            payload.permission().availability(),
            PermissionAvailability::Consumed
        );
        assert!(!instruction(&stored, &f, put(&f, 20, f.head)).all_obligations_proven());
        let taken = checked(&stored, &f, take(&f, 20, 30));
        assert_failed_take(&taken, &f, 20, 40);
        assert_eq!(
            binding(&taken, 1),
            Some(PredicateBinding {
                pointer: id(30),
                permission: id(31)
            })
        );
        let AbstractValue::Permission(p) = *taken.value(id(31)).unwrap() else {
            panic!()
        };
        assert_eq!(
            p.availability(),
            if opened {
                PermissionAvailability::Available
            } else {
                PermissionAvailability::Consumed
            }
        );
        f.parameters[0].id = id(30);
        let active = if opened {
            taken
        } else {
            run(&taken, &f, &d, &open(&f, &taken)).unwrap()
        };
        let freed = lifecycle::free(&active, &f, binding(&active, 1).unwrap());
        let done = run(
            &freed,
            &f,
            &d,
            &StepEffect::Finish {
                holder: PredicateHolder(1),
                instance: token(&freed, 1),
                opening: freed.inductive_opening(PredicateHolder(1)).unwrap(),
                tail: TailDisposition::Retain {
                    holder: PredicateHolder(2),
                },
            },
        )
        .unwrap();
        assert_eq!(done.predicate_instance_count(), 1);
    }
}

#[test]
fn stored_head_cannot_be_dropped_or_recreated_after_storage_identity_loss() {
    let (f, _, input) = closed();
    let input = local(&input, &f, 20);
    let mut stored = checked(&input, &f, put(&f, 20, f.head));
    stored
        .define_value(id(99), AbstractValue::Bool(AbstractBool::True))
        .unwrap();
    let (allocation, _) = location(&stored, 1);
    let drop = instruction(
        &stored,
        &f,
        VirInstruction::ObjectDrop {
            pointer: id(20),
            permission: id(21),
            access: slot_shape(&f).0,
            condition: id(99),
        },
    );
    assert!(!drop.all_obligations_proven());
    let mut lost = stored.clone();
    let old = lost.allocations.remove(&allocation).unwrap();
    assert_eq!(
        lost.define_allocation(allocation, old),
        Err(ResourceStateDefinitionError::AllocationInstanceStillReferenced(allocation))
    );
    assert_failed_take(&lost, &f, 20, 30);
    assert_eq!(location(&lost, 1), location(&stored, 1));
}

#[test]
fn forged_payload_and_duplicate_storage_claims_never_restore_a_carrier() {
    let (f, _, input) = closed();
    let input = local(&input, &f, 20);
    let stored = checked(&input, &f, put(&f, 20, f.head));
    let (allocation, key) = location(&stored, 1);
    let MovePathState::Available(payload) =
        stored.allocation(allocation).unwrap().resource_payload(key)
    else {
        panic!()
    };
    for mutation in 0..5 {
        let mut broken = stored.clone();
        match mutation {
            0 => {
                broken
                    .allocation_mut(allocation)
                    .unwrap()
                    .set_resource_payload(key, MovePathState::Unknown)
                    .unwrap();
            }
            1 => {
                broken
                    .allocation_mut(allocation)
                    .unwrap()
                    .set_resource_payload(
                        key,
                        MovePathState::available(TypedResourcePayload::new(
                            AbstractPointer::null(),
                            payload.permission(),
                        )),
                    )
                    .unwrap();
            }
            2 => {
                broken.predicates.inductive.insert(
                    PredicateHolder(8),
                    broken.predicates.inductive[&PredicateHolder(1)].clone(),
                );
            }
            3 => {
                broken
                    .define_value(id(30), AbstractValue::Pointer(payload.pointer()))
                    .unwrap();
            }
            _ => {
                broken
                    .allocation_mut(allocation)
                    .unwrap()
                    .set_resource_payload(
                        key,
                        MovePathState::available(TypedResourcePayload::new(
                            payload.pointer(),
                            payload
                                .permission()
                                .with_availability(PermissionAvailability::Available),
                        )),
                    )
                    .unwrap();
            }
        }
        let before = broken.clone();
        assert!(
            broken
                .take_inductive_carrier(
                    allocation,
                    key,
                    *payload,
                    PredicateBinding {
                        pointer: id(30),
                        permission: id(31)
                    }
                )
                .is_err()
        );
        assert_eq!(broken, before);
        if mutation != 3 {
            assert_failed_take(&broken, &f, 20, 30);
        }
    }
}

#[test]
fn whole_struct_move_and_ssa_projection_preserve_the_exact_storage_location() {
    let (mut f, d, input) = closed();
    let input = local(&local(&input, &f, 20), &f, 40);
    let stored = checked(&input, &f, put(&f, 20, f.head));
    let moved = checked(
        &stored,
        &f,
        VirInstruction::ObjectTransfer {
            destination: id(40),
            destination_permission: id(41),
            source: id(20),
            source_permission: id(21),
            access: slot_shape(&f).0,
            destination_mode: VirObjectDestinationMode::Initialize,
            source_mode: VirObjectSourceMode::Move,
        },
    );
    assert_ne!(location(&moved, 1), location(&stored, 1));
    assert_failed_take(&moved, &f, 20, 30);
    let renames: Vec<_> = [0, 1, 2, 3, 40, 41, 42]
        .into_iter()
        .map(|n| (id(n), id(n)))
        .collect();
    let projected = moved.project_cfg_case(&renames).unwrap();
    let taken = checked(&projected, &f, take(&f, 40, 30));
    f.parameters[0].id = id(30);
    assert!(run(&taken, &f, &d, &open(&f, &taken)).is_ok());
}

#[test]
fn nested_tail_keeps_its_hidden_field_until_the_parent_opens() {
    let (f, d, nested, child_args, _) = nested();
    let outer = run(
        &nested,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&nested, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    let outer = local(&outer, &f, 20);
    let stored = checked(&outer, &f, put(&f, 20, binding(&outer, 2).unwrap()));
    let closed = run(
        &stored,
        &f,
        &d,
        &StepEffect::Refold {
            holder: PredicateHolder(0),
            instance: token(&stored, 0),
            opening: stored.inductive_opening(PredicateHolder(0)).unwrap(),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    // A sealed tail must still own a real payload when its parent opens.
    let (container, key) = location(&stored, 2);
    for missing_payload in [false, true] {
        let mut broken = closed.clone();
        let allocation = broken.allocation_mut(container).unwrap();
        if missing_payload {
            allocation
                .set_resource_payload(key, MovePathState::Moved)
                .unwrap();
        } else {
            allocation.set_liveness(LivenessState::Dead);
        }
        assert_eq!(
            run(
                &broken,
                &f,
                &d,
                &StepEffect::Unfold {
                    holder: PredicateHolder(0),
                    instance: token(&broken, 0),
                    parameters: f.parameters.clone(),
                    witnesses: vec![None, None],
                    tail: PredicateHolder(2),
                }
            ),
            error(PredicateError::MissingAuthority)
        );
    }
    assert_failed_take(&closed, &f, 20, 30);
    let outer = run(
        &closed,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&closed, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    let taken = checked(&outer, &f, take(&f, 20, 30));
    let mut args = child_args;
    args[0].id = id(30);
    assert!(
        run(
            &taken,
            &f,
            &d,
            &StepEffect::Unfold {
                holder: PredicateHolder(2),
                instance: token(&taken, 2),
                parameters: args,
                witnesses: vec![None, None],
                tail: PredicateHolder(3),
            }
        )
        .is_ok()
    );
}

#[test]
fn opened_store_rejects_aliases_and_take_rechecks_outstanding_loans() {
    let (f, d, closed) = closed();
    let opened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    let input = local(&opened, &f, 20);
    let mut aliased = input.clone();
    aliased
        .define_value(id(90), *input.value(f.head.permission).unwrap())
        .unwrap();
    let result = instruction(&aliased, &f, put(&f, 20, f.head));
    assert!(result.obligations().iter().any(|o| matches!(
        o.kind(),
        crate::verifier::ResourceObligationKind::PredicateCarrierMovable { .. }
    ) && !o.status().is_proven()));
    assert_eq!(result.state().predicates, aliased.predicates);
    let mut input = input;
    input
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .forget_initialization(ByteRange::new(0, 8).unwrap())
        .unwrap();
    let stored = checked(&input, &f, put(&f, 20, f.head));
    let mut borrowed = stored.clone();
    borrowed
        .loan_precision_losses
        .insert(LoanPrecisionLoss::ActiveLoanBudget);
    let result = instruction(&borrowed, &f, take(&f, 20, 30));
    assert!(!result.all_obligations_proven());
    assert_eq!(result.state().predicates, borrowed.predicates);
    let taken = checked(&stored, &f, take(&f, 20, 30));
    let freed = lifecycle::free(&taken, &f, binding(&taken, 1).unwrap());
    assert!(
        run(
            &freed,
            &f,
            &d,
            &StepEffect::Finish {
                holder: PredicateHolder(1),
                instance: token(&freed, 1),
                opening: freed.inductive_opening(PredicateHolder(1)).unwrap(),
                tail: TailDisposition::Retain {
                    holder: PredicateHolder(2)
                },
            }
        )
        .is_ok()
    );
}
