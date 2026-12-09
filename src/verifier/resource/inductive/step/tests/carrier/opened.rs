use super::*;
use crate::verifier::ResourceObligationKind;

fn opened() -> (Fixture, InductiveResourceDefinition, ResourceState) {
    let (f, d, closed) = closed();
    let state = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    (f, d, state)
}
fn refold(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(s, 1),
        opening: s.inductive_opening(PredicateHolder(1)).unwrap(),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    }
}
fn finish(s: &ResourceState, holder: u32, tail: TailDisposition) -> StepEffect {
    StepEffect::Finish {
        holder: PredicateHolder(holder),
        instance: token(s, holder),
        opening: s.inductive_opening(PredicateHolder(holder)).unwrap(),
        tail,
    }
}
fn rejected_move(s: &ResourceState, f: &Fixture, source: VirValueId) {
    let result = instruction(
        s,
        f,
        VirInstruction::PermissionMove {
            result: VirValue {
                id: id(90),
                ty: VirType::Permission,
            },
            source,
        },
    );
    assert!(result.obligations().iter().any(|o| matches!(o.kind(),
        ResourceObligationKind::PredicateCarrierMovable { permission } if permission == source
    ) && !o.status().is_proven()));
    assert_eq!(result.state().predicates, s.predicates);
    assert_eq!(result.state().value(source), s.value(source));
    assert!(
        matches!(result.state().value(id(90)), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Consumed)
    );
}

#[test]
fn opened_moves_consume_every_old_source_and_refold_uses_only_the_current_one() {
    let (f, d, input) = opened();
    let effect = refold(&f, &input);
    let mut moved = input.clone();
    let mut source = f.head.permission;
    for target in [id(11), id(12)] {
        moved = permission_move(&moved, &f, source, target);
        assert_eq!(moved.value(target), input.value(f.head.permission));
        assert!(
            matches!(moved.value(source), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
        );
        assert_eq!(
            moved.inductive_opening(PredicateHolder(1)),
            input.inductive_opening(PredicateHolder(1))
        );
        assert_eq!(
            moved.inductive_direct_child(PredicateHolder(1)),
            input.inductive_direct_child(PredicateHolder(1))
        );
        let retry = instruction(
            &moved,
            &f,
            VirInstruction::PermissionMove {
                result: VirValue {
                    id: id(99),
                    ty: VirType::Permission,
                },
                source,
            },
        );
        assert!(retry.obligations().iter().any(|o| matches!(o.kind(), ResourceObligationKind::PermissionAvailable { permission } if permission == source) && !o.status().is_proven()));
        source = target;
    }
    let closed = run(&moved, &f, &d, &effect).unwrap();
    assert_eq!(binding(&closed, 1).unwrap().permission, id(12));
    assert!(
        matches!(closed.value(id(12)), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
    );
    let reopened = run(&closed, &f, &d, &open(&f, &closed)).unwrap();
    assert_eq!(reopened.value(id(12)), input.value(f.head.permission));
    assert_ne!(
        reopened.inductive_opening(PredicateHolder(1)),
        input.inductive_opening(PredicateHolder(1))
    );
    assert_eq!(
        run(&reopened, &f, &d, &effect),
        error(PredicateError::InvalidBinding)
    );
}

#[test]
fn cleanup_follows_the_moved_owner_and_old_consumption_never_proves_retirement() {
    let (f, d, input) = opened();
    let moved = permission_move(&input, &f, f.head.permission, id(11));
    let effect = finish(
        &moved,
        1,
        TailDisposition::Retain {
            holder: PredicateHolder(2),
        },
    );
    assert_eq!(
        run(&moved, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let freed = lifecycle::free(&moved, &f, binding(&moved, 1).unwrap());
    rejected_move(&freed, &f, id(11));
    let mut lost = freed.clone();
    lost.values.remove(&id(11));
    assert_eq!(
        run(&lost, &f, &d, &effect),
        error(PredicateError::OutstandingCleanup)
    );
    let done = run(&freed, &f, &d, &effect).unwrap();
    assert_eq!(done.predicate_instance_count(), 1);
    assert_eq!(token(&done, 2), token(&input, 2));
    assert_eq!(
        done.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
}

#[test]
fn edited_or_uninitialized_head_can_move_but_cannot_refold_until_repaired() {
    let (f, d, input) = opened();
    for invalid in 0..3 {
        let mut edited = input.clone();
        let allocation = edited.allocation_mut(AbstractAllocationId::new(0)).unwrap();
        match invalid {
            0 => allocation
                .forget_initialization(ByteRange::new(0, 8).unwrap())
                .unwrap(),
            1 => allocation
                .forget_validity(ByteRange::new(0, 8).unwrap())
                .unwrap(),
            _ => allocation.record_scalar_content(
                ByteRange::new(0, 8).unwrap(),
                VirMemoryAccess::core_u64(),
                AbstractValue::U64(U64Interval::exact(99)),
            ),
        }
        let moved = permission_move(&edited, &f, f.head.permission, id(11));
        assert!(run(&moved, &f, &d, &refold(&f, &moved)).is_err());
        let mut repaired = moved.clone();
        let allocation = repaired
            .allocation_mut(AbstractAllocationId::new(0))
            .unwrap();
        let range = ByteRange::new(0, 8).unwrap();
        allocation.mark_initialized(range).unwrap();
        allocation.mark_valid(range).unwrap();
        allocation.record_scalar_content(
            range,
            VirMemoryAccess::core_u64(),
            AbstractValue::U64(U64Interval::exact(41)),
        );
        assert!(run(&repaired, &f, &d, &refold(&f, &repaired)).is_ok());
        let freed = lifecycle::free(&moved, &f, binding(&moved, 1).unwrap());
        assert!(
            run(
                &freed,
                &f,
                &d,
                &finish(
                    &freed,
                    1,
                    TailDisposition::Retain {
                        holder: PredicateHolder(2)
                    }
                )
            )
            .is_ok()
        );
    }
}

#[test]
fn opened_moves_recheck_unique_live_owner_loans_and_storage_atomically() {
    let (f, _, input) = opened();
    for mutation in 0..9 {
        let mut state = input.clone();
        let expected = match mutation {
            0 => {
                state
                    .define_value(id(20), *state.value(f.head.permission).unwrap())
                    .unwrap();
                PredicateError::AliasedAuthority
            }
            1 => {
                state
                    .allocation_mut(AbstractAllocationId::new(0))
                    .unwrap()
                    .mark_dead();
                PredicateError::UnprovedRepresentation
            }
            2 => {
                state
                    .loan_precision_losses
                    .insert(LoanPrecisionLoss::ActiveLoanBudget);
                PredicateError::Borrowed
            }
            3..=5 => {
                let activity = [
                    LoanActivity::Active,
                    LoanActivity::Suspended,
                    LoanActivity::Ended,
                ][mutation - 3];
                state.loans.insert(
                    crate::VirLoanId::new(99),
                    AbstractLoan::new(
                        AbstractProvenance::Known(AbstractAllocationId::new(0)),
                        ByteRange::new(0, 24).unwrap(),
                        crate::VirLoanKind::Shared,
                        crate::VirBorrowRegionId::new(0),
                        None,
                        activity,
                    )
                    .with_authority(id(99)),
                );
                PredicateError::Borrowed
            }
            6 => {
                state
                    .allocation_mut(AbstractAllocationId::new(0))
                    .unwrap()
                    .set_resource_payload(
                        ResourcePayloadKey::new(0, f.node),
                        MovePathState::Unknown,
                    )
                    .unwrap();
                PredicateError::UnsupportedStorage
            }
            7 => {
                let AbstractValue::Permission(p) = *state.value(f.head.permission).unwrap() else {
                    panic!()
                };
                *state.value_mut(f.head.permission).unwrap() = AbstractValue::Permission(
                    p.with_availability(PermissionAvailability::MaybeConsumed),
                );
                PredicateError::MissingAuthority
            }
            _ => {
                *state.value_mut(f.head.pointer).unwrap() =
                    AbstractValue::Pointer(AbstractPointer::null());
                PredicateError::MissingAuthority
            }
        };
        let before = state.clone();
        assert_eq!(
            state.move_predicate_carrier(f.head.permission, id(90)),
            Err(expected)
        );
        assert_eq!(state, before);
        rejected_move(&state, &f, f.head.permission);
    }
}

#[test]
fn nested_child_retirement_does_not_prevent_moving_the_live_parent_for_cleanup() {
    let (f, d, closed, child_args, _) = nested();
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
    let opened = run(
        &outer,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(2),
            instance: token(&outer, 2),
            parameters: child_args,
            witnesses: vec![None, None],
            tail: PredicateHolder(3),
        },
    )
    .unwrap();
    let child = permission_move(&opened, &f, binding(&opened, 2).unwrap().permission, id(11));
    let freed = lifecycle::free(&child, &f, binding(&child, 2).unwrap());
    for invalidate in [false, true] {
        let mut freed = freed.clone();
        if invalidate {
            freed.forget_inductive_predicate_addresses(AbstractAllocationId::new(0));
        }
        assert_eq!(
            freed.predicates.inductive[&PredicateHolder(0)].stale,
            invalidate
        );
        let child_done = run(
            &freed,
            &f,
            &d,
            &finish(
                &freed,
                2,
                TailDisposition::Retain {
                    holder: PredicateHolder(3),
                },
            ),
        )
        .unwrap();
        let moved = permission_move(&child_done, &f, f.head.permission, id(12));
        assert_eq!(
            moved.inductive_opening(PredicateHolder(0)),
            outer.inductive_opening(PredicateHolder(0))
        );
        let freed = lifecycle::free(&moved, &f, binding(&moved, 0).unwrap());
        let done = run(
            &freed,
            &f,
            &d,
            &finish(&freed, 0, TailDisposition::Finished),
        )
        .unwrap();
        assert_eq!(done.predicate_instance_count(), 1);
        assert_eq!(token(&done, 3), token(&opened, 3));
    }
}

#[test]
fn projection_after_move_keeps_cleanup_on_the_current_carrier_only() {
    let (mut f, d, input) = opened();
    let moved = permission_move(&input, &f, f.head.permission, id(11));
    let renames = [
        (id(0), id(20)),
        (id(1), id(21)),
        (id(2), id(22)),
        (id(3), id(23)),
        (id(11), id(31)),
    ];
    let projected = moved.project_cfg_case(&renames).unwrap();
    renamed(&mut f, &renames);
    assert_eq!(binding(&projected, 1).unwrap().permission, id(31));
    let freed = lifecycle::free(&projected, &f, binding(&projected, 1).unwrap());
    assert!(
        run(
            &freed,
            &f,
            &d,
            &finish(
                &freed,
                1,
                TailDisposition::Retain {
                    holder: PredicateHolder(2)
                }
            )
        )
        .is_ok()
    );
    let dropped = moved.project_cfg_case(&renames[..4]).unwrap();
    assert_eq!(binding(&dropped, 1), None);
    assert_eq!(
        dropped.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
    assert_eq!(
        run(&dropped, &f, &d, &refold(&f, &dropped)),
        error(PredicateError::MissingAuthority)
    );
}
