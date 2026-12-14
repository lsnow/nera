use super::*;
use crate::{VirBorrowRegionId, VirLoanRange, VirOriginId};

fn setup() -> (
    ResourceState,
    VirLoanEffect,
    PredicateBinding,
    PredicateHolder,
) {
    let f = super::super::tests::fixture_with_suffix(
        "fn reference(n:&mut Node)->u64 { return n.value; }",
    );
    let reference = f
        .memory
        .types
        .iter()
        .find(|t| {
            matches!(
                t.kind,
                VirMemoryTypeKind::Pointer {
                    kind: crate::VirPointerKind::Reference,
                    ..
                }
            )
        })
        .map(|t| f.memory.access(t.id).unwrap())
        .unwrap();
    let d = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    let mut args = f.parameters.clone();
    args[0] = args[1];
    args[2] = args[3];
    let empty = transfer_empty(
        &f.state,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters: args,
            witnesses: vec![],
        },
    )
    .unwrap();
    let holder = PredicateHolder(1);
    let closed = transfer_step(
        &empty,
        &f.memory,
        &d,
        0,
        &StepEffect::Fold {
            holder,
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            head: f.head,
            tail: PredicateHolder(0),
            tail_instance: empty
                .inductive_predicate_instance(PredicateHolder(0))
                .unwrap()
                .id(),
        },
    )
    .unwrap();
    let effect = VirLoanEffect {
        loan: VirLoanId::new(0),
        kind: VirLoanKind::Mutable,
        region: VirBorrowRegionId::new(0),
        parent: None,
        source_pointer: f.head.pointer,
        source_permission: f.head.permission,
        reference,
        range: VirLoanRange {
            start_bytes: 0,
            end_bytes: 24,
        },
        origin: VirOriginId::new(0),
    };
    let before = closed.clone();
    let (_, mut formation) = closed
        .prepare_inductive_borrow(&f.memory, effect, f.node, 24)
        .unwrap();
    assert_eq!(closed, before);
    let binding = PredicateBinding {
        pointer: VirValueId::new(10),
        permission: VirValueId::new(11),
    };
    let head = formation.predicates.inductive[&holder]
        .construction
        .carrier()
        .unwrap();
    let pointer = head.pointer;
    let permission = loan_permission(head, effect.loan);
    formation
        .define_loan(
            effect.loan,
            AbstractLoan::new(
                pointer.provenance(),
                ByteRange::new(0, 24).unwrap(),
                effect.kind,
                effect.region,
                None,
                LoanActivity::Active,
            )
            .with_authority(binding.permission)
            .with_footprint(Some(MemoryFootprint {
                provenance: pointer.provenance(),
                access: f.node,
                stride_bytes: 24,
                range: AbstractByteRange::Exact(ByteRange::new(0, 24).unwrap()),
                envelope: ByteRange::new(0, 24).unwrap(),
            })),
        )
        .unwrap();
    formation
        .define_value(binding.pointer, AbstractValue::Pointer(pointer))
        .unwrap();
    formation
        .define_value(binding.permission, AbstractValue::Permission(permission))
        .unwrap();
    (formation, effect, binding, holder)
}

fn ending(effect: VirLoanEffect, binding: PredicateBinding) -> VirLoanEffect {
    VirLoanEffect {
        source_pointer: binding.pointer,
        source_permission: binding.permission,
        ..effect
    }
}

#[test]
fn exact_return_keeps_ids_children_and_both_capabilities_sealed() {
    let (mut state, effect, binding, holder) = setup();
    let children = state.predicates.sealed_inductive.clone();
    let id = state.predicates.inductive[&holder].id();
    state
        .seal_inductive_borrow(holder, effect, binding)
        .unwrap();
    assert!(state.predicate_references_loan(effect.loan));
    assert!(
        closed::check_transport(
            &state,
            &state.predicates.inductive[&holder],
            &mut LogicBudget::default()
        )
        .is_err()
    );
    let before = state.clone();
    let returned = state
        .end_inductive_borrow(ending(effect, binding))
        .unwrap()
        .unwrap();
    assert_eq!(state, before);
    assert_eq!(returned.predicates.inductive[&holder].id(), id);
    assert_eq!(returned.predicates.sealed_inductive, children);
    assert!(!returned.predicate_references_loan(effect.loan));
    assert_eq!(
        returned.loan(effect.loan).unwrap().activity(),
        LoanActivity::Ended
    );
    assert!(returned.loan(effect.loan).unwrap().authorities().is_empty());
    for slot in [effect.source_permission, binding.permission] {
        assert!(
            matches!(returned.value(slot), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
        );
    }
    closed::check_transport(
        &returned,
        &returned.predicates.inductive[&holder],
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert!(
        returned
            .end_inductive_borrow(ending(effect, binding))
            .is_none()
    );
}

#[test]
fn malformed_reservations_or_lost_responsibility_never_release_a_package() {
    for fault in 0..10 {
        let (mut state, effect, binding, holder) = setup();
        state
            .seal_inductive_borrow(holder, effect, binding)
            .unwrap();
        match fault {
            0 => state.predicates.sealed_inductive.clear(),
            1 => {
                state
                    .loan_mut(effect.loan)
                    .unwrap()
                    .add_authority(VirValueId::new(90));
            }
            2 => state
                .loan_mut(effect.loan)
                .unwrap()
                .set_activity(LoanActivity::Ended),
            3 => {
                state.values.insert(
                    binding.pointer,
                    AbstractValue::Pointer(AbstractPointer::null()),
                );
            }
            4 => {
                let head = state.predicates.inductive[&holder]
                    .construction
                    .carrier()
                    .unwrap();
                state.values.insert(
                    binding.permission,
                    AbstractValue::Permission(loan_permission(head, effect.loan)),
                );
            }
            5 => state.predicates.inductive.get_mut(&holder).unwrap().stale = true,
            6 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .construction
                    .carrier_mut()
                    .unwrap()
                    .borrowing
                    .as_mut()
                    .unwrap()
                    .effect
                    .range
                    .end_bytes -= 1
            }
            7 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .construction
                    .carrier_mut()
                    .unwrap()
                    .borrowing
                    .as_mut()
                    .unwrap()
                    .effect
                    .source_permission = binding.permission
            }
            8 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&holder)
                    .unwrap()
                    .construction
                    .carrier_mut()
                    .unwrap()
                    .borrowing
                    .as_mut()
                    .unwrap()
                    .effect
                    .reference = state.predicates.inductive[&holder]
                    .construction
                    .carrier()
                    .unwrap()
                    .pointer
                    .memory_access()
                    .unwrap()
            }
            9 => {
                let loan = state.loan(effect.loan).unwrap().clone();
                state.define_loan(VirLoanId::new(9), loan).unwrap();
            }
            _ => unreachable!(),
        }
        let before = state.clone();
        assert!(
            state
                .end_inductive_borrow(ending(effect, binding))
                .unwrap()
                .is_err(),
            "fault {fault}"
        );
        let parent = &state.predicates.inductive[&holder];
        assert!(
            state
                .inductive_borrow_address(
                    &parent.memory,
                    parent
                        .construction
                        .carrier()
                        .unwrap()
                        .pointer
                        .memory_access()
                        .unwrap(),
                    binding
                )
                .is_none()
        );
        assert_eq!(
            state, before,
            "fault {fault} must preserve every responsibility"
        );
    }
}

#[test]
fn outer_rejection_discards_a_successful_loan_seal_and_its_consumed_permissions() {
    let (mut state, effect, binding, holder) = setup();
    let before = state.clone();
    let result = state.try_update(|candidate| {
        candidate.seal_inductive_borrow(holder, effect, binding)?;
        candidate.check_inductive_borrow(holder)?;
        assert_ne!(*candidate, before);
        Err(PredicateError::OutstandingCleanup)
    });
    assert_eq!(result, Err(PredicateError::OutstandingCleanup));
    assert_eq!(state, before);
    state
        .seal_inductive_borrow(holder, effect, binding)
        .unwrap();
    assert!(state.check_inductive_borrow(holder).is_ok());
}

#[test]
fn mismatched_begin_and_end_are_atomic() {
    let (mut state, effect, binding, holder) = setup();
    let wrong = VirLoanEffect {
        kind: VirLoanKind::Shared,
        ..effect
    };
    let before = state.clone();
    assert!(state.seal_inductive_borrow(holder, wrong, binding).is_err());
    assert_eq!(state, before);
    state
        .seal_inductive_borrow(holder, effect, binding)
        .unwrap();
    let before = state.clone();
    for wrong in [
        VirLoanEffect {
            region: VirBorrowRegionId::new(5),
            ..ending(effect, binding)
        },
        VirLoanEffect {
            source_pointer: effect.source_pointer,
            ..ending(effect, binding)
        },
        VirLoanEffect {
            range: VirLoanRange {
                start_bytes: 0,
                end_bytes: 8,
            },
            ..ending(effect, binding)
        },
    ] {
        assert!(state.end_inductive_borrow(wrong).unwrap().is_err());
        assert_eq!(state, before);
    }
}
