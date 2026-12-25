use super::{composition::program, *};
use VirExecutionErrorKind as Fault;
use VirInstruction as I;
use VirPredicateActionKind as A;
use nera::predicate_logic::inductive::{AddressRelation, InductiveTerm as Term};

#[test]
fn positioned_owners_round_trip_through_real_cfg_and_erase_all_debts() {
    for (width, parents) in [
        (2, &[(0, 1), (0, 2), (2, 1)][..]),
        (2, &[]),
        (1, &[(0, 1), (1, 1)]),
        (2, &[(0, 2)]),
        (3, &[(0, 2), (0, 3), (0, 1), (1, 3)]),
        (4, &[(0, 4), (0, 1), (1, 3), (3, 2), (2, 1)]),
    ] {
        let vir = program(width, parents).into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{:?}",
            report.diagnostics().first()
        );
        assert!(report.trust_report().entries().is_empty());
        let main = &report.functions()[&unit.runtime().functions[0].id];
        assert_eq!(main.summary().state, SummaryState::Closed);
        let exit = main.cfg().returns()[0].state();
        assert_eq!(exit.predicate_instance_count(), 0);
        assert_eq!(exit.allocations().len(), parents.len() + 1);
        assert!(exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
        let execution = interpret(unit.runtime()).unwrap();
        assert_eq!(execution.values(), [VirRuntimeValue::U64(42)]);
        eprintln!(
            "{width} {parents:?}: {} cfg, {} steps",
            main.cfg().obligations().len(),
            execution.steps()
        );
    }
}

fn pair() -> VirUnit {
    program(2, &[(0, 1), (0, 2)])
}

#[test]
fn declarations_require_independent_typed_descent_and_no_slot_for_a_back_link() {
    for case in 0..5 {
        let mut raw = pair();
        let Some(PredicateBody::Inductive(body)) =
            &mut raw.specs.predicates_mut()[0].representation
        else {
            panic!()
        };
        match case {
            0 => body.step.children[1] = body.step.children[0].clone(),
            1 => body.step.children[1][2] = Term::Parameter(2),
            2 => body.step.children[1][1] = Term::Parameter(0),
            3 => {
                let op = raw.runtime.functions[0].blocks[0]
                    .instructions
                    .iter_mut()
                    .find(|o| matches!(o.instruction, I::PermissionAttachAt { .. }))
                    .unwrap();
                let I::PermissionAttachAt { field, .. } = &mut op.instruction else {
                    panic!()
                };
                *field = 0;
            }
            _ => {
                let A::Compose { children, .. } = &mut raw.specs.predicate_actions_mut()[0].kind
                else {
                    panic!()
                };
                children.pop();
            }
        }
        let err = raw.validate().unwrap_err();
        if case == 4 {
            assert_eq!(
                err.kind(),
                &VirValidationErrorKind::InvalidPredicateAction(0)
            );
        } else {
            assert_eq!(
                err.kind(),
                &VirValidationErrorKind::InvalidPredicate(VirPredicateId::new(0))
            );
        }
    }
}

#[test]
fn no_base_substitution_swapped_sibling_or_wrong_parent_can_seal_a_group() {
    for case in 0..6 {
        let mut raw = pair();
        let id = match case {
            0..=2 => 2,
            3 => 1,
            4 => 0,
            _ => 3,
        };
        let a = &mut raw.specs.predicate_actions_mut()[id];
        let site = a.location;
        let A::Compose {
            arguments,
            children,
            ..
        } = &mut a.kind
        else {
            panic!()
        };
        match case {
            0 => children.swap(0, 1),
            1 => children[1] = children[0],
            2 => children[1] = None,
            3 => arguments[2] = arguments[1],
            4 => {
                let Some(PredicateBody::Inductive(body)) =
                    &mut raw.specs.predicates_mut()[0].representation
                else {
                    panic!()
                };
                // Base is reached but its additional equality is false.
                body.base.relations.push(AddressRelation {
                    left: Term::Parameter(2),
                    right: Term::Parameter(1),
                    equal: true,
                });
            }
            _ => children.swap(0, 1),
        }
        let vir = raw.into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0());
        let f = &report.functions()[&site.function()];
        assert!(
            f.cfg().obligations().iter().any(|o| o.location() == site
                && o.obligation().status() == Unknown
                && o.obligation().kind() == K::PredicateActionValid { action: id as u32 }),
            "case {case}: {:?}",
            report.diagnostics().first()
        );
        // All mutations are in the erased proof requests. A successful
        // execution is not evidence for even the first constructor.
        assert_eq!(run(&vir), 42);
    }
}

#[test]
fn removing_one_slot_does_not_make_the_parent_freeable_or_pay_the_sibling_debt() {
    let mut raw = pair();
    let ops = &mut raw.runtime.functions[0].blocks[0].instructions;
    let I::Allocate {
        pointer_result,
        permission_result,
        ..
    } = ops
        .iter()
        .find(|op| matches!(op.instruction, I::Allocate { .. }))
        .unwrap()
        .instruction
    else {
        panic!()
    };
    let get = ops
        .iter()
        .position(|op| matches!(op.instruction, I::PermissionDetachAt { .. }))
        .unwrap();
    let attempted = &mut ops[get + 1];
    assert!(matches!(
        attempted.instruction,
        I::PermissionAttachAt { .. }
    ));
    let span = attempted.source_span;
    attempted.instruction = I::Free {
        pointer: pointer_result.id,
        permission: permission_result.id,
    };
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    let f = &report.functions()[&unit.runtime().functions[0].id];
    assert!(
        f.cfg()
            .obligations()
            .iter()
            .any(|o| o.obligation().source_span() == span
                && o.obligation().status() == Refuted
                && o.obligation().kind()
                    == K::PermissionAvailable {
                        permission: permission_result.id
                    })
    );
    let fault = interpret(unit.runtime()).unwrap_err();
    assert_eq!(fault.source_span(), span);
    assert_eq!(
        fault.kind(),
        &Fault::AllocationContainsResourcePayload { allocation: 0 }
    );

    let mut raw = pair();
    let ops = &mut raw.runtime.functions[0].blocks[0].instructions;
    let free = ops
        .iter_mut()
        .find(|op| matches!(op.instruction, I::Free { .. }))
        .unwrap();
    let I::Free { pointer, .. } = free.instruction else {
        panic!()
    };
    free.instruction = I::Constant {
        result: VirValue {
            id: VirValueId::new(5000),
            ty: VirType::U64,
        },
        value: VirConstant::U64(0),
    };
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    let main = &unit.runtime().functions[0];
    let f = &report.functions()[&main.id];
    let at = main.blocks[0].terminator.source_span;
    assert!(
        f.cfg()
            .obligations()
            .iter()
            .any(|o| o.obligation().source_span() == at
                && o.obligation().status() == Refuted
                && o.obligation().kind()
                    == K::OwnershipConserved {
                        allocation: AbstractAllocationId::VirAllocationSite(pointer)
                    })
    );
}

#[test]
fn dynamic_positions_never_recover_by_address_or_spend_one_token_twice() {
    for case in 0..7 {
        let mut raw = pair();
        let ops = &mut raw.runtime.functions[0].blocks[0].instructions;
        let positions = ops
            .iter()
            .enumerate()
            .filter_map(|(i, o)| {
                matches!(
                    o.instruction,
                    I::PermissionAttachAt { .. } | I::PermissionDetachAt { .. }
                )
                .then_some(i)
            })
            .collect::<Vec<_>>();
        let [r, l, get, put, ..] = positions[..] else {
            panic!()
        };
        let I::PermissionAttachAt {
            parent,
            child: right,
            ..
        } = ops[r].instruction
        else {
            panic!()
        };
        let I::PermissionAttachAt { child: left, .. } = ops[l].instruction else {
            panic!()
        };
        let I::PermissionDetachAt {
            pointer, result, ..
        } = ops[get].instruction
        else {
            panic!()
        };
        let at = match case {
            0 => {
                ops[l].instruction = I::PermissionAttachAt {
                    parent,
                    child: left,
                    field: 2,
                };
                l
            }
            1 => {
                ops[get].instruction = I::PermissionDetachAt {
                    parent,
                    pointer,
                    field: 2,
                    result,
                };
                get
            }
            2 => {
                ops[l].instruction = I::PermissionAttachAt {
                    parent,
                    child: right,
                    field: 1,
                };
                l
            }
            3 => {
                ops[put].instruction = I::PermissionDetachAt {
                    parent,
                    pointer,
                    field: 1,
                    result: VirValue {
                        id: VirValueId::new(5000),
                        ty: VirType::Permission,
                    },
                };
                put
            }
            4 => {
                ops[put].instruction = I::PermissionAttachAt {
                    parent,
                    child: left,
                    field: 1,
                };
                put
            }
            5 => {
                ops[r].instruction = I::PermissionAttachAt {
                    parent,
                    child: left,
                    field: 2,
                };
                ops[l].instruction = I::PermissionAttachAt {
                    parent,
                    child: right,
                    field: 1,
                };
                r
            }
            _ => {
                ops[l].instruction = I::PermissionAttachAt {
                    parent: right,
                    field: 1,
                    child: parent,
                };
                l
            }
        };
        let span = ops[at].source_span;
        let fault = ops[if case == 5 { get } else { at }].source_span;
        let vir = raw.into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        let f = &report.functions()[&unit.runtime().functions[0].id];
        assert!(
            f.cfg()
                .obligations()
                .iter()
                .any(|o| o.obligation().source_span() == span
                    && o.obligation().status() == Unknown
                    && matches!(o.obligation().kind(), K::PredicateCarrierMovable { .. })),
            "case {case}"
        );
        let err = interpret(unit.runtime()).unwrap_err();
        assert_eq!(err.source_span(), fault, "case {case}");
        assert!(
            match case {
                0 => err.kind() == &Fault::PermissionAttachmentOccupied(parent),
                1 | 5 => matches!(
                    err.kind(),
                    Fault::PermissionMismatch {
                        allocation: 1,
                        permission_allocation: 2
                    }
                ),
                3 => err.kind() == &Fault::PermissionAttachmentMissing(parent),
                _ => matches!(err.kind(), Fault::PermissionAlreadyConsumed(_)),
            },
            "case {case}: {:?}",
            err.kind()
        );
    }
}
