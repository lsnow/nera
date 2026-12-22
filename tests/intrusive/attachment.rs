use super::*;
use VirInstruction as I;

#[test]
fn runtime_loop_has_one_input_and_never_reuses_a_child_permission() {
    for n in [0_usize, 1, 2, 5, 13] {
        let vir = attachment::runtime_loop(n);
        let unit = vir.resolve().unwrap();
        let leaf = &unit.runtime().functions[1];
        assert_eq!(
            leaf.signature
                .parameters
                .iter()
                .filter(|t| **t == VirType::Permission)
                .count(),
            1
        );
        let run = interpret(unit.runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
        let mut counts = [0; 4];
        for event in run.trace() {
            if let VirTracePoint::Instruction(index) = event.point {
                let f = &unit.runtime().functions[event.function.get() as usize];
                let b = f.blocks.iter().find(|b| b.id == event.block).unwrap();
                match b.instructions[index as usize].instruction {
                    I::PermissionAttach { .. } => counts[0] += 1,
                    I::PermissionDetach { .. } => counts[1] += 1,
                    I::Free { .. } => counts[2] += 1,
                    I::Load { .. } => counts[3] += 1,
                    _ => {}
                }
            }
        }
        let edges = n.saturating_sub(1);
        assert_eq!(counts, [edges, edges, n.max(1), n]);
        if n == 2 {
            let report = verify_program(&unit, Default::default()).unwrap();
            for f in unit.runtime().functions {
                let cfg = report.functions()[&f.id].cfg();
                let (site, permission) = f
                    .blocks
                    .iter()
                    .find_map(|b| {
                        b.instructions.iter().enumerate().find_map(|(ordinal, op)| {
                            let permission = match op.instruction {
                                I::PermissionAttach { child, .. } => child,
                                I::PermissionDetach { parent, .. } => parent,
                                _ => return None,
                            };
                            Some((
                                VirLocation::Instruction {
                                    function: f.id,
                                    block: b.id,
                                    ordinal: ordinal as u64,
                                },
                                permission,
                            ))
                        })
                    })
                    .unwrap();
                assert!(cfg.obligations().iter().any(|o| o.location() == site
                    && o.obligation().status() == Unknown
                    && o.obligation().kind() == K::PredicateCarrierMovable { permission }));
            }
            assert_eq!(
                report.functions()[&unit.runtime().functions[0].id]
                    .summary()
                    .call_uses[0]
                    .outcome,
                CallSummaryOutcome::NotClosed
            );
        }
    }
}

#[test]
fn missing_or_duplicated_runtime_slot_never_falls_back_to_the_loaded_address() {
    for mutation in 0..3 {
        let mut raw = attachment::runtime_loop(3).as_unit().clone();
        let [main, callee] = raw.runtime.functions.as_mut_slice() else {
            panic!()
        };
        let len = callee.source_span.end();
        let ops = &mut main.blocks[0].instructions;
        let body = callee
            .blocks
            .iter_mut()
            .find(|b| {
                matches!(
                    b.instructions.first().map(|op| &op.instruction),
                    Some(I::PermissionDetach { .. })
                )
            })
            .unwrap();
        let I::PermissionDetach {
            result,
            parent,
            pointer,
        } = body.instructions[0].instruction
        else {
            panic!()
        };
        match mutation {
            0 => {
                let pos = ops
                    .iter()
                    .rposition(|op| matches!(op.instruction, I::PermissionAttach { .. }))
                    .unwrap();
                ops.remove(pos);
            }
            1 => {
                let mut duplicate = body.instructions[0].clone();
                duplicate.instruction = I::PermissionDetach {
                    result: VirValue {
                        id: VirValueId::new(103),
                        ..result
                    },
                    parent,
                    pointer,
                };
                body.instructions.insert(1, duplicate);
            }
            _ => {
                let free = body
                    .instructions
                    .iter()
                    .position(|op| matches!(op.instruction, I::Free { .. }))
                    .unwrap();
                body.instructions[..=free].rotate_left(1);
            }
        }
        raw.rebuild_source_map_from_runtime("runtime-loop.nera", len);
        let vir = raw.into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let e = interpret(unit.runtime()).unwrap_err();
        if mutation == 2 {
            assert!(
                matches!(
                    e.kind(),
                    VirExecutionErrorKind::AllocationContainsResourcePayload { .. }
                ),
                "{e:?}"
            );
        } else {
            assert_eq!(
                e.kind(),
                &VirExecutionErrorKind::PermissionAttachmentMissing(parent)
            );
        }
    }
}

#[test]
fn wrong_child_wrong_destination_and_spent_ssa_fail_at_the_operation() {
    for mutation in 0..3 {
        let mut raw = attachment::attached().as_unit().clone();
        let ops = &mut raw.runtime.functions[0].blocks[0].instructions;
        let slots = ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| {
                matches!(
                    op.instruction,
                    I::PermissionAttach { .. } | I::PermissionDetach { .. }
                )
                .then_some(i)
            })
            .collect::<Vec<_>>();
        let [bc, ab, b, c] = slots[..] else { panic!() };
        let I::PermissionAttach {
            parent: a,
            child: old_b,
        } = ops[ab].instruction
        else {
            panic!()
        };
        let I::PermissionDetach { pointer: ptr_c, .. } = ops[c].instruction else {
            panic!()
        };
        let site = match mutation {
            0 => {
                let I::PermissionAttach { parent, .. } = &mut ops[bc].instruction else {
                    panic!()
                };
                *parent = a;
                bc
            }
            1 => {
                let I::PermissionDetach { pointer, .. } = &mut ops[b].instruction else {
                    panic!()
                };
                *pointer = ptr_c;
                b
            }
            _ => {
                let i = b + ops[b..]
                    .iter()
                    .position(|op| matches!(op.instruction, I::PermissionMove { .. }))
                    .unwrap();
                let I::PermissionMove { source, .. } = &mut ops[i].instruction else {
                    panic!()
                };
                *source = old_b;
                i
            }
        };
        let span = ops[site].source_span;
        let vir = raw.into_validated().unwrap();
        let unit = vir.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        let f = &report.functions()[&unit.runtime().functions[0].id];
        let rejected = f.cfg().obligations().iter().any(|o| {
            let check = o.obligation();
            if check.source_span() != span {
                return false;
            }
            if mutation == 2 {
                check.status() == Refuted
                    && check.kind() == K::PermissionAvailable { permission: old_b }
            } else {
                check.status() == Unknown
                    && matches!(check.kind(), K::PredicateCarrierMovable { .. })
            }
        });
        assert!(rejected, "mutation {mutation}");
        let err = interpret(unit.runtime()).unwrap_err();
        assert!(
            match mutation {
                0 => err.kind() == &VirExecutionErrorKind::PermissionAttachmentOccupied(a),
                1 => matches!(err.kind(), VirExecutionErrorKind::PermissionMismatch { .. }),
                _ =>
                    matches!(err.kind(),VirExecutionErrorKind::PermissionAlreadyConsumed(id) if *id==old_b),
            },
            "{mutation}: {err:?}"
        );
    }
}

#[test]
fn attachment_schema_checks_operands_and_result_before_verification() {
    let vir = attachment::attached();
    let dump = vir.stable_dump();
    assert_eq!(dump.matches("permission.attach ").count(), 2);
    assert_eq!(dump.matches("permission.detach ").count(), 2);
    let mut raw = vir.as_unit().clone();
    raw.version = VirUnitVersion::V70;
    assert_eq!(
        raw.validate().unwrap_err().kind(),
        &VirValidationErrorKind::UnsupportedUnitVersion(VirUnitVersion::V70)
    );
    for mutation in 0..3 {
        let mut raw = vir.as_unit().clone();
        let block = &mut raw.runtime.functions[0].blocks[0];
        let mut span = None;
        for op in &mut block.instructions {
            match (&mut op.instruction, mutation) {
                (I::PermissionAttach { child, .. }, 0) => *child = VirValueId::new(0),
                (
                    I::PermissionDetach {
                        parent, pointer, ..
                    },
                    1,
                ) => *pointer = *parent,
                (I::PermissionDetach { result, .. }, 2) => result.ty = VirType::U64,
                _ => continue,
            }
            span = Some(op.source_span);
            break;
        }
        let err = raw.validate().unwrap_err();
        assert_eq!(err.source_span(), span);
        assert!(matches!(
            err.kind(),
            VirValidationErrorKind::TypeMismatch { .. }
        ));
    }
}

#[test]
fn nested_permissions_follow_the_root_through_a_real_call() {
    let vir = attachment::attached();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(run(&vir), 42);
    let main = &report.functions()[&unit.runtime().functions[0].id];
    assert_eq!(main.summary().call_uses.len(), 3);
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed)
    );
    let mut permissions = vec![];
    for op in &unit.runtime().functions[0].blocks[0].instructions {
        if let I::PermissionDetach { result, .. } = op.instruction {
            permissions.push(result.id);
        }
    }
    assert_eq!(permissions.len(), 2);
    for call in &main.summary().call_uses {
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        assert_eq!(
            call.observation
                .arguments
                .iter()
                .filter(|(_, arg)| matches!(arg, Some(AbstractValue::Permission(_))))
                .count(),
            1
        );
    }
    let exit = main.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    assert_eq!(exit.allocations().len(), 3);
    assert!(
        exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
}
