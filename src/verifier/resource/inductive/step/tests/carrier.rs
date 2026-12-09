use super::*;
use crate::{SpannedVirInstruction, VirInstruction};
mod opened;
mod storage;
mod transport;

fn id(n: u32) -> VirValueId {
    VirValueId::new(n)
}
fn instruction(
    s: &ResourceState,
    f: &Fixture,
    instruction: VirInstruction,
) -> crate::verifier::InstructionTransfer {
    crate::verifier::transfer_instruction_with_memory(
        s,
        &SpannedVirInstruction {
            instruction,
            source_span: crate::ByteSpan::new(0, 1).unwrap(),
        },
        &f.memory,
    )
    .unwrap()
}
fn permission_move(
    s: &ResourceState,
    f: &Fixture,
    source: VirValueId,
    destination: VirValueId,
) -> ResourceState {
    let result = instruction(
        s,
        f,
        VirInstruction::PermissionMove {
            result: VirValue {
                id: destination,
                ty: VirType::Permission,
            },
            source,
        },
    );
    assert!(
        result.all_obligations_proven(),
        "{:?}",
        result.obligations()
    );
    assert!(result.state().path_condition().is_reachable());
    result.state().clone()
}
fn binding(s: &ResourceState, holder: u32) -> Option<PredicateBinding> {
    s.predicates.inductive[&PredicateHolder(holder)]
        .construction
        .step()
        .unwrap()
        .binding
}
fn rebind(s: &ResourceState, source: u32, destination: u32, head: PredicateBinding) -> StepEffect {
    StepEffect::Move {
        source: PredicateHolder(source),
        destination: PredicateHolder(destination),
        instance: token(s, source),
        head,
    }
}
fn closed() -> (Fixture, InductiveResourceDefinition, ResourceState) {
    let (f, d, input) = setup();
    let state = run(&input, &f, &d, &fold(&f, &input)).unwrap();
    (f, d, state)
}

#[test]
fn runtime_move_keeps_head_sealed_and_only_restores_the_new_carrier() {
    let (f, d, input) = closed();
    let moved = permission_move(&input, &f, f.head.permission, id(11));
    assert_eq!(token(&moved, 1), token(&input, 1));
    assert_eq!(moved.value(id(11)), input.value(f.head.permission));
    assert_eq!(
        moved.value(f.head.permission),
        input.value(f.head.permission)
    );
    assert_eq!(binding(&moved, 1).unwrap().permission, id(11));
    assert_eq!(
        moved.predicates.sealed_inductive,
        input.predicates.sealed_inductive
    );
    for operation in [
        VirInstruction::PermissionMove {
            result: VirValue {
                id: id(12),
                ty: VirType::Permission,
            },
            source: f.head.permission,
        },
        VirInstruction::Free {
            pointer: f.head.pointer,
            permission: id(11),
        },
    ] {
        assert!(!instruction(&moved, &f, operation).all_obligations_proven());
    }
    let opened = run(&moved, &f, &d, &open(&f, &moved)).unwrap();
    assert_eq!(opened.value(id(11)), f.state.value(f.head.permission));
    assert_eq!(
        opened.value(f.head.permission),
        input.value(f.head.permission)
    );
    let freed = lifecycle::free(&opened, &f, binding(&opened, 1).unwrap());
    let finished = run(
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
    assert_eq!(finished.predicate_instance_count(), 1);
}

#[test]
fn holder_and_pointer_rebinding_requires_the_current_linear_carrier() {
    let (mut f, d, input) = closed();
    let mut moved = permission_move(&input, &f, f.head.permission, id(11));
    // Raw pointer aliases are views only, and do not copy the permission token.
    moved
        .define_value(id(12), *moved.value(f.head.pointer).unwrap())
        .unwrap();
    moved
        .define_value(id(13), *moved.value(id(11)).unwrap())
        .unwrap();
    let head = PredicateBinding {
        pointer: id(12),
        permission: id(11),
    };
    for permission in [f.head.permission, id(13)] {
        assert_eq!(
            run(
                &moved,
                &f,
                &d,
                &rebind(&moved, 1, 7, PredicateBinding { permission, ..head })
            ),
            error(PredicateError::MissingAuthority)
        );
    }
    assert_eq!(
        run(
            &moved,
            &f,
            &d,
            &rebind(
                &moved,
                1,
                7,
                PredicateBinding {
                    pointer: f.parameters[1].id,
                    ..head
                }
            )
        ),
        error(PredicateError::MissingAuthority)
    );
    let rebound = run(&moved, &f, &d, &rebind(&moved, 1, 7, head)).unwrap();
    assert_eq!(token(&rebound, 7), token(&input, 1));
    assert!(
        rebound
            .inductive_predicate_instance(PredicateHolder(1))
            .is_none()
    );
    assert_eq!(
        run(&rebound, &f, &d, &open(&f, &input)),
        error(PredicateError::MissingHolder)
    );
    f.parameters[0].id = id(12);
    let reopened = run(
        &rebound,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(7),
            instance: token(&rebound, 7),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    assert_eq!(reopened.value(id(11)), f.state.value(f.head.permission));
    // A pointer-only rebinding may retain the holder and the same unique ID.
    assert!(run(&moved, &f, &d, &rebind(&moved, 1, 1, head)).is_ok());
}

#[test]
fn open_hidden_occupied_and_aliased_carriers_reject_without_ledger_mutation() {
    let (f, d, input) = closed();
    let opened = run(&input, &f, &d, &open(&f, &input)).unwrap();
    assert_eq!(
        run(&opened, &f, &d, &rebind(&opened, 1, 7, f.head)),
        error(PredicateError::OpenBoundary)
    );
    for destination in [f.head.pointer, f.head.permission, f.parameters[1].id] {
        let mut candidate = input.clone();
        assert_eq!(
            candidate.move_predicate_carrier(f.head.permission, destination),
            Err(PredicateError::HolderOccupied)
        );
        assert_eq!(candidate, input);
    }
    let (f, d, nested, _, child_head) = nested();
    let mut candidate = nested.clone();
    assert_eq!(
        candidate.move_predicate_carrier(child_head.permission, id(11)),
        Err(PredicateError::UnsupportedStorage)
    );
    assert_eq!(candidate, nested);
    let mut aliased = nested.clone();
    aliased.predicates.inductive.insert(
        PredicateHolder(9),
        aliased.predicates.inductive[&PredicateHolder(0)].clone(),
    );
    assert_eq!(
        run(&aliased, &f, &d, &rebind(&aliased, 0, 7, f.head)),
        error(PredicateError::AliasedAuthority)
    );
    assert_eq!(
        run(&aliased, &f, &d, &rebind(&aliased, 0, 9, f.head)),
        error(PredicateError::HolderOccupied)
    );
}

#[test]
fn nested_move_preserves_tail_until_its_actual_holder_is_exposed() {
    let (f, d, input, child_args, child_head) = nested();
    let moved = permission_move(&input, &f, f.head.permission, id(11));
    assert_eq!(
        moved.predicates.sealed_inductive,
        input.predicates.sealed_inductive
    );
    let opened = run(
        &moved,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&moved, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    let child_id = token(&opened, 2);
    let child_moved = permission_move(&opened, &f, child_head.permission, id(12));
    assert_eq!(
        child_moved.inductive_direct_child(PredicateHolder(0)),
        Some(child_id)
    );
    let child_open = run(
        &child_moved,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(2),
            instance: child_id,
            parameters: child_args,
            witnesses: vec![None, None],
            tail: PredicateHolder(3),
        },
    )
    .unwrap();
    assert!(
        matches!(child_open.value(id(12)), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Available)
    );
    assert!(
        matches!(child_open.value(child_head.permission), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Consumed)
    );
}

fn renamed(f: &mut Fixture, renames: &[(VirValueId, VirValueId)]) {
    let remap = |id| renames.iter().find(|(source, _)| *source == id).unwrap().1;
    f.head.pointer = remap(f.head.pointer);
    f.head.permission = remap(f.head.permission);
    for p in &mut f.parameters {
        p.id = remap(p.id);
    }
}

#[test]
fn exact_projection_transports_nested_carriers_simultaneously_through_closed_joins() {
    let (mut f, d, input, mut child_args, child_head) = nested();
    // Swap old SSA slots to ensure all reads happen in the input namespace.
    let renames: Vec<_> = (0..6).map(|n| (id(n), id(5 - n))).collect();
    let projected = input.project_cfg_case(&renames).unwrap();
    assert_eq!(token(&projected, 0), token(&input, 0));
    assert_eq!(projected.predicates.sealed_inductive.len(), 2);
    renamed(&mut f, &renames);
    for p in &mut child_args {
        p.id = renames
            .iter()
            .find(|(source, _)| *source == p.id)
            .unwrap()
            .1;
    }
    let opened = run(
        &projected,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&projected, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    assert_eq!(
        binding(&opened, 2).unwrap().permission,
        renames
            .iter()
            .find(|(s, _)| *s == child_head.permission)
            .unwrap()
            .1
    );
    assert!(
        run(
            &opened,
            &f,
            &d,
            &StepEffect::Unfold {
                holder: PredicateHolder(2),
                instance: token(&opened, 2),
                parameters: child_args,
                witnesses: vec![None, None],
                tail: PredicateHolder(3),
            }
        )
        .is_ok()
    );
    assert_eq!(projected.join(&projected).unwrap(), projected);
    assert!(projected.widen(&projected).is_err());
    assert!(enter_predicate_call(&projected, &[]).is_err());
    assert_eq!(
        projected.check_predicate_boundary(&[PredicateHolder(0)]),
        Err(PredicateError::OutstandingCleanup)
    );
}

#[test]
fn dropped_or_duplicated_projection_cannot_resurrect_a_binding_from_equal_values() {
    let (f, d, input) = closed();
    let identity: Vec<_> = (0..4).map(|n| (id(n), id(n))).collect();
    for missing in [f.head.pointer, f.head.permission] {
        let renames: Vec<_> = identity
            .iter()
            .copied()
            .filter(|(source, _)| *source != missing)
            .collect();
        let mut projected = input.project_cfg_case(&renames).unwrap();
        assert_eq!(binding(&projected, 1), None);
        projected
            .define_value(missing, *input.value(missing).unwrap())
            .unwrap();
        let projected = projected.project_cfg_case(&identity).unwrap();
        assert_eq!(binding(&projected, 1), None);
        assert_eq!(
            run(&projected, &f, &d, &open(&f, &projected)),
            error(PredicateError::MissingAuthority)
        );
        assert_eq!(
            run(&projected, &f, &d, &rebind(&projected, 1, 7, f.head)),
            error(PredicateError::MissingAuthority)
        );
        assert_eq!(
            projected.check_predicate_boundary(&[]),
            Err(PredicateError::OutstandingCleanup)
        );
    }
    for duplicate in [f.head.pointer, f.head.permission] {
        let mut renames = identity.clone();
        renames.push((duplicate, id(11)));
        let projected = input.project_cfg_case(&renames).unwrap();
        assert_eq!(binding(&projected, 1), None);
        assert_eq!(token(&projected, 1), token(&input, 1));
    }
    assert!(
        input
            .project_cfg_case(&[(id(0), id(11)), (id(1), id(11))])
            .is_err()
    );
}

#[test]
fn opened_projection_preserves_opening_and_actual_cleanup_carrier() {
    let (mut f, d, input) = closed();
    let opened = run(&input, &f, &d, &open(&f, &input)).unwrap();
    let renames: Vec<_> = (0..4).map(|n| (id(n), id(n + 10))).collect();
    let projected = opened.project_cfg_case(&renames).unwrap();
    renamed(&mut f, &renames);
    let opening = projected.inductive_opening(PredicateHolder(1)).unwrap();
    assert_eq!(Some(opening), opened.inductive_opening(PredicateHolder(1)));
    assert!(
        run(
            &projected,
            &f,
            &d,
            &StepEffect::Refold {
                holder: PredicateHolder(1),
                instance: token(&projected, 1),
                opening,
                parameters: f.parameters.clone(),
                witnesses: vec![None, None],
                tail: PredicateHolder(2),
            }
        )
        .is_ok()
    );
    let freed = lifecycle::free(&projected, &f, f.head);
    assert!(
        run(
            &freed,
            &f,
            &d,
            &StepEffect::Finish {
                holder: PredicateHolder(1),
                instance: token(&freed, 1),
                opening,
                tail: TailDisposition::Retain {
                    holder: PredicateHolder(2)
                },
            }
        )
        .is_ok()
    );
}
