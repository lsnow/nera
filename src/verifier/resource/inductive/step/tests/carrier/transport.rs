use super::*;

fn break_tail(state: &mut ResourceState) {
    state
        .predicates
        .sealed_inductive
        .values_mut()
        .find(|i| i.branch() == Some(BranchId::Step))
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .binding = None;
}

#[test]
fn nested_closed_moves_check_the_whole_package_and_preserve_identity() {
    let (f, d, input, _, _) = nested();
    let moved = permission_move(&input, &f, f.head.permission, id(90));
    let rebound = run(
        &moved,
        &f,
        &d,
        &rebind(&moved, 0, 9, binding(&moved, 0).unwrap()),
    )
    .unwrap();
    assert_eq!(token(&rebound, 9), token(&input, 0));
    assert_eq!(
        rebound.predicates.sealed_inductive,
        input.predicates.sealed_inductive
    );
    let mut broken = input;
    break_tail(&mut broken);
    let before = broken.clone();
    let result = instruction(
        &broken,
        &f,
        VirInstruction::PermissionMove {
            result: VirValue {
                id: id(90),
                ty: VirType::Permission,
            },
            source: f.head.permission,
        },
    );
    assert!(!result.all_obligations_proven());
    assert_eq!(result.state().predicates, broken.predicates);
    assert_eq!(result.state().allocations(), broken.allocations());
    assert_eq!(
        result.state().value(f.head.permission),
        broken.value(f.head.permission)
    );
    assert!(
        matches!(result.state().value(id(90)), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Consumed)
    );
    assert_eq!(
        run(&broken, &f, &d, &rebind(&broken, 0, 9, f.head)),
        error(PredicateError::MissingAuthority)
    );
    assert_eq!(broken, before);
}

#[test]
fn closed_rebinding_does_not_reset_the_callers_budget() {
    let (f, _, input, _, _) = nested();
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert_eq!(
        super::super::super::super::carrier::check_rebinding(
            &input,
            PredicateHolder(0),
            &input.predicates.inductive[&PredicateHolder(0)],
            f.head,
            &mut budget
        ),
        Err(PredicateError::Budget)
    );
}

#[test]
fn a_broken_tail_does_not_block_the_open_heads_independent_owner_move() {
    let (f, d, closed, _, _) = nested();
    let mut opened = run(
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
    opened
        .predicates
        .inductive
        .get_mut(&PredicateHolder(2))
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .binding = None;
    let moved = permission_move(&opened, &f, f.head.permission, id(90));
    assert!(
        matches!(moved.value(id(90)), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Available)
    );
    assert_eq!(
        moved.inductive_opening(PredicateHolder(0)),
        opened.inductive_opening(PredicateHolder(0))
    );
    let freed = instruction(
        &moved,
        &f,
        VirInstruction::Free {
            pointer: f.head.pointer,
            permission: id(90),
        },
    );
    assert!(freed.all_obligations_proven());
    assert_eq!(
        freed.state().predicates.inductive[&PredicateHolder(2)],
        moved.predicates.inductive[&PredicateHolder(2)]
    );
}
