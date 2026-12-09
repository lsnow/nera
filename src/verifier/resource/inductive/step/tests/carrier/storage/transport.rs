use super::*;

fn broken_tail(s: &mut ResourceState) {
    s.predicates
        .sealed_inductive
        .values_mut()
        .find(|i| i.branch() == Some(BranchId::Step))
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .binding = None;
}
fn object_move(f: &Fixture) -> VirInstruction {
    VirInstruction::ObjectTransfer {
        destination: id(40),
        destination_permission: id(41),
        source: id(20),
        source_permission: id(21),
        access: slot_shape(f).0,
        destination_mode: VirObjectDestinationMode::Initialize,
        source_mode: VirObjectSourceMode::Move,
    }
}
fn retained(input: &ResourceState, result: &crate::verifier::InstructionTransfer) {
    assert!(!result.all_obligations_proven());
    assert_eq!(result.state().predicates, input.predicates);
    assert_eq!(result.state().allocations(), input.allocations());
    assert_eq!(
        result.state().next_predicate_scope,
        input.next_predicate_scope
    );
}

#[test]
fn broken_closed_packages_cannot_be_stored_or_taken_and_keep_the_real_payload() {
    let (f, _, input, _, _) = nested();
    let input = local(&input, &f, 20);
    let mut broken = input.clone();
    broken_tail(&mut broken);
    let result = instruction(&broken, &f, put(&f, 20, f.head));
    retained(&broken, &result);
    assert_eq!(
        result.state().value(f.head.permission),
        broken.value(f.head.permission)
    );

    let mut stored = checked(&input, &f, put(&f, 20, f.head));
    broken_tail(&mut stored);
    let result = instruction(&stored, &f, take(&f, 20, 30));
    retained(&stored, &result);
    assert!(
        matches!(result.state().value(id(31)), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Consumed)
    );
    // The resource adapter itself commits nothing on a failed take.
    let (container, key) = location(&stored, 0);
    let MovePathState::Available(payload) =
        stored.allocation(container).unwrap().resource_payload(key)
    else {
        panic!()
    };
    let before = stored.clone();
    assert_eq!(
        stored.take_inductive_carrier(
            container,
            key,
            *payload,
            PredicateBinding {
                pointer: id(30),
                permission: id(31)
            }
        ),
        Err(PredicateError::MissingAuthority)
    );
    assert_eq!(stored, before);
}

#[test]
fn whole_object_transport_checks_visible_and_hidden_closed_packages_before_mutation() {
    for hidden in [false, true] {
        let (f, d, input, _, _) = nested();
        let input = if hidden {
            run(
                &input,
                &f,
                &d,
                &StepEffect::Unfold {
                    holder: PredicateHolder(0),
                    instance: token(&input, 0),
                    parameters: f.parameters.clone(),
                    witnesses: vec![None, None],
                    tail: PredicateHolder(2),
                },
            )
            .unwrap()
        } else {
            input
        };
        let input = local(&local(&input, &f, 20), &f, 40);
        let target = if hidden { 2 } else { 0 };
        let stored = checked(&input, &f, put(&f, 20, binding(&input, target).unwrap()));
        let stored = if hidden {
            run(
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
            .unwrap()
        } else {
            stored
        };
        let moved = checked(&stored, &f, object_move(&f));
        assert_eq!(token(&moved, 0), token(&stored, 0));
        let slots = |s: &ResourceState| {
            s.predicates
                .inductive
                .values()
                .chain(s.predicates.sealed_inductive.values())
                .filter_map(|i| i.construction.step().and_then(|h| h.storage))
                .collect::<Vec<_>>()
        };
        assert_ne!(slots(&moved), slots(&stored));
        let mut broken = stored;
        broken
            .predicates
            .sealed_inductive
            .values_mut()
            .find(|i| i.branch() == Some(BranchId::Base))
            .unwrap()
            .stale = true;
        let result = instruction(&broken, &f, object_move(&f));
        retained(&broken, &result);
    }
}

#[test]
fn stored_transport_uses_the_supplied_budget_and_open_heads_keep_cleanup_moves() {
    let (f, d, input, _, _) = nested();
    let input = local(&local(&input, &f, 20), &f, 40);
    let stored = checked(&input, &f, put(&f, 20, f.head));
    let (container, key) = location(&stored, 0);
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert_eq!(
        stored.check_stored_inductive_transport(container, key, &mut budget),
        Err(PredicateError::Budget)
    );

    let opened = run(
        &input,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&input, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None, None],
            tail: PredicateHolder(2),
        },
    )
    .unwrap();
    let mut opened = checked(&opened, &f, put(&f, 20, f.head));
    opened
        .predicates
        .inductive
        .get_mut(&PredicateHolder(2))
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .binding = None;
    let moved = checked(&opened, &f, object_move(&f));
    let taken = checked(&moved, &f, take(&f, 40, 30));
    assert!(
        matches!(taken.value(id(31)), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Available)
    );
    assert_eq!(
        taken.inductive_opening(PredicateHolder(0)),
        opened.inductive_opening(PredicateHolder(0))
    );
}
