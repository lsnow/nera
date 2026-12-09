use super::super::tests::{Fixture, fixture};
use super::*;

fn setup() -> (Fixture, InductiveResourceDefinition) {
    let f = fixture();
    let definition = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    (f, definition)
}
fn base(f: &Fixture, holder: u32) -> InductiveAction {
    let mut parameters = f.parameters.clone();
    parameters[0] = parameters[1];
    parameters[2] = parameters[3];
    InductiveAction {
        holder: PredicateHolder(holder),
        parameters,
        kind: InductiveActionKind::Fold {
            carrier: ActionCarrier::Base,
            witnesses: vec![],
        },
    }
}
fn node(f: &Fixture, tail: u32) -> InductiveAction {
    InductiveAction {
        holder: PredicateHolder(1),
        parameters: f.parameters.clone(),
        kind: InductiveActionKind::Fold {
            carrier: ActionCarrier::Step {
                head: f.head,
                tail: PredicateHolder(tail),
            },
            witnesses: vec![None, None],
        },
    }
}
fn unfold(action: &InductiveAction) -> InductiveAction {
    let InductiveActionKind::Fold { carrier, witnesses } = &action.kind else {
        panic!()
    };
    InductiveAction {
        kind: InductiveActionKind::Unfold {
            carrier: *carrier,
            witnesses: witnesses.clone(),
        },
        ..action.clone()
    }
}
fn finish(
    action: &InductiveAction,
    head: Option<PredicateBinding>,
    tail: Option<u32>,
) -> InductiveAction {
    InductiveAction {
        kind: InductiveActionKind::Finish {
            head,
            tail: tail.map(PredicateHolder),
        },
        ..action.clone()
    }
}
fn run(
    state: &ResourceState,
    f: &Fixture,
    definition: &InductiveResourceDefinition,
    action: &InductiveAction,
) -> Result<ResourceState, InductiveCheckError> {
    let before = state.clone();
    let result = transfer_action(state, &f.memory, definition, 0, action);
    assert_eq!(
        *state, before,
        "binding and execution are atomic, including identity counters"
    );
    if let Ok(output) = &result {
        assert_eq!(output.allocations(), state.allocations());
        assert_eq!(output.loans, state.loans);
    }
    result
}
fn error(error: PredicateError) -> Result<ResourceState, InductiveCheckError> {
    Err(InductiveCheckError::Resource(error))
}
fn instruction(
    state: &ResourceState,
    f: &Fixture,
    instruction: crate::VirInstruction,
) -> ResourceState {
    let transfer = crate::verifier::transfer_instruction_with_memory(
        state,
        &crate::SpannedVirInstruction {
            instruction,
            source_span: crate::ByteSpan::new(0, 1).unwrap(),
        },
        &f.memory,
    )
    .unwrap();
    assert!(
        transfer.all_obligations_proven(),
        "{:?}",
        transfer.obligations()
    );
    assert!(transfer.state().path_condition().is_reachable());
    transfer.state().clone()
}

#[test]
fn base_actions_bind_current_identity_without_creating_authority() {
    let (f, d) = setup();
    let action = base(&f, 0);
    let closed = run(&f.state, &f, &d, &action).unwrap();
    let identity = closed.empty_predicate_instance(action.holder).unwrap().id();
    assert_eq!(
        run(&closed, &f, &d, &action),
        error(PredicateError::AlreadyFolded)
    );
    assert_eq!(
        run(&closed, &f, &d, &finish(&action, None, None)),
        error(PredicateError::OutstandingCleanup)
    );
    let opened = run(&closed, &f, &d, &unfold(&action)).unwrap();
    assert_eq!(
        run(&opened, &f, &d, &unfold(&action)),
        error(PredicateError::AlreadyUnfolded)
    );
    let refolded = run(&opened, &f, &d, &action).unwrap();
    assert_eq!(
        refolded
            .empty_predicate_instance(action.holder)
            .unwrap()
            .id(),
        identity
    );
    let reopened = run(&refolded, &f, &d, &unfold(&action)).unwrap();
    let done = run(&reopened, &f, &d, &finish(&action, None, None)).unwrap();
    assert_eq!(done.predicate_instance_count(), 0);
    assert_eq!(done.values(), f.state.values());
    assert_eq!(
        run(&done, &f, &d, &finish(&action, None, None)),
        error(PredicateError::MissingHolder)
    );
}

#[test]
fn actual_parameters_are_checked_even_for_empty_unfold_and_finish() {
    let (f, d) = setup();
    let action = base(&f, 0);
    let closed = run(&f.state, &f, &d, &action).unwrap();
    let opened = run(&closed, &f, &d, &unfold(&action)).unwrap();
    for (state, mut action) in [
        (&closed, unfold(&action)),
        (&opened, finish(&action, None, None)),
        (&opened, action.clone()),
    ] {
        let original = action.parameters.clone();
        action.parameters.pop();
        assert_eq!(
            run(state, &f, &d, &action),
            Err(InductiveCheckError::Arguments)
        );
        action.parameters = original.clone();
        action.parameters.push(original[0]);
        assert_eq!(
            run(state, &f, &d, &action),
            Err(InductiveCheckError::Arguments)
        );
        action.parameters = original.clone();
        action.parameters[0] = f.parameters[0];
        assert_eq!(
            run(state, &f, &d, &action),
            error(PredicateError::InvalidBinding)
        );
        action.parameters = original;
        action.parameters[4].ty = VirType::Bool;
        assert_eq!(
            run(state, &f, &d, &action),
            Err(InductiveCheckError::Arguments)
        );
    }
    let mut explicit = unfold(&action);
    let InductiveActionKind::Unfold { witnesses, .. } = &mut explicit.kind else {
        panic!()
    };
    witnesses.push(Some(f.parameters[0]));
    assert_eq!(
        run(&closed, &f, &d, &explicit),
        Err(InductiveCheckError::Arguments)
    );
    assert_eq!(
        run(&opened, &f, &d, &finish(&action, Some(f.head), None)),
        error(PredicateError::InvalidBinding)
    );
    assert_eq!(
        run(&opened, &f, &d, &finish(&action, None, Some(8))),
        error(PredicateError::InvalidBinding)
    );
}

#[test]
fn node_actions_resolve_tail_and_opening_and_require_real_cleanup() {
    let (f, d) = setup();
    let tail = base(&f, 0);
    let ready = run(&f.state, &f, &d, &tail).unwrap();
    let action = node(&f, 0);
    let closed = run(&ready, &f, &d, &action).unwrap();
    let mut expose = unfold(&node(&f, 2));
    let opened = run(&closed, &f, &d, &expose).unwrap();
    let first_opening = opened.inductive_opening(action.holder).unwrap();
    let refolded = run(&opened, &f, &d, &node(&f, 2)).unwrap();
    let reopened = run(&refolded, &f, &d, &expose).unwrap();
    assert_ne!(
        first_opening,
        reopened.inductive_opening(action.holder).unwrap()
    );
    let retain = finish(&action, Some(f.head), Some(2));
    assert_eq!(
        run(&reopened, &f, &d, &retain),
        error(PredicateError::OutstandingCleanup)
    );
    let freed = instruction(
        &reopened,
        &f,
        crate::VirInstruction::Free {
            pointer: f.head.pointer,
            permission: f.head.permission,
        },
    );
    assert_eq!(
        run(&freed, &f, &d, &finish(&action, Some(f.head), None)),
        error(PredicateError::OutstandingCleanup)
    );
    // Consuming the exact exposed empty child records a finish receipt on its
    // parent. Its address parameters may name the head just freed above.
    let child = base(&f, 2);
    let child_open = run(&freed, &f, &d, &unfold(&child)).unwrap();
    let child_done = run(&child_open, &f, &d, &finish(&child, None, None)).unwrap();
    let done = run(&child_done, &f, &d, &finish(&action, Some(f.head), None)).unwrap();
    assert_eq!(done.predicate_instance_count(), 0);
    assert!(done.predicates.sealed_inductive.is_empty());
    expose.kind = InductiveActionKind::Unfold {
        carrier: ActionCarrier::Base,
        witnesses: vec![],
    };
    assert_eq!(
        run(&closed, &f, &d, &expose),
        error(PredicateError::InvalidBinding)
    );
    // Retaining the exact tail is a separate valid disposition, not deletion.
    let retained = run(&freed, &f, &d, &retain).unwrap();
    assert_eq!(retained.predicate_instance_count(), 1);
    assert!(
        retained
            .empty_predicate_instance(PredicateHolder(2))
            .is_some()
    );
}

#[test]
fn equal_empty_arguments_do_not_substitute_for_the_direct_tail_identity() {
    let (f, d) = setup();
    let ready = run(&f.state, &f, &d, &base(&f, 0)).unwrap();
    let ready = run(&ready, &f, &d, &base(&f, 3)).unwrap();
    let closed = run(&ready, &f, &d, &node(&f, 0)).unwrap();
    assert_eq!(
        run(&closed, &f, &d, &unfold(&node(&f, 3))),
        error(PredicateError::HolderOccupied)
    );
    let opened = run(&closed, &f, &d, &unfold(&node(&f, 2))).unwrap();
    assert_eq!(
        run(&opened, &f, &d, &node(&f, 3)),
        error(PredicateError::InvalidBinding)
    );
    let freed = instruction(
        &opened,
        &f,
        crate::VirInstruction::Free {
            pointer: f.head.pointer,
            permission: f.head.permission,
        },
    );
    assert_eq!(
        run(&freed, &f, &d, &finish(&node(&f, 0), Some(f.head), Some(3))),
        error(PredicateError::OutstandingCleanup)
    );
}

#[test]
fn binding_tracks_real_permission_moves_and_rejects_the_old_source() {
    let (mut f, d) = setup();
    let ready = run(&f.state, &f, &d, &base(&f, 0)).unwrap();
    let closed = run(&ready, &f, &d, &node(&f, 0)).unwrap();
    let old_action = unfold(&node(&f, 2));
    let moved_permission = VirValueId::new(30);
    let moved = instruction(
        &closed,
        &f,
        crate::VirInstruction::PermissionMove {
            result: VirValue {
                id: moved_permission,
                ty: VirType::Permission,
            },
            source: f.head.permission,
        },
    );
    assert_eq!(
        run(&moved, &f, &d, &old_action),
        error(PredicateError::InvalidBinding)
    );
    f.head.permission = moved_permission;
    let opened = run(&moved, &f, &d, &unfold(&node(&f, 2))).unwrap();
    let old_finish = finish(
        &node(&f, 2),
        Some(PredicateBinding {
            permission: VirValueId::new(31),
            ..f.head
        }),
        Some(2),
    );
    assert_eq!(
        run(&opened, &f, &d, &old_finish),
        error(PredicateError::InvalidBinding)
    );
    assert!(run(&opened, &f, &d, &node(&f, 2)).is_ok());
}

#[test]
fn selecting_a_constructor_does_not_prove_its_guard_or_supply_a_tail() {
    let (f, d) = setup();
    let mut wrong = base(&f, 0);
    wrong.parameters = f.parameters.clone();
    assert!(matches!(
        run(&f.state, &f, &d, &wrong),
        Err(InductiveCheckError::Branch(_))
    ));
    assert_eq!(
        run(&f.state, &f, &d, &node(&f, 9)),
        error(PredicateError::MissingHolder)
    );
    let ready = run(&f.state, &f, &d, &base(&f, 0)).unwrap();
    let mut wrong = node(&f, 0);
    wrong.parameters = base(&f, 0).parameters;
    assert_eq!(
        run(&ready, &f, &d, &wrong),
        Err(InductiveCheckError::Arguments)
    );
    let mut other = d.clone();
    other.declaration = crate::VirPredicateId::new(8);
    assert_eq!(
        run(&ready, &f, &other, &unfold(&base(&f, 0))),
        error(PredicateError::WrongDeclaration)
    );
    assert_eq!(
        transfer_action(&ready, &f.memory, &d, 1, &unfold(&base(&f, 0))),
        error(PredicateError::PrivateRepresentation)
    );
}

#[test]
fn lost_projection_cannot_be_rebound_by_reintroducing_equal_ssa_values() {
    let (f, d) = setup();
    let ready = run(&f.state, &f, &d, &base(&f, 0)).unwrap();
    let closed = run(&ready, &f, &d, &node(&f, 0)).unwrap();
    let identity: Vec<_> = (0..4)
        .map(|n| (VirValueId::new(n), VirValueId::new(n)))
        .collect();
    for missing in [f.head.pointer, f.head.permission] {
        let renames: Vec<_> = identity
            .iter()
            .copied()
            .filter(|(from, _)| *from != missing)
            .collect();
        let mut projected = closed.project_cfg_case(&renames).unwrap();
        projected
            .define_value(missing, *closed.value(missing).unwrap())
            .unwrap();
        assert_eq!(
            run(&projected, &f, &d, &unfold(&node(&f, 2))),
            error(PredicateError::InvalidBinding)
        );
        assert_eq!(projected.predicate_instance_count(), 1);
    }
    // Exact SSA remapping is allowed; the adapter uses the current locations.
    let renames: Vec<_> = (0..4)
        .map(|n| (VirValueId::new(n), VirValueId::new(n + 10)))
        .collect();
    let projected = closed.project_cfg_case(&renames).unwrap();
    let mut remapped = f;
    for parameter in &mut remapped.parameters {
        parameter.id = renames
            .iter()
            .find(|(source, _)| *source == parameter.id)
            .unwrap()
            .1;
    }
    remapped.head.pointer = VirValueId::new(10);
    remapped.head.permission = VirValueId::new(11);
    assert!(run(&projected, &remapped, &d, &unfold(&node(&remapped, 2))).is_ok());
}

#[test]
fn binding_and_transition_share_budget_and_never_commit_partial_state() {
    let (f, d) = setup();
    let action = base(&f, 0);
    let closed = run(&f.state, &f, &d, &action).unwrap();
    let opened = run(&closed, &f, &d, &unfold(&action)).unwrap();
    for (state, action) in [
        (&closed, unfold(&action)),
        (&opened, finish(&action, None, None)),
        (&opened, action),
    ] {
        let before = state.clone();
        for remaining in [0, action.parameters.len()] {
            let mut budget = LogicBudget::default();
            budget
                .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
                .unwrap();
            let result = transfer_action_with_budget(state, &f.memory, &d, 0, &action, &mut budget);
            if remaining == 0 {
                assert_eq!(
                    result,
                    Err(InductiveCheckError::Branch(BranchError::Logic(
                        LogicError::Budget
                    )))
                );
            } else {
                // Scalar snapshot traversal and definition validation share
                // the binding budget; neither may silently start a new one.
                assert!(matches!(
                    result,
                    Err(InductiveCheckError::Definition(DefinitionError::Budget)
                        | InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget)))
                ));
            }
            assert_eq!(*state, before);
        }
    }
    let mut oversized = node(&f, 0);
    let InductiveActionKind::Fold { witnesses, .. } = &mut oversized.kind else {
        panic!()
    };
    *witnesses = vec![None; crate::predicate_logic::MAX_EXISTENTIALS + 1];
    assert_eq!(
        run(&f.state, &f, &d, &oversized),
        Err(InductiveCheckError::Arguments)
    );
}

#[test]
fn located_step_refold_resolves_address_and_scalar_witnesses_without_runtime_inputs() {
    let (f, d) = setup();
    let state = run(&f.state, &f, &d, &base(&f, 0)).unwrap();
    let fold = node(&f, 0);
    let state = run(&state, &f, &d, &fold).unwrap();
    let state = transfer_located_action(&state, &f.memory, &d, 0, 2, &unfold(&fold), &[]).unwrap();
    let sources: Vec<_> = (0..2)
        .map(|binder| crate::InductiveOpenedInput {
            action: 2,
            holder: 1,
            branch: BranchId::Step,
            binder,
        })
        .collect();
    let folded = transfer_located_action(&state, &f.memory, &d, 0, 3, &fold, &sources).unwrap();
    assert!(
        folded
            .inductive_predicate_instance(fold.holder)
            .unwrap()
            .is_folded()
    );
    assert_eq!(folded.values.len(), state.values.len());
    for (id, value) in &state.values {
        if *id != f.head.permission {
            assert_eq!(folded.value(*id), Some(value));
        }
    }
    assert_eq!(folded.allocations, state.allocations);
    let mut wrong = sources;
    wrong[0].action = 1;
    let before = state.clone();
    assert!(transfer_located_action(&state, &f.memory, &d, 0, 3, &fold, &wrong).is_err());
    assert_eq!(state, before);
}

#[test]
fn located_witness_inputs_reject_oversized_untrusted_definitions_before_resolution() {
    let (f, mut d) = setup();
    let mut action = node(&f, 0);
    d.body.step.witnesses =
        vec![d.body.step.witnesses[0].clone(); crate::predicate_logic::MAX_EXISTENTIALS + 1];
    let InductiveActionKind::Fold { witnesses, .. } = &mut action.kind else {
        panic!()
    };
    *witnesses = vec![None; d.body.step.witnesses.len()];
    let source = crate::InductiveOpenedInput {
        action: 0,
        holder: 1,
        branch: BranchId::Step,
        binder: 0,
    };
    assert_eq!(
        transfer_located_action(&f.state, &f.memory, &d, 0, 1, &action, &[source]),
        Err(InductiveCheckError::Arguments)
    );
}
