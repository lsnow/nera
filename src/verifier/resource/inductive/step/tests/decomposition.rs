use super::super::super::decomposition::{DecompositionRequest, check_decomposition};
use super::*;

pub(super) fn profile() -> Fixture {
    let mut f = fixture();
    f.definition.parameters.truncate(4);
    f.definition.step.witnesses.truncate(1);
    f.definition.step.constraints.clear();
    f.definition.step.children[0].truncate(4);
    f.parameters.truncate(4);
    f
}
fn request(s: &ResourceState, cut: InductiveInstanceId) -> DecompositionRequest {
    DecompositionRequest {
        holder: PredicateHolder(0),
        instance: token(s, 0),
        cut,
        module: 0,
    }
}
fn child(s: &ResourceState) -> InductiveInstanceId {
    s.inductive_predicate_instance(PredicateHolder(0))
        .unwrap()
        .construction
        .step()
        .unwrap()
        .tail
}

#[test]
fn decomposition_authenticates_here_and_strict_constructor_prefix_without_moving_resources() {
    let (f, d, state, child_args, _) = nested_with(setup_fixture(profile()), false);
    let before = state.clone();
    let cut = child(&state);
    let context =
        check_decomposition(&state, request(&state, cut), &mut LogicBudget::default()).unwrap();
    assert_eq!(context.whole(), token(&state, 0));
    assert_eq!(context.cut(), cut);
    assert_eq!(context.prefix_steps(), 1);
    context
        .matches(
            &d,
            &f.memory,
            &f.parameters,
            &child_args,
            &mut LogicBudget::default(),
        )
        .unwrap();
    let here = check_decomposition(
        &state,
        request(&state, token(&state, 0)),
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(here.prefix_steps(), 0);
    let end = state.predicates.sealed_inductive[&cut]
        .construction
        .step()
        .unwrap()
        .tail;
    let all =
        check_decomposition(&state, request(&state, end), &mut LogicBudget::default()).unwrap();
    assert_eq!(all.prefix_steps(), 2);
    assert_eq!(
        state, before,
        "IDs, permissions, heap, loans and hidden entries are unchanged"
    );
}

#[test]
fn decomposition_can_stop_at_an_opaque_suffix_but_never_guess_its_child() {
    let (f, d, state, child_args, _) = nested_with(setup_fixture(profile()), true);
    let cut = child(&state);
    let context =
        check_decomposition(&state, request(&state, cut), &mut LogicBudget::default()).unwrap();
    assert_eq!(context.prefix_steps(), 1);
    context
        .matches(
            &d,
            &f.memory,
            &f.parameters,
            &child_args,
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert!(
        check_decomposition(
            &state,
            request(&state, InductiveInstanceId(u64::MAX)),
            &mut LogicBudget::default()
        )
        .is_err()
    );
}

#[test]
fn decomposition_checks_cut_arguments_predecessors_definition_module_and_shared_budget() {
    let (f, d, state, child_args, _) = nested_with(setup_fixture(profile()), false);
    let cut = child(&state);
    for mutation in 0..6 {
        let context =
            check_decomposition(&state, request(&state, cut), &mut LogicBudget::default()).unwrap();
        let mut definition = d.clone();
        let mut actuals = child_args.clone();
        let mut whole = f.parameters.clone();
        let mut budget = LogicBudget::default();
        match mutation {
            0 => actuals[0] = f.parameters[0], // raw root of another segment
            1 => actuals[2] = f.parameters[2], // wrong predecessor at the cut
            2 => definition.declaration = crate::VirPredicateId::new(99),
            3 => whole[1] = f.parameters[0],
            4 => actuals.push(actuals[0]),
            _ => {
                budget
                    .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
                    .unwrap();
            }
        }
        assert!(
            context
                .matches(&definition, &f.memory, &whole, &actuals, &mut budget)
                .is_err(),
            "mutation {mutation}"
        );
    }
    let mut wrong = request(&state, cut);
    wrong.module = 1;
    assert_eq!(
        check_decomposition(&state, wrong, &mut LogicBudget::default()).unwrap_err(),
        InductiveCheckError::Resource(PredicateError::PrivateRepresentation)
    );
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(check_decomposition(&state, request(&state, cut), &mut budget).is_err());
}

#[test]
fn decomposition_rejects_stale_open_aliased_freed_and_forged_constructor_evidence() {
    let (f, _, original, _, head) = nested_with(setup_fixture(profile()), false);
    let cut = child(&original);
    for mutation in 0..10 {
        let mut state = original.clone();
        match mutation {
            0 => {
                state
                    .predicates
                    .sealed_inductive
                    .get_mut(&cut)
                    .unwrap()
                    .stale = true
            }
            1 => {
                state
                    .predicates
                    .sealed_inductive
                    .get_mut(&cut)
                    .unwrap()
                    .folded = false
            }
            2 => {
                state.predicates.inductive.insert(
                    PredicateHolder(99),
                    state.predicates.sealed_inductive[&cut].clone(),
                );
            }
            3 => {
                state.values.remove(&head.permission);
            }
            4 => {
                state.allocations.remove(&AbstractAllocationId::new(0));
            }
            5 => {
                state
                    .predicates
                    .sealed_inductive
                    .get_mut(&cut)
                    .unwrap()
                    .arguments[2] =
                    state.predicates.inductive[&PredicateHolder(0)].arguments[2].clone();
            }
            6 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap()
                    .witnesses[0] =
                    state.predicates.inductive[&PredicateHolder(0)].arguments[1].clone();
            }
            7 => {
                state
                    .allocations
                    .get_mut(&AbstractAllocationId::new(1))
                    .unwrap()
                    .record_address_content(
                        ByteRange::new(16, 24).unwrap(),
                        f.raw,
                        AbstractPointer::null(),
                    );
            }
            8 => {
                state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .tail = token(&original, 0);
            }
            _ => {
                let record = state
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap();
                record.witnesses.push(record.witnesses[0].clone());
            }
        }
        let before = state.clone();
        assert!(
            check_decomposition(&state, request(&state, cut), &mut LogicBudget::default()).is_err(),
            "mutation {mutation}"
        );
        assert_eq!(state, before);
    }
}
