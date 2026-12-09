use super::*;
use crate::verifier::resource::inductive::package::MatchedTail;

fn actuals(instance: &InductiveInstance) -> Vec<ActualBranchValue> {
    instance
        .arguments
        .iter()
        .map(|argument| witness::value(argument, &mut LogicBudget::default()).unwrap())
        .collect()
}

fn visible(state: &ResourceState, holder: u32) -> MatchedTail<'_> {
    let instance = &state.predicates.inductive[&PredicateHolder(holder)];
    let mut budget = LogicBudget::default();
    ClosedPackage::visible(state, PredicateHolder(holder), instance.id, &mut budget)
        .unwrap()
        .matches(
            &instance.definition,
            &instance.memory,
            actuals(instance),
            &mut budget,
        )
        .unwrap()
}

fn child(state: &ResourceState) -> MatchedTail<'_> {
    let parent = &state.predicates.inductive[&PredicateHolder(0)];
    let instance = &state.predicates.sealed_inductive[&parent.construction.step().unwrap().tail];
    let mut budget = LogicBudget::default();
    ClosedPackage::child(state, PredicateHolder(0), parent.id, &mut budget)
        .unwrap()
        .matches(
            &instance.definition,
            &instance.memory,
            actuals(instance),
            &mut budget,
        )
        .unwrap()
}

#[test]
fn tail_selection_requires_the_current_holder_and_parent_identity() {
    let (_, _, original, _, _) = nested();
    let before = original.clone();
    let root = token(&original, 0);
    let mut budget = LogicBudget::default();
    for holder in [PredicateHolder(1), PredicateHolder(99)] {
        assert!(matches!(
            ClosedPackage::visible(&original, holder, root, &mut budget),
            Err(InductiveCheckError::Resource(PredicateError::MissingHolder))
        ));
    }
    assert!(matches!(
        ClosedPackage::visible(
            &original,
            PredicateHolder(0),
            InductiveInstanceId(999),
            &mut budget
        ),
        Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding
        ))
    ));
    assert!(matches!(
        ClosedPackage::child(
            &original,
            PredicateHolder(0),
            InductiveInstanceId(999),
            &mut budget
        ),
        Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding
        ))
    ));
    for stale in [false, true] {
        let mut changed = original.clone();
        let parent = changed
            .predicates
            .inductive
            .get_mut(&PredicateHolder(0))
            .unwrap();
        if stale {
            parent.stale = true;
        } else {
            parent.folded = false;
        }
        assert!(ClosedPackage::child(&changed, PredicateHolder(0), root, &mut budget).is_err());
    }
    assert_eq!(original, before);
}

#[test]
fn tail_matching_checks_actuals_and_uses_the_remaining_operation_budget() {
    let (_, _, state) = setup();
    let before = state.clone();
    let instance = &state.predicates.inductive[&PredicateHolder(0)];
    for mode in 0..3 {
        let mut budget = LogicBudget::default();
        let package =
            ClosedPackage::visible(&state, PredicateHolder(0), instance.id, &mut budget).unwrap();
        let mut definition = instance.definition.clone();
        let mut arguments = actuals(instance);
        match mode {
            0 => {
                arguments.pop();
            }
            1 => {
                definition.module += 1;
            }
            _ => while budget.charge(1).is_ok() {},
        }
        let result = package.matches(&definition, &instance.memory, arguments, &mut budget);
        let expected = match mode {
            0 => InductiveCheckError::Resource(PredicateError::InvalidBinding),
            1 => InductiveCheckError::Resource(PredicateError::WrongDeclaration),
            _ => InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget)),
        };
        assert!(matches!(result, Err(error) if error == expected));
    }
    assert_eq!(state, before);
}

#[test]
fn seal_rejects_changed_sources_duplicates_and_second_consumption_atomically() {
    let (_, _, input) = setup();
    let root = token(&input, 0);
    for mode in 0..4 {
        let mut output = input.clone();
        let expected = match mode {
            0 => {
                output
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap()
                    .stale = true;
                PredicateError::InvalidBinding
            }
            1 => {
                output.predicates.sealed_inductive.insert(
                    root,
                    input.predicates.inductive[&PredicateHolder(0)].clone(),
                );
                PredicateError::AliasedAuthority
            }
            2 => {
                visible(&input, 0).seal(&mut output).unwrap();
                assert_eq!(output.allocations, input.allocations);
                assert_eq!(output.values, input.values);
                assert_eq!(output.next_predicate_scope, input.next_predicate_scope);
                PredicateError::InvalidBinding
            }
            _ => {
                // A new record at the same holder cannot stand in for the input.
                output
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap()
                    .id = InductiveInstanceId(999);
                PredicateError::InvalidBinding
            }
        };
        let before = output.clone();
        assert_eq!(visible(&input, 0).seal(&mut output), Err(expected));
        assert_eq!(output, before);
    }
}

#[test]
fn expose_rejects_changed_sources_occupied_targets_and_second_consumption_atomically() {
    let (_, _, input, _, _) = nested();
    let child_id = input.predicates.inductive[&PredicateHolder(0)]
        .construction
        .step()
        .unwrap()
        .tail;
    for mode in 0..4 {
        let mut output = input.clone();
        let mut destination = PredicateHolder(2);
        let expected = match mode {
            0 => {
                output
                    .predicates
                    .sealed_inductive
                    .get_mut(&child_id)
                    .unwrap()
                    .arguments
                    .clear();
                PredicateError::InvalidBinding
            }
            1 => {
                destination = PredicateHolder(0);
                PredicateError::HolderOccupied
            }
            2 => {
                child(&input).expose(&mut output, destination).unwrap();
                assert_eq!(output.allocations, input.allocations);
                assert_eq!(output.values, input.values);
                PredicateError::InvalidBinding
            }
            _ => {
                for holder in 1..MAX_PREDICATE_INSTANCES {
                    let mut entry = input.predicates.inductive[&PredicateHolder(0)].clone();
                    entry.id = InductiveInstanceId(1000 + holder as u64);
                    output
                        .predicates
                        .inductive
                        .insert(PredicateHolder(holder as u32), entry);
                }
                destination = PredicateHolder(MAX_PREDICATE_INSTANCES as u32);
                PredicateError::Budget
            }
        };
        let before = output.clone();
        assert_eq!(
            child(&input).expose(&mut output, destination),
            Err(expected)
        );
        assert_eq!(output, before);
    }
}

#[test]
fn tail_location_cannot_be_reinterpreted_as_another_transfer_direction() {
    let (_, _, input, _, _) = nested();
    let mut output = input.clone();
    assert_eq!(
        child(&input).seal(&mut output),
        Err(PredicateError::InvalidBinding)
    );
    assert_eq!(
        visible(&input, 0).expose(&mut output, PredicateHolder(2)),
        Err(PredicateError::InvalidBinding)
    );
    assert_eq!(output, input);
}
