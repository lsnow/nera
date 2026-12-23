//! N02: track the exact input permission through the two checked replacements.
use super::*;
use crate::verifier::{
    AbstractProvenance, FreeCapability, LivenessState, PermissionAuthority, PermissionAvailability,
    inductive::boundary::check_argument,
};

#[test]
fn detached_head_changes_lists_only_via_an_atomic_fresh_fold() {
    let source = crate::SourceFile::from_text(
        "transfer.nera",
        include_str!("../../../../../../spec/cases/verify/intrusive-transfer.nera"),
    );
    let output = crate::analyze(&source);
    let unit = output.vir().unwrap().as_unit();
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let request = |i: usize| typed_request(unit, &actions[i], pred, 0).unwrap();
    let item = request(29);
    let holder = PredicateHolder(item.holder);
    let binding = item.head().unwrap();
    let mut generations = std::collections::BTreeSet::new();
    let mut owner = None;
    // Remove from A, insert into B, remove from B, insert into A.
    for (index, count, other) in [(31, 2, 34), (36, 3, 33), (42, 2, 33), (48, 3, 43)] {
        let input = before(unit, actions[index].location);
        let group = actions[index..index + count].iter().collect::<Vec<_>>();
        let frame = PredicateHolder(request(other).holder);
        let untouched = input.inductive_predicate_instance(frame).unwrap();
        assert!(untouched.is_folded());
        let inserting = count == 3;
        assert_eq!(input.has_detached_head(holder), inserting);
        assert_eq!(input.inductive_direct_child(holder).is_none(), inserting);
        assert!(generations.insert(input.inductive_predicate_instance(holder).unwrap().id()));
        let Some(AbstractValue::Permission(p)) = input.value(binding.permission) else {
            panic!()
        };
        assert_eq!(p.authority(), PermissionAuthority::Owner);
        assert_eq!(p.availability(), PermissionAvailability::Available);
        assert_eq!(owner.get_or_insert(*p), p);
        assert_eq!(group_len(&input, &group), count);
        let run =
            |s: &ResourceState, budget: &mut LogicBudget| relink(unit, &group, pred, 0, s, budget);
        let mut budget = LogicBudget::default();
        let checked = run(&input, &mut budget).unwrap();
        assert_eq!(checked.inductive_predicate_instance(frame), Some(untouched));
        assert_eq!(checked.allocations(), input.allocations());
        assert_eq!(checked.value(binding.pointer), input.value(binding.pointer));
        assert!(run(&checked, &mut LogicBudget::default()).is_err());
        if inserting {
            assert_eq!(request(index + 1).head(), Some(binding));
            assert!(checked.inductive_predicate_instance(holder).is_none());
            assert_eq!(
                checked.value(binding.permission),
                Some(&AbstractValue::Permission(
                    p.with_availability(PermissionAvailability::Consumed)
                ))
            );
            let mut missing = input.clone();
            *missing.value_mut(binding.permission).unwrap() =
                AbstractValue::Permission(p.with_availability(PermissionAvailability::Consumed));
            assert!(matches!(
                run(&missing, &mut LogicBudget::default()),
                Err(ActionFailure::Rejected(PredicateError::MissingAuthority))
            ));
            // Even exhausting the last audit step keeps the receipt live.
            let mut short = LogicBudget::default();
            short.charge(budget.remaining() + 1).unwrap();
            let mut copy = input.clone();
            assert!(matches!(
                copy.try_replace(|s| run(s, &mut short)),
                Err(ActionFailure::Rejected(PredicateError::Budget))
            ));
            assert_eq!(copy, input);
        } else {
            assert!(checked.has_detached_head(holder));
            assert_ne!(
                checked.inductive_opening(holder),
                input.inductive_opening(holder)
            );
            assert_eq!(
                checked.value(binding.permission),
                input.value(binding.permission)
            );
        }
    }
}

#[test]
fn extraction_receipt_survives_a_failed_or_repeated_reinsertion() {
    let src = include_str!("../../../../../../spec/cases/verify/intrusive-reinsert.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("move.nera", src));
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    let unit = resolved.as_unit();
    let pred = &unit.specs.predicates()[0];
    let main = &resolved.runtime().functions[0];
    // The only three consecutive grouped folds outside the construction.
    let actions = unit
        .specs
        .predicate_actions()
        .windows(3)
        .find(|a| {
            a[0].location.function() == main.id
                && a[0].location.block() != Some(main.entry)
                && a.iter().all(|p| p.location == a[0].location)
        })
        .unwrap()
        .iter()
        .collect::<Vec<_>>();
    let VirLocation::Instruction { block, ordinal, .. } = actions[0].location else {
        panic!()
    };
    let ops = &main
        .blocks
        .iter()
        .find(|b| b.id == block)
        .unwrap()
        .instructions;
    let states = report.functions()[&main.id].cfg().blocks()[&block]
        .instruction_states()
        .unwrap();
    let i = ordinal as usize;
    // Instruction snapshots include the following specification actions;
    // reconstruct the pre-fold state by transferring just the last write.
    let transfer = crate::verifier::transfer::transfer_instruction_sequence_with_memory(
        &states[i - 1],
        &ops[i..=i],
        &unit.memory,
    )
    .unwrap();
    assert!(transfer.all_obligations_proven());
    let input = transfer.state();
    let receipt = typed_request(unit, actions[1], pred, 0).unwrap();
    let holder = PredicateHolder(receipt.holder);
    let token = receipt.head().unwrap().permission;
    assert!(input.has_detached_head(holder));
    let run = |s: &ResourceState, b: &mut LogicBudget| relink(unit, &actions, pred, 0, s, b);
    let mut full = LogicBudget::default();
    let checked = run(input, &mut full).unwrap();
    assert_eq!(&checked, &states[i]);
    assert!(checked.inductive_predicate_instance(holder).is_none());
    assert!(checked.unaccounted_result().is_none());
    assert!(run(&checked, &mut Default::default()).is_err());
    let mut short = LogicBudget::default();
    short.charge(full.remaining() + 1).unwrap();
    let mut copy = input.clone();
    assert!(matches!(
        copy.try_replace(|s| run(s, &mut short)),
        Err(ActionFailure::Rejected(PredicateError::Budget))
    ));
    assert_eq!(&copy, input);
    let Some(AbstractValue::Permission(p)) = copy.value_mut(token) else {
        panic!()
    };
    p.mark_consumed();
    assert!(run(&copy, &mut Default::default()).is_err());
}

#[test]
fn singleton_replacement_requires_the_same_owner_and_base_and_retires_the_opening() {
    // Replay just the edit phase with the real graph constructors in one block.
    let graph = include_str!("../../../../../../spec/cases/modules/graph/graph.nera");
    let (setup, _) = graph.split_once("    // Follow").unwrap();
    let (_, edit) = graph
        .split_once("    unfold Edge(a,y,z);\n    a.jump=y;")
        .unwrap();
    let src = format!(
        "{}    let sum=0;\n    unfold Edge(a,y,z);\n    a.jump=y;{edit}",
        setup
            .replace("module graph;", "")
            .replace("pub fn walk(rounds:u64)", "fn main()")
    );
    let out = crate::analyze(&crate::SourceFile::from_text("edit.nera", src));
    let unit = out.vir().unwrap().as_unit();
    let pred = &unit.specs.predicates()[0];
    let actions = unit.specs.predicate_actions();
    let request = |i: usize| typed_request(unit, &actions[i], pred, 0).unwrap();
    let mut state = before(unit, actions[7].location);
    let holder = PredicateHolder(request(7).holder);
    let other = PredicateHolder(request(3).holder);
    let head = request(7).head().unwrap();
    let run = |state: &ResourceState, i: usize| transfer(unit, &actions[i], pred, 0, state);
    let saved = state.clone();
    let old = state.inductive_predicate_instance(holder).unwrap().id();
    assert!(state.inductive_opening(holder).is_some());
    let Some(AbstractValue::Permission(p)) = state.value(head.permission).copied() else {
        panic!()
    };
    let mut missing = state.clone();
    *missing.value_mut(head.permission).unwrap() =
        AbstractValue::Permission(p.with_availability(PermissionAvailability::Consumed));
    assert!(matches!(
        run(&missing, 7),
        Err(ActionFailure::Rejected(PredicateError::MissingAuthority))
    ));
    // The former observation no longer describes the edited field.
    assert!(state.try_replace(|s| run(s, 1)).is_err());
    assert_eq!(state, saved);
    state.try_replace(|s| run(s, 7)).unwrap();
    assert_ne!(
        state.inductive_predicate_instance(holder).unwrap().id(),
        old
    );
    assert!(state.inductive_opening(holder).is_none());
    assert!(state.inductive_direct_child(holder).is_none());
    let reopened = run(&state, 14).unwrap();
    assert_eq!(
        reopened.inductive_direct_child(holder).unwrap(),
        saved.inductive_direct_child(holder).unwrap()
    );
    assert_eq!(
        state.inductive_predicate_instance(other),
        saved.inductive_predicate_instance(other)
    );
    assert_eq!(state.allocations(), saved.allocations());
    assert_eq!(
        state.value(head.permission),
        Some(&AbstractValue::Permission(
            p.with_availability(PermissionAvailability::Consumed)
        ))
    );
    assert!(run(&state, 7).is_err());
    assert!(run(&state, 6).is_err());
}

#[test]
fn n02_insertion_consumes_and_removal_returns_the_same_owner() {
    let source = crate::SourceFile::from_text(
        "ownership.nera",
        include_str!("../../../../../../spec/cases/verify/node-relink-ownership.nera"),
    );
    let analyzed = crate::analyze(&source);
    let unit = analyzed.vir().unwrap().as_unit();
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let d = definition(pred, 0).unwrap();
    let request = |i: usize| typed_request(unit, &actions[i], pred, 0).unwrap();
    let apply = |state: &ResourceState, group: &[crate::VirPredicateAction]| {
        let group = group.iter().collect::<Vec<_>>();
        assert_eq!(group_len(state, &group), group.len());
        relink(unit, &group, pred, 0, state, &mut LogicBudget::default()).unwrap()
    };
    let (item, main, other) = (request(9), request(10), request(2));
    let item_holder = PredicateHolder(item.holder);
    let item_binding = item.head().unwrap();
    let permission = |state: &ResourceState| match state.value(item_binding.permission) {
        Some(AbstractValue::Permission(p)) => *p,
        _ => panic!("missing item permission"),
    };
    let check_main = |state: &ResourceState| {
        check_argument(
            state,
            &unit.memory,
            &d,
            PredicateHolder(main.holder),
            &main.parameters,
            main.head().unwrap(),
            &mut LogicBudget::default(),
        )
        .unwrap();
    };

    let input = before(unit, actions[8].location);
    let original = permission(&input);
    assert_eq!(original.authority(), PermissionAuthority::Owner);
    assert_eq!(original.free_capability(), FreeCapability::Yes);
    assert_eq!(original.availability(), PermissionAvailability::Available);
    let AbstractProvenance::Known(item_id) = original.provenance() else {
        panic!("item must have a real allocation")
    };
    let other_holder = PredicateHolder(other.holder);
    let other_instance = input.inductive_predicate_instance(other_holder).unwrap();
    let other_binding = other.head().unwrap();
    let Some(AbstractValue::Permission(other_owner)) = input.value(other_binding.permission) else {
        panic!("missing independent owner")
    };
    let AbstractProvenance::Known(other_id) = other_owner.provenance() else {
        panic!("other segment must have a real allocation")
    };
    assert_ne!(item_id, other_id);
    assert!(input.inductive_predicate_instance(item_holder).is_none());

    let inserted = apply(&input, &actions[8..11]);
    check_main(&inserted);
    assert_eq!(inserted.allocations(), input.allocations());
    assert_eq!(
        permission(&inserted).availability(),
        PermissionAvailability::Consumed
    );
    assert_eq!(
        inserted.allocation(item_id).unwrap().liveness(),
        LivenessState::Live
    );
    assert!(inserted.inductive_predicate_instance(item_holder).is_none());

    let opened = before(unit, actions[14].location);
    let old_item = opened
        .inductive_predicate_instance(item_holder)
        .unwrap()
        .id();
    let detached = apply(&opened, &actions[14..16]);
    check_main(&detached);
    assert_eq!(detached.allocations(), opened.allocations());
    assert_eq!(permission(&detached), original);
    assert_eq!(
        detached.value(item_binding.pointer),
        input.value(item_binding.pointer)
    );
    assert_ne!(
        detached
            .inductive_predicate_instance(item_holder)
            .unwrap()
            .id(),
        old_item
    );
    assert!(detached.inductive_direct_child(item_holder).is_none());

    // The source writes through the returned authority then performs a real
    // free before opening either remaining node. Its pending finish cannot
    // affect either the sealed remainder or the independent open segment.
    let freed = before(unit, actions[16].location);
    assert_eq!(
        permission(&freed).availability(),
        PermissionAvailability::Consumed
    );
    assert_eq!(
        freed.allocation(item_id).unwrap().liveness(),
        LivenessState::Dead
    );
    let finished = transfer(unit, &actions[16], pred, 0, &freed).unwrap();
    let main_holder = PredicateHolder(main.holder);
    for state in [&freed, &finished] {
        check_main(state);
        assert_eq!(
            state.inductive_predicate_instance(main_holder),
            detached.inductive_predicate_instance(main_holder)
        );
    }
    for state in [&inserted, &opened, &detached, &freed, &finished] {
        assert_eq!(
            state.inductive_predicate_instance(other_holder),
            Some(other_instance)
        );
        assert_eq!(
            state.value(other_binding.permission),
            Some(&AbstractValue::Permission(*other_owner))
        );
        assert_eq!(state.allocation(other_id), input.allocation(other_id));
    }
    assert!(finished.inductive_predicate_instance(item_holder).is_none());
}
