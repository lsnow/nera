//! N02: track the exact input permission through the two checked replacements.
use super::*;
use crate::verifier::{
    AbstractProvenance, FreeCapability, LivenessState, PermissionAuthority, PermissionAvailability,
    inductive::boundary::check_argument,
};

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
