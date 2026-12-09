use super::*;

#[test]
fn unrelated_records_and_ended_loans_share_the_tail_check_budget() {
    let (state, _, action) = super::super::tests::opened();
    let Construction::OpaqueOpen(view) = &state.predicates.inductive[&action.holder].construction
    else {
        panic!()
    };
    let child = &state.predicates.inductive[&view.tail.as_ref().unwrap().holder];
    let remaining = (0..crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .find(|remaining| {
            let mut budget = LogicBudget::default();
            budget
                .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
                .unwrap();
            check(&state, child, &mut budget).is_ok()
        })
        .unwrap();
    for records in [true, false] {
        let mut larger = state.clone();
        for index in 0..20 {
            if records {
                let mut unrelated = child.clone();
                unrelated.id = InductiveInstanceId(1000 + u64::from(index));
                unrelated.construction = Construction::Base;
                larger
                    .predicates
                    .inductive
                    .insert(PredicateHolder(1000 + index), unrelated);
            } else {
                larger.loans.insert(
                    crate::VirLoanId::new(index),
                    AbstractLoan::new(
                        view.carrier.pointer.provenance(),
                        ByteRange::new(0, 1).unwrap(),
                        crate::VirLoanKind::Shared,
                        crate::VirBorrowRegionId::new(0),
                        None,
                        LoanActivity::Ended,
                    ),
                );
            }
        }
        let before = larger.clone();
        check(&larger, child, &mut LogicBudget::default()).unwrap();
        let mut budget = LogicBudget::default();
        budget
            .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
            .unwrap();
        assert_eq!(
            check(&larger, child, &mut budget),
            Err(InductiveCheckError::Branch(BranchError::Logic(
                LogicError::Budget
            )))
        );
        assert_eq!(larger, before);
    }
}

#[test]
fn detached_tail_requires_its_exact_live_parent_and_unique_ledger_location() {
    let (state, _, action) = super::super::tests::opened();
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::OpaqueOpen(view) = &parent.construction else {
        panic!()
    };
    let snapshot = view.tail.as_ref().unwrap();
    let child = &state.predicates.inductive[&snapshot.holder];
    assert!(child.construction.carrier().is_none());
    assert!(child.branch().is_none());
    assert_eq!(
        state.allocations.len(),
        1,
        "no allocation is synthesized for the raw tail"
    );
    assert_eq!(
        state
            .values
            .values()
            .filter(|v| matches!(v, AbstractValue::Permission(_)))
            .count(),
        1
    );
    closed::check(&state, child, &mut LogicBudget::default()).unwrap();
    for fault in 0..9 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.predicates.inductive.remove(&action.holder);
            }
            1 => {
                bad.predicates
                    .inductive
                    .get_mut(&action.holder)
                    .unwrap()
                    .stale = true
            }
            2 => {
                bad.predicates
                    .inductive
                    .get_mut(&action.holder)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .id = InductiveOpeningId(u64::MAX)
            }
            3 => {
                bad.predicates
                    .inductive
                    .get_mut(&snapshot.holder)
                    .unwrap()
                    .arguments = parent.arguments.clone()
            }
            4 => {
                bad.predicates
                    .inductive
                    .insert(PredicateHolder(999), child.clone());
            }
            5 => {
                bad.predicates
                    .sealed_inductive
                    .insert(child.id, child.clone());
            }
            6 => {
                bad.values.insert(
                    view.carrier.binding.unwrap().permission,
                    AbstractValue::Permission(view.carrier.permission),
                );
            }
            7 => bad
                .allocation_mut(view.carrier.allocation)
                .unwrap()
                .set_liveness(LivenessState::Dead),
            _ => {
                bad.values.insert(
                    VirValueId::new(999),
                    AbstractValue::Permission(view.permission()),
                );
            }
        }
        let before = bad.clone();
        assert!(
            closed::check(
                &bad,
                &bad.predicates.inductive[&snapshot.holder],
                &mut LogicBudget::default()
            )
            .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, before);
    }
}

#[test]
fn parent_refold_cannot_drop_replace_or_relocate_its_tail_obligation() {
    let (state, definition, action) = super::super::tests::opened();
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::OpaqueOpen(view) = &parent.construction else {
        panic!()
    };
    let snapshot = view.tail.as_ref().unwrap();
    for fault in 0..4 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.predicates.inductive.remove(&snapshot.holder);
            }
            1 => {
                bad.predicates
                    .inductive
                    .get_mut(&snapshot.holder)
                    .unwrap()
                    .id = InductiveInstanceId(u64::MAX)
            }
            2 => {
                let child = bad.predicates.inductive.remove(&snapshot.holder).unwrap();
                bad.predicates.inductive.insert(PredicateHolder(999), child);
            }
            _ => {
                bad.predicates
                    .inductive
                    .get_mut(&snapshot.holder)
                    .unwrap()
                    .construction = Construction::Base
            }
        }
        let before = bad.clone();
        assert!(
            transfer_action(
                &bad,
                &parent.memory,
                &definition,
                definition.module,
                &action
            )
            .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, before);
    }
    let restored = transfer_action(
        &state,
        &parent.memory,
        &definition,
        definition.module,
        &action,
    )
    .unwrap();
    assert_eq!(restored.predicates.inductive.len(), 1);
    assert!(!restored.predicates.inductive.contains_key(&snapshot.holder));
    assert_eq!(restored.predicates.inductive[&action.holder].id, parent.id);
}

#[test]
fn child_identity_exhaustion_does_not_partially_open_or_consume_the_parent() {
    let (state, definition, action) = super::super::tests::opened();
    let parent = &state.predicates.inductive[&action.holder];
    let mut closed = transfer_action(
        &state,
        &parent.memory,
        &definition,
        definition.module,
        &action,
    )
    .unwrap();
    closed.next_predicate_scope = u64::MAX - 1;
    let mut unfold = action.clone();
    let InductiveActionKind::Fold { carrier, witnesses } = unfold.kind else {
        panic!()
    };
    unfold.kind = InductiveActionKind::Unfold { carrier, witnesses };
    let before = closed.clone();
    assert_eq!(
        transfer_action(
            &closed,
            &parent.memory,
            &definition,
            definition.module,
            &unfold
        ),
        Err(InductiveCheckError::Resource(PredicateError::Budget))
    );
    assert_eq!(closed, before);
}
