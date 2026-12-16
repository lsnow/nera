mod ownership;
mod window;
use super::super::tests::before;
use super::*;
use crate::predicate_logic::{LogicBudget, inductive::BranchId};
use crate::verifier::{
    AbstractLoan, AbstractValue, ByteRange, LoanActivity, inductive::InductiveWitnessReference,
};

#[test]
fn both_replacements_preserve_the_same_opaque_suffix_and_outer_opening() {
    use crate::verifier::inductive::boundary::assume_parameter;
    let source = crate::SourceFile::from_text(
        "frame.nera",
        include_str!("../../../../../spec/cases/verify/node-relink-frame.nera"),
    );
    let output = crate::analyze(&source);
    let unit = output.vir().unwrap().as_unit();
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let entry = before(unit, actions[0].location);
    // Replace the explicit construction of the suffix with the real boundary
    // adapter. No constructor, length or endpoint equation may be assumed.
    let suffix = typed_request(unit, &actions[1], pred, 0).unwrap();
    let holder = PredicateHolder(suffix.holder);
    let (mut state, _assumption) = assume_parameter(
        &entry,
        &unit.memory,
        &definition(pred, 0).unwrap(),
        holder,
        &suffix.parameters,
        suffix.head().unwrap(),
        &mut Default::default(),
    )
    .unwrap();
    let original = state.inductive_predicate_instance(holder).unwrap().clone();
    assert_eq!(original.branch(), None);
    for a in &actions[2..8] {
        state = transfer(unit, a, pred, 0, &state).unwrap();
    }
    let outer = PredicateHolder(7);
    let opening = state.inductive_opening(outer).unwrap();
    let mut inner = state.inductive_direct_child(outer).unwrap();
    let ordinal = |index: usize| match actions[index].location {
        VirLocation::Instruction { ordinal, .. } => ordinal as usize,
        _ => panic!(),
    };
    let mut current = ordinal(7);
    for index in [8, 14] {
        for n in current + 1..=ordinal(index) {
            state = super::super::tests::instruction(&state, unit, n);
        }
        current = ordinal(index);
        let obligations = apply_unit(unit, actions[index].location, &mut state).unwrap();
        assert!(obligations.iter().all(|o| o.obligation.is_proven()));
        assert_eq!(state.inductive_predicate_instance(holder), Some(&original));
        assert_eq!(state.inductive_opening(outer), Some(opening));
        let new = state.inductive_direct_child(outer).unwrap();
        assert_ne!(inner, new);
        inner = new;
    }
}

fn fixture() -> crate::VirUnit {
    let source = crate::SourceFile::from_text(
        "replace.nera",
        include_str!("../../../../../spec/cases/verify/node-relink-replace.nera"),
    );
    crate::analyze(&source).vir().unwrap().as_unit().clone()
}

fn group(unit: &crate::VirUnit, start: usize) -> Vec<&crate::VirPredicateAction> {
    unit.specs.predicate_actions()[start..if start == 5 { 8 } else { 13 }]
        .iter()
        .collect()
}

#[test]
fn replacement_retires_old_openings_and_last_audit_failure_publishes_nothing() {
    let unit = fixture();
    let predicate = &unit.specs.predicates()[0];
    let d = definition(predicate, 0).unwrap();
    for start in [5, 11] {
        let actions = group(&unit, start);
        let input = before(&unit, actions[0].location);
        assert_eq!(group_len(&input, &actions), actions.len());
        let mut full = LogicBudget::default();
        let run = |s: &ResourceState, budget: &mut LogicBudget| {
            relink(&unit, &actions, predicate, 0, s, budget)
        };
        let output = run(&input, &mut full).unwrap();
        let mut short = LogicBudget::default();
        short.charge(full.remaining() + 1).unwrap();
        let mut state = input.clone();
        assert!(matches!(
            state.try_replace(|s| run(s, &mut short)),
            Err(ActionFailure::Rejected(PredicateError::Budget))
        ));
        assert_eq!(short.remaining(), 0);
        assert_eq!(state, input);
        assert_eq!(run(&state, &mut Default::default()).unwrap(), output);
        assert_eq!(output.allocations(), input.allocations());
        assert!(run(&output, &mut Default::default()).is_err());
        for id in 1..=if start == 5 { 2 } else { 3 } {
            let holder = PredicateHolder(id);
            let reference = InductiveWitnessReference {
                holder,
                instance: input.inductive_predicate_instance(holder).unwrap().id(),
                opening: input.inductive_opening(holder).unwrap(),
                branch: BranchId::Step,
                binder: 0,
                ty: d.body.step.witnesses[0].binder.ty,
            };
            let read = |s: &ResourceState| {
                s.opened_inductive_witness(&unit.memory, &d, 0, reference, &mut Default::default())
            };
            assert!(read(&input).is_ok());
            assert!(read(&output).is_err());
            assert_ne!(output.inductive_opening(holder), Some(reference.opening));
            assert_ne!(
                output.inductive_predicate_instance(holder).map(|i| i.id()),
                Some(reference.instance)
            );
        }
        let item = PredicateHolder(3);
        if start == 11 {
            assert!(output.inductive_opening(item).is_some());
            assert_eq!(output.inductive_direct_child(item), None);
            let Action::Inductive(r) = &unit.specs.predicate_actions()[9].kind else {
                panic!()
            };
            let owner = r.head().unwrap().permission;
            assert_eq!(output.value(owner), input.value(owner));
        } else {
            assert!(output.inductive_predicate_instance(item).is_none());
        }
    }
}

#[test]
fn replacement_rejects_foreign_or_duplicate_holders_before_consuming_any_owner() {
    let input_unit = fixture();
    let state = before(
        &input_unit,
        input_unit.specs.predicate_actions()[5].location,
    );
    for (index, holder) in [(5, 1), (6, 2), (7, 99), (7, 2)] {
        let mut unit = input_unit.clone();
        let Action::Inductive(a) = &mut unit.specs.predicate_actions_mut()[index].kind else {
            panic!()
        };
        a.holder = holder;
        let actions = group(&unit, 5);
        let mut current = state.clone();
        assert!(
            current
                .try_replace(|s| relink(
                    &unit,
                    &actions,
                    &unit.specs.predicates()[0],
                    0,
                    s,
                    &mut Default::default()
                ))
                .is_err()
        );
        assert_eq!(current, state);
    }
}

#[test]
fn replacement_rejects_live_loans_on_every_head_including_the_removed_owner() {
    let unit = fixture();
    for start in [5, 11] {
        let actions = group(&unit, start);
        let input = before(&unit, actions[0].location);
        for action in &unit.specs.predicate_actions()[5..8] {
            let Action::Inductive(r) = &action.kind else {
                panic!()
            };
            let Some(AbstractValue::Pointer(p)) = input.value(r.head().unwrap().pointer) else {
                panic!()
            };
            let mut state = input.clone();
            state
                .define_loan(
                    crate::VirLoanId::new(0),
                    AbstractLoan::new(
                        p.provenance(),
                        ByteRange::new(0, 8).unwrap(),
                        crate::VirLoanKind::Shared,
                        crate::VirBorrowRegionId::new(0),
                        None,
                        LoanActivity::Active,
                    ),
                )
                .unwrap();
            let original = state.clone();
            assert!(matches!(
                state.try_replace(|s| relink(
                    &unit,
                    &actions,
                    &unit.specs.predicates()[0],
                    0,
                    s,
                    &mut Default::default()
                )),
                Err(ActionFailure::Rejected(PredicateError::Borrowed))
            ));
            assert_eq!(state, original);
        }
    }
}
