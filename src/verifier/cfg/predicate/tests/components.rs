//! Use actual local fold positions, not fabricated initial heaps.
use super::*;

const SOURCE: &str = include_str!("../../../../../tests/support/fold-components.nera");

fn unit() -> VirUnit {
    let src = crate::SourceFile::from_text("components.nera", SOURCE);
    let out = crate::analyze(&src);
    out.vir().unwrap().as_unit().clone()
}

fn group(unit: &VirUnit, start: usize, n: usize) -> Vec<Fold> {
    let actions: Vec<_> = unit.specs.predicate_actions()[start..start + n]
        .iter()
        .collect();
    let p = &unit.specs.predicates()[actions[0].predicate.get() as usize];
    let module = unit
        .source_map
        .source_span_for_origin(p.origin)
        .unwrap()
        .source
        .get();
    assert!(actions.iter().all(|a| a.location == actions[0].location));
    decode_folds(unit, &actions, module).unwrap()
}

#[test]
fn all_connected_folds_replay_in_any_order_with_an_open_frame() {
    let u = unit();
    // Exchange equal-width pairs; split into two singletons and one pair
    // (the pair connects both sources); combine all three; split four ways.
    for (start, n) in [(6, 2), (10, 3), (16, 1), (18, 4)] {
        let at = u.specs.predicate_actions()[start].location;
        let input = before(&u, at);
        let folds = group(&u, start, n);
        let run = |fs: &[Fold], b: &mut LogicBudget| input.fold_product(&u.memory, fs, b);
        let mut b = LogicBudget::default();
        let expected = run(&folds, &mut b).unwrap();
        let cost = MAX_SUBSTITUTION_NODES - b.remaining();
        assert_eq!(expected.predicate_instances().len(), n + 1);
        assert_eq!(
            expected
                .predicate_instances()
                .values()
                .filter(|p| !p.is_folded())
                .count(),
            1
        );
        assert!(input.repartition_links(&folds).is_err());
        let mut short = LogicBudget::default();
        short.charge(MAX_SUBSTITUTION_NODES - cost + 1).unwrap();
        let mut state = input.clone();
        assert_eq!(
            state.try_replace(|s| s.fold_product(&u.memory, &folds, &mut short)),
            Err(PredicateError::Budget)
        );
        assert_eq!(state, input);
        // Exercise proposal and explicit checking independently. Retain
        // the original located action IDs even in the reordered raw table.
        let mut count = 0;
        for mut rank in 0..(1..=n).product::<usize>() {
            let mut order: Vec<_> = (0..n).collect();
            for i in 0..n {
                order.swap(i, i + rank % (n - i));
                rank /= n - i;
            }
            let reordered: Vec<_> = order.iter().map(|&i| folds[i].clone()).collect();
            let mut exact = LogicBudget::default();
            exact.charge(MAX_SUBSTITUTION_NODES - cost).unwrap();
            assert_eq!(run(&reordered, &mut exact), Ok(expected.clone()));
            assert_eq!(exact.remaining(), 0);
            let mut raw = u.clone();
            let actions = raw.specs.predicate_actions_mut();
            for (j, i) in order.into_iter().enumerate() {
                actions[start + j].kind = u.specs.predicate_actions()[start + i].kind.clone();
                actions[start + j].predicate = u.specs.predicate_actions()[start + i].predicate;
            }
            actions.truncate(start + n);
            let mut result = input.clone();
            let findings = apply_unit(&raw, at, &mut result).unwrap();
            assert_eq!(findings.len(), n);
            assert!(
                findings
                    .iter()
                    .all(|f| f.obligation.status() == ObligationStatus::Proven)
            );
            assert_eq!(result, expected);
            count += 1;
        }
        assert_eq!(count, (1..=n).product::<usize>());
    }
}

#[test]
fn disconnected_folds_are_not_one_cut_and_the_last_rejection_is_atomic() {
    let u = unit();
    let at = u.specs.predicate_actions()[18].location;
    let input = before(&u, at);
    let all = group(&u, 18, 5);
    let run = |fs: &[Fold]| input.fold_product(&u.memory, fs, &mut LogicBudget::default());
    let expected = run(&all[..4]).unwrap();
    // Four owners plus the unrelated open z have exact total coverage, but
    // treating z as part of the same transaction would invent a dependency.
    assert_eq!(run(&all), Err(PredicateError::InvalidBinding));
    let mut raw = u.clone();
    raw.specs.predicate_actions_mut().truncate(23);
    let mut complete = input.clone();
    let checks = apply_unit(&raw, at, &mut complete).unwrap();
    assert!(
        checks
            .iter()
            .all(|f| f.obligation.status() == ObligationStatus::Proven)
    );
    assert!(
        complete
            .predicate_instances()
            .values()
            .all(|p| p.is_folded())
    );
    assert!(
        input
            .regroup(&u.memory, &all, &complete, 0, &mut LogicBudget::default())
            .is_err()
    );
    // A bad frame refold after the complete cut cannot undo that cut.
    raw.specs.predicate_actions_mut()[22].kind = u.specs.predicate_actions()[18].kind.clone();
    let mut state = input.clone();
    let checks = apply_unit(&raw, at, &mut state).unwrap();
    assert!(
        checks[..4]
            .iter()
            .all(|f| f.obligation.status() == ObligationStatus::Proven)
    );
    assert_eq!(checks[4].obligation.status(), ObligationStatus::Unknown);
    assert_eq!(state, expected);
    // Conversely a bad last leaf inside the component cannot close any
    // earlier singleton. Keep all four permission SSA names distinct.
    let actions = raw.specs.predicate_actions_mut();
    actions.truncate(22);
    let Action::Fold { bindings, .. } = &mut actions[21].kind else {
        panic!()
    };
    bindings[0].pointer = all[0].2[0].pointer;
    let mut state = input.clone();
    let checks = apply_unit(&raw, at, &mut state).unwrap();
    assert_eq!(checks.len(), 4);
    assert!(
        checks
            .iter()
            .all(|f| f.obligation.status() == ObligationStatus::Unknown)
    );
    assert_eq!(state, input);
    for i in 0..4 {
        let mut bad = all[..4].to_vec();
        bad.remove(i);
        assert!(run(&bad).is_err());
        let mut bad = all[..4].to_vec();
        bad[i].2[0] = all[4].2[0];
        assert!(run(&bad).is_err());
        let mut bad = all[..4].to_vec();
        bad[i].2[0] = all[(i + 1) % 4].2[0];
        assert!(run(&bad).is_err());
    }
}

#[test]
fn reused_holders_keep_their_own_first_carriers_even_in_an_equal_width_exchange() {
    let u = unit();
    let input = before(&u, u.specs.predicate_actions()[6].location);
    let mut folds = group(&u, 6, 2);
    let run = |fs: &[Fold]| input.fold_product(&u.memory, fs, &mut LogicBudget::default());
    assert!(run(&folds).is_ok());
    for i in 0..2 {
        folds[i].2.reverse();
        assert_eq!(run(&folds), Err(PredicateError::InvalidBinding));
        folds[i].2.reverse();
    }
    let [left, right] = folds.as_mut_slice() else {
        panic!()
    };
    std::mem::swap(&mut left.0, &mut right.0);
    assert_eq!(run(&folds), Err(PredicateError::InvalidBinding));
    folds[0].0 = PredicateHolder(90);
    folds[1].0 = PredicateHolder(91);
    assert_eq!(run(&folds), Err(PredicateError::InvalidBinding));
}
