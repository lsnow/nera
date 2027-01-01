//! Use actual local fold positions, not fabricated initial heaps.
use super::*;

const SOURCE: &str = include_str!("../../../../../tests/support/fold-components.nera");

const TYPED: &str = include_str!("../../../../../tests/support/fold-typed.nera");

fn unit() -> VirUnit {
    from_source(SOURCE)
}

fn from_source(source: &str) -> VirUnit {
    let src = crate::SourceFile::from_text("components.nera", source);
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
fn typed_components_preserve_each_carrier_and_reject_wrong_declarations() {
    let u = from_source(TYPED);
    let actions = u.specs.predicate_actions();
    for (start, n) in [(3, 1), (6, 2)] {
        let input = before(&u, actions[start].location);
        let folds = group(&u, start, n);
        let run = |fs: &[Fold], b: &mut LogicBudget| input.fold_product(&u.memory, fs, b);
        let mut b = LogicBudget::default();
        let result = run(&folds, &mut b).unwrap();
        let mut exact = LogicBudget::default();
        exact.charge(b.remaining()).unwrap();
        assert_eq!(run(&folds, &mut exact), Ok(result.clone()));
        assert_eq!(exact.remaining(), 0);
        let mut short = LogicBudget::default();
        short.charge(b.remaining() + 1).unwrap();
        let mut state = input.clone();
        assert_eq!(
            state.try_replace(|s| s.fold_product(&u.memory, &folds, &mut short)),
            Err(PredicateError::Budget)
        );
        assert_eq!(state, input);
        // Even a one-output proof must consume the current named opening.
        // An ordinary Fold is no substitute for a missing component.
        let a = &actions[start];
        let decl = &u.specs.predicates()[a.predicate.get() as usize];
        assert!(finite_transfer(&u, a, decl, folds[0].1.module(), &input).is_err());
        for k in 0..n {
            for fault in 0..4 {
                let mut bad = folds.clone();
                let args = &mut bad[k].2;
                match fault {
                    0 => args.swap(0, 1),
                    1 => args.swap(1, 2), // right type, wrong post-write links
                    2 => args[1].permission = args[2].permission,
                    _ => args[1].pointer = args[0].pointer,
                }
                assert!(run(&bad, &mut LogicBudget::default()).is_err());
            }
        }
        if n == 1 {
            // Fully initialized concrete storage is not permission to change
            // the declared byte requirement of a transported Page.
            let weaker = from_source(&TYPED.replacen(
                "initialized(x,0usize..1usize)",
                "initialized(x.next,0usize..1usize)",
                1,
            ));
            let prior = before(&weaker, weaker.specs.predicate_actions()[start].location);
            assert_eq!(
                prior.fold_product(
                    &weaker.memory,
                    &group(&weaker, start, n),
                    &mut LogicBudget::default()
                ),
                Err(PredicateError::WrongDeclaration)
            );
        } else {
            let mut reversed = folds.clone();
            reversed.reverse();
            assert_eq!(
                run(&reversed, &mut LogicBudget::default()),
                Ok(result.clone())
            );
            input
                .regroup(&u.memory, &folds, &result, 0, &mut LogicBudget::default())
                .unwrap();
            // Same ID, memory layout and actual links. A different checked
            // body cannot be substituted, even consistently on both outputs.
            let other = from_source(&TYPED.replace("h.next==x; x.next==y;", "x.next==y;"));
            let altered = group(&other, start, n);
            for changed in 1..=n {
                let mut bad = folds.clone();
                for i in 0..changed {
                    bad[i].1 = altered[i].1.clone();
                }
                assert_eq!(
                    run(&bad, &mut LogicBudget::default()),
                    Err(PredicateError::WrongDeclaration)
                );
            }
        }
    }
}

#[test]
fn single_named_refold_cannot_certify_uninitialized_neighbors_or_use_a_fallback() {
    let source = "struct Cell { value:u64, next:ptr<Cell>, }
    predicate Link(x:ptr<Cell>) { owns(x); initialized(x.next,0usize..1usize); x.next==null<Cell>(); }
    fn main()->u64 { let x=alloc<Cell>(1); x.next=null<Cell>(); fold Link(x);
    unfold Link(x); assert true; fold Link(x); assert true;
    unfold Link(x); free(x); finish Link(x); return 42; }";
    let u = from_source(source);
    let a = &u.specs.predicate_actions()[2];
    let input = before(&u, a.location);
    let folds = group(&u, 2, 1);
    let (holder, def, args) = &folds[0];
    let mut state = input.clone();
    let checks = apply_unit(&u, a.location, &mut state).unwrap();
    assert_eq!(checks.len(), 1);
    assert_eq!(checks[0].obligation.status(), ObligationStatus::Proven);
    assert_eq!(
        state,
        input
            .fold_product(&u.memory, &folds, &mut LogicBudget::default())
            .unwrap()
    );
    assert_eq!(input.allocations(), state.allocations());
    assert!(
        input
            .regroup(&u.memory, &folds, &state, 0, &mut LogicBudget::default())
            .is_err()
    );
    let effect = PredicateEffect::Fold {
        holder: *holder,
        bindings: args.clone(),
    };
    assert_eq!(
        transfer_predicate(&input, def, def.module(), &effect).unwrap_err(),
        PredicateError::WrongDeclaration
    );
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
        let (holder, frame) = expected
            .predicate_instances()
            .iter()
            .find(|(_, p)| !p.is_folded())
            .unwrap();
        assert_eq!(&input.predicate_instances()[holder], frame);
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
