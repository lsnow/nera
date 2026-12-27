use super::*;
use nera::{
    predicate_logic::LogicError,
    verifier::owner_sets::symbolic::{Direction, Law, World},
};

#[test]
fn arbitrary_rest_is_a_binder_not_a_list_of_test_nodes() {
    for direction in [Direction::Insert, Direction::Take] {
        let b = &mut LogicBudget::default();
        let (law, d) = Law::propose("Task", direction, b).unwrap();
        assert_eq!(law.element(), &"Task");
        let proof = law.replay(&d, b).unwrap();
        assert_eq!(
            d.steps.len(),
            if direction == Direction::Insert { 9 } else { 8 }
        );
        // The same replayed derivation is instantiated after checking. No
        // element, key, permission SSA or concrete size occurs in the proof.
        for n in [0, 1, 3, 23] {
            let rest = (0..n).collect();
            let whole = (0..=n).collect();
            proof.compare(&rest, n, &whole, b).unwrap();
            assert_eq!(
                proof.compare(&rest, n, &(1..=n + 1).collect(), b),
                Err(LogicError::Unproved)
            );
        }
        let mut wrong = d.clone();
        wrong.steps.reverse();
        assert!(law.replay(&wrong, b).is_err());
    }
}

#[test]
fn both_laws_instantiate_against_the_same_four_permissions_without_transport() {
    let ex = Example::new(FLAT);
    let changes = ex.changes();
    let plain = ex.check(&changes).unwrap();
    let world = World::new(&ex.v, ex.f).unwrap();
    let (checked, work) = measure(|| {
        world
            .check(&ex.plan, &changes, &mut LogicBudget::default())
            .unwrap()
    });
    assert_eq!(work.programs, 0);
    assert_eq!(checked.partition.events, plain.events);
    assert_eq!(checked.partition.replay, plain.replay);
    assert!(
        ex.plan
            .steps
            .iter()
            .all(|s| !matches!(s.rule, Rule::Transport { .. }))
    );
    let w = &checked.witnesses;
    assert_eq!(
        (w.births.len(), w.transfers.len(), w.retired.len()),
        (4, 12, 4)
    );
    for (birth, i) in w.births.iter().zip(0..4) {
        assert_eq!(birth.allocation, ex.id(i));
        assert!(
            matches!(ex.instructions().nth(ordinal(birth.site)).unwrap(),I::Allocate{pointer_result,..} if pointer_result.id==ex.owners[i].pointer)
        );
    }
    let object = |i: usize| w.births[i].object;
    assert_eq!(
        w.retired.iter().map(|&(_, id)| id).collect::<Vec<_>>(),
        [3, 2, 1, 0].map(object)
    );
    for &(site, _) in &w.retired {
        assert!(matches!(
            ex.instructions().nth(ordinal(site)),
            Some(I::Free { .. })
        ))
    }
    let mut sizes = [0usize; 2];
    let mut at = [Loose; 4];
    let mut revisions = [0; 4];
    let mut legs = 0;
    for t in &w.transfers {
        let i = ex
            .owners
            .iter()
            .position(|&b| b == t.before.binding)
            .unwrap();
        assert_eq!(t.object, object(i));
        assert_eq!((t.from, t.before.revision), (at[i], revisions[i]));
        let pool = |p| {
            if p == A {
                0
            } else {
                assert_eq!(p, B);
                1
            }
        };
        if t.from != Loose {
            legs += 1;
            sizes[pool(t.from)] -= 1;
            assert_eq!(t.source_rest, Some(sizes[pool(t.from)]))
        } else {
            assert_eq!(t.source_rest, None)
        }
        if t.to != Loose {
            legs += 1;
            assert_eq!(t.target_rest, Some(sizes[pool(t.to)]));
            sizes[pool(t.to)] += 1;
        } else {
            assert_eq!(t.target_rest, None)
        }
        revisions[i] += 1;
        at[i] = t.to;
        assert_eq!(t.revision, revisions[i]);
    }
    assert_eq!(
        (legs, sizes, at, revisions),
        (14, [0, 0], [Loose; 4], [2, 3, 4, 3])
    );
    assert_eq!(ex.run(), [3, 2, 1, 0]);
    let replayed = world
        .replay(&ex.plan, &changes, w, &mut LogicBudget::default())
        .unwrap();
    assert_eq!(replayed.witnesses, *w);
    let (cost, full) = (
        checked.partition.logic_steps,
        replayed.partition.logic_steps,
    );
    assert_eq!((plain.logic_steps, cost, full), (232, 1397, 1417));
    let mut low = LogicBudget::default();
    low.charge(MAX_SUBSTITUTION_NODES - full + 1).unwrap();
    assert_eq!(
        world.replay(&ex.plan, &changes, w, &mut low),
        Err(E::Budget)
    );
    let mut exact = LogicBudget::default();
    exact.charge(MAX_SUBSTITUTION_NODES - full).unwrap();
    assert_eq!(
        world.replay(&ex.plan, &changes, w, &mut exact),
        Ok(replayed)
    );
    for extra in [0, 1] {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - cost + extra).unwrap();
        let result = world.check(&ex.plan, &changes, &mut b);
        if extra == 0 {
            assert_eq!(result, Ok(checked.clone()))
        } else {
            assert_eq!(result, Err(E::Budget))
        }
    }
}
fn ordinal(site: VirLocation) -> usize {
    let VirLocation::Instruction { ordinal, .. } = site else {
        panic!()
    };
    ordinal as usize
}

#[test]
fn names_can_change_only_with_a_complete_identity_preserving_bijection() {
    use nera::predicate_logic::sets::{Arena, Bindings, Term};
    let ex = Example::new(FLAT);
    let b = &mut LogicBudget::default();
    let births = |b: &mut LogicBudget| {
        World::new(&ex.v, ex.f)
            .unwrap()
            .check(&ex.plan, &ex.changes(), b)
            .unwrap()
            .witnesses
            .births
    };
    let original = births(b);
    let foreign = births(b);
    let mut left = Arena::new("Node").unwrap();
    let mut right = Arena::new("Node").unwrap();
    let x = left.input(1, b).unwrap();
    let y = left.input(2, b).unwrap();
    let rest = left.intern(Term::Variable(0), b).unwrap();
    let a = right.input(91, b).unwrap();
    let c = right.input(5, b).unwrap();
    let tail = right.intern(Term::Variable(7), b).unwrap();
    let l = left.replay(&[], &[], b).unwrap();
    let r = right.replay(&[], &[], b).unwrap();
    let bindings = Bindings {
        objects: [(x, original[0].object), (y, original[1].object)].into(),
        variables: [(rest, [original[2].object, original[3].object].into())].into(),
    };
    let model = l.instantiate(&bindings, b).unwrap();
    let mut renamed = Bindings {
        objects: [(a, original[1].object), (c, original[0].object)].into(),
        variables: [(tail, bindings.variables[&rest].clone())].into(),
    };
    let pairs = [(x, c), (y, a)];
    let vars = [(rest, tail)];
    let right = r.instantiate(&renamed, b).unwrap();
    model.agree(&right, &pairs, &vars, b).unwrap();
    assert_eq!(
        model.agree(&right, &pairs, &[], b),
        Err(LogicError::Unbound)
    );
    assert_eq!(
        model.agree(&right, &[(x, c), (y, c)], &vars, b),
        Err(LogicError::DuplicateName)
    );
    assert_eq!(
        model.agree(&right, &[(x, a), (y, c)], &vars, b),
        Err(LogicError::Unproved)
    );
    renamed.objects.insert(c, foreign[0].object);
    assert_eq!(
        model.agree(&r.instantiate(&renamed, b).unwrap(), &pairs, &vars, b),
        Err(LogicError::Unproved)
    );
}

#[test]
fn bogus_birth_foreign_world_stale_member_and_wrong_owner_never_supply_a_token() {
    let ex = Example::new(FLAT);
    let changes = ex.changes();
    let world = World::new(&ex.v, ex.f).unwrap();
    let other = World::new(&ex.v, ex.f).unwrap();
    let good = world
        .check(&ex.plan, &changes, &mut LogicBudget::default())
        .unwrap()
        .witnesses;
    let foreign = other
        .check(&ex.plan, &changes, &mut LogicBudget::default())
        .unwrap()
        .witnesses;
    for i in 0..7 {
        let mut bad = good.clone();
        match i {
            0 => bad.births[0].object = good.births[1].object,
            1 => bad.births.push(good.births[0]),
            2 => bad.transfers[4].object = foreign.transfers[4].object,
            3 => bad.transfers[4].before.revision -= 1,
            4 => bad.transfers[4].object = good.transfers[5].object,
            5 => bad.retired.swap(1, 2),
            _ => bad.transfers[4].source_rest = Some(0),
        }
        assert_eq!(
            world.replay(&ex.plan, &changes, &bad, &mut LogicBudget::default()),
            Err(E::Symbolic(LogicError::StaleInstance))
        );
    }
    let mut bad = changes.clone();
    bad[0].owners.push(changes[0].owners[0]);
    assert_eq!(
        world.check(&ex.plan, &bad, &mut LogicBudget::default()),
        Err(E::Duplicate(changes[0].before, ex.id(0)))
    );
    let mut bad = changes.clone();
    bad[2].owners[0].binding.permission = ex.owners[0].permission;
    assert_eq!(
        world.replay(&ex.plan, &bad, &good, &mut LogicBudget::default()),
        Err(E::Binding(bad[2].before, ex.id(1)))
    );
    let mut bad = changes.clone();
    bad[2].from = Loose;
    assert_eq!(
        world.check(&ex.plan, &bad, &mut LogicBudget::default()),
        Err(E::Source(bad[2].before, ex.id(1)))
    );
    let mut plan = ex.plan.clone();
    let missing = plan.steps.pop().unwrap();
    assert_eq!(
        world.replay(&plan, &changes, &good, &mut LogicBudget::default()),
        Err(E::Replay(ReplayError::Missing(missing.site)))
    );
}

#[test]
fn actual_token_rename_preserves_identity_but_reentry_invalidates_an_old_claim() {
    let ex = Example::new(
        "struct Job { k:u64, } fn main()->u64 { let x=alloc<Job>(1); x.k=42; let y=x; let n=y.k; free(y); return n; }",
    );
    let world = World::new(&ex.v, ex.f).unwrap();
    let at = ex.first(|op| matches!(op, I::PermissionMove { .. }));
    let read = ex.first(|op| matches!(op, I::Load { .. }));
    let mut changes = vec![Change {
        before: at,
        from: Loose,
        to: A,
        owners: vec![ex.claim(0, 0)],
    }];
    let I::PermissionMove { result, .. } = ex.instructions().nth(ordinal(at)).unwrap() else {
        panic!()
    };
    for (i, (from, to)) in [(A, Loose), (Loose, A), (A, Loose)].into_iter().enumerate() {
        let mut claim = ex.claim(0, i + 1);
        claim.binding.permission = result.id;
        changes.push(Change {
            before: read,
            from,
            to,
            owners: vec![claim],
        });
    }
    let proof = world
        .check(&ex.plan, &changes, &mut LogicBudget::default())
        .unwrap();
    let w = proof.witnesses;
    assert_eq!(w.births.len(), 1);
    for (i, t) in w.transfers.iter().enumerate() {
        assert_eq!(t.object, w.births[0].object);
        assert_eq!(t.before.revision, i);
        assert_eq!(t.revision, i + 1);
    }
    assert_ne!(
        w.transfers[0].before.binding.permission,
        w.transfers[1].before.binding.permission
    );
    changes[3].owners[0] = changes[1].owners[0];
    assert_eq!(
        world.check(&ex.plan, &changes, &mut LogicBudget::default()),
        Err(E::Stale(read, ex.id(0)))
    );
    changes[1].owners[0] = ex.claim(0, 1);
    assert_eq!(
        world.check(&ex.plan, &changes, &mut LogicBudget::default()),
        Err(E::Binding(read, ex.id(0)))
    );
}
