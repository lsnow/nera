use super::*;
use crate::predicate_logic::sets::Arena;

#[test]
fn append_induction_requires_both_constructors_and_only_the_strict_tail() {
    use sequence::*;
    let b = &mut LogicBudget::default();
    let proof = Proof::propose();
    let law = proof.replay(b).unwrap();
    for step in [false, true] {
        for i in 0..if step {
            proof.step.len()
        } else {
            proof.base.len()
        } {
            let mut bad = proof.clone();
            if step {
                bad.step.remove(i);
            } else {
                bad.base.remove(i);
            }
            assert!(bad.replay(b).is_err());
        }
    }
    let mut swapped = proof.clone();
    swapped.step.rotate_right(1);
    swapped.base.reverse();
    assert_eq!(swapped.replay(b), Ok(law));
    for args in [
        [Variable::X, Variable::Y, Variable::Z],
        [Variable::Tail, Variable::Z, Variable::Y],
    ] {
        let mut bad = proof.clone();
        bad.step[2].rule = Rule::Induct(args);
        assert_eq!(bad.replay(b), Err(E::Unproved));
    }
    let mut bad = proof.clone();
    bad.base[0] = proof.step[2].clone();
    assert!(bad.replay(b).is_err());
    bad = proof.clone();
    bad.step[2].at.clear();
    assert!(bad.replay(b).is_err());
    let mut short = LogicBudget::default();
    short.charge(short.remaining() - 10).unwrap();
    assert_eq!(proof.replay(&mut short), Err(E::Budget));
}

#[test]
fn words_preserve_multiplicity_and_missing_bindings_never_mean_empty() {
    use sequence::{Piece::*, Proof, Seq};
    let b = &mut LogicBudget::default();
    let law = Proof::propose().replay(b).unwrap();
    let [x, y, z] = [One(1), Many(2), One(3)].map(Seq::piece);
    let left = x.concat(&y, law, b).unwrap().concat(&z, law, b).unwrap();
    let right = x.concat(&y.concat(&z, law, b).unwrap(), law, b).unwrap();
    assert_eq!(left, right);
    assert_eq!(left.occurrence(0, 1, b), Ok(()));
    assert_eq!(left.occurrence(1, 2, b), Err(E::MissingWitness));
    let twice = left.concat(&y, law, b).unwrap().length(b).unwrap();
    assert_eq!(twice.spans, [2, 2]);
    assert_eq!(twice.evaluate(&BTreeMap::new(), b), Err(E::Unbound));
    assert_eq!(
        twice.evaluate(&BTreeMap::from([(2, Nat(13))]), b),
        Ok(Nat(28))
    );
    assert_eq!(
        twice.evaluate(&BTreeMap::from([(2, Nat(u128::MAX))]), b),
        Err(E::Overflow)
    );
    let nodes = BTreeMap::from([(1, 17), (3, 18)]);
    assert_eq!(
        left.instantiate(&nodes, &BTreeMap::new(), b),
        Err(E::Unbound)
    );
    for count in [0, 1, 37] {
        let words = BTreeMap::from([(2, (100..100 + count).collect())]);
        let word = left.instantiate(&nodes, &words, b).unwrap();
        assert_eq!(word.length(), Nat((count + 2) as u128));
        assert_eq!(word.member(100, b), Ok(count > 0));
        assert_eq!(word.identities(b).unwrap().len(), count as usize + 2);
    }
    let duplicate = left
        .instantiate(&nodes, &BTreeMap::from([(2, vec![18])]), b)
        .unwrap();
    assert_eq!(duplicate.elements(), [17, 18, 18]);
    assert_eq!(duplicate.identities(b), Err(E::DuplicateName));
}

#[test]
fn read_after_write_requires_a_real_key_match_or_an_instantiated_disequality() {
    use maps::{Answer::*, Edit::*, Proof, Query, Rule::*};
    let b = &mut LogicBudget::default();
    let mut k = Arena::new("keys").unwrap();
    let mut v = Arena::new("objects").unwrap();
    let x = k.input(0, b).unwrap();
    let y = k.input(1, b).unwrap();
    let z = k.input(2, b).unwrap();
    let a = v.input(0, b).unwrap();
    let c = v.input(1, b).unwrap();
    let keys = BTreeMap::from([(x, 10), (y, 11), (z, 12)]);
    let values = BTreeMap::from([(a, 1), (c, 2)]);
    let initial = BTreeMap::from([(11, 9), (12, 7)]);
    for (key, rules, answer) in [
        (x, vec![Same], Value(c)),
        (y, vec![Other(0), Same], Missing),
        (z, vec![Other(1), Other(2), Other(1), Base], Original(z)),
    ] {
        let q = Query {
            key,
            edits: vec![Put(x, a), Delete(y), Put(x, c)],
            distinct: vec![(x, y), (z, x), (y, z)],
        };
        let p = Proof { rules, answer };
        let checked = q.replay(&k, &v, &p, b).unwrap();
        assert_eq!(checked.answer(), answer);
        let map = checked.instantiate(&initial, &keys, &values, b).unwrap();
        assert_eq!(map.get(10), Some(2));
        assert_eq!(map.get(11), None);
        assert_eq!(map.get(12), Some(7));
        assert_eq!(map.domain(b).unwrap(), BTreeSet::from([10, 12]));
        let mut alias = keys.clone();
        alias.insert(y, 10);
        assert_eq!(
            checked.instantiate(&initial, &alias, &values, b),
            Err(E::Unproved)
        );
        let mut missing = values.clone();
        missing.remove(&a);
        assert_eq!(
            checked.instantiate(&initial, &keys, &missing, b),
            Err(E::Unbound)
        );
        let mut bogus = p.clone();
        bogus.answer = Value(a);
        assert!(q.replay(&k, &v, &bogus, b).is_err());
        bogus = p.clone();
        bogus.rules.pop();
        assert!(q.replay(&k, &v, &bogus, b).is_err());
        bogus = p.clone();
        bogus.rules[0] = Other(2);
        assert!(q.replay(&k, &v, &bogus, b).is_err());
        let mut foreign = q.clone();
        foreign.edits[0] = Put(x, x);
        assert_eq!(foreign.replay(&k, &v, &p, b).unwrap_err(), E::StaleInstance);
        if key != x {
            let mut unknown = q.clone();
            unknown.distinct.clear();
            assert_eq!(
                unknown.replay(&k, &v, &p, b).unwrap_err(),
                E::MissingWitness
            );
        }
    }
}

#[test]
fn mathematical_results_and_all_machine_bindings_are_separate_obligations() {
    use Operation::*;
    let b = &mut LogicBudget::default();
    let limit = Nat(u64::MAX.into());
    let large = limit.apply(Add, Nat(1), b).unwrap();
    assert!(large > limit);
    assert_eq!(large.word(), Err(E::Overflow));
    assert_eq!(Nat(u128::MAX).apply(Add, Nat(1), b), Err(E::Overflow));
    assert_eq!(Nat(1).apply(Sub, limit, b), Err(E::Unproved));
    assert_eq!(limit.apply(Max, large, b), Ok(large));
    let exact = WordEquation {
        left: Nat(9),
        op: Sub,
        right: Nat(7),
        result: Nat(2),
    };
    assert_eq!(exact.check([9, 7, 2], b), Ok(()));
    for wrong in [[9, 7, 3], [8, 7, 2], [9, 6, 2]] {
        assert_eq!(exact.check(wrong, b), Err(E::Unproved))
    }
    let hidden = WordEquation {
        left: large,
        op: Sub,
        right: large,
        result: Nat(0),
    };
    assert_eq!(hidden.check([0; 3], b), Err(E::Overflow));
}
