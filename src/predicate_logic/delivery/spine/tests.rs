use super::*;
use crate::predicate_logic::{LogicType, inductive::*};

fn declaration(order: &[u32], witness: bool) -> InductiveDefinition<()> {
    use InductiveTerm::*;
    let [root, end, before, ..] = *order else {
        panic!()
    };
    let binder = |name: String| InductiveBinder {
        name,
        ty: LogicType::Address(()),
    };
    let equal = |left, right| AddressRelation {
        left,
        right,
        equal: true,
    };
    let mut d = InductiveDefinition {
        parameters: order.iter().map(|i| binder(i.to_string())).collect(),
        guard: equal(Parameter(end), Parameter(root)),
        base: Default::default(),
        step: Default::default(),
    };
    d.step.owns.push(Parameter(root));
    d.step.initialized.push(Parameter(root));
    d.step
        .relations
        .push(equal(Parameter(before), Field { root, field: 9 }));
    if let Some(&last) = order.get(3) {
        d.base
            .relations
            .push(equal(Parameter(last), Parameter(before)));
    }
    let mut child: Vec<_> = (0..order.len() as u32).map(Parameter).collect();
    child[before as usize] = Parameter(root);
    let link = Field { root, field: 13 };
    child[root as usize] = if witness {
        d.step.witnesses.push(InductiveWitness {
            binder: binder("link".into()),
            default: Some(link),
        });
        Witness {
            branch: BranchId::Step,
            index: 0,
        }
    } else {
        link
    };
    d.step.children.push(child);
    d
}

fn prefix(start: usize, length: usize, closed: bool) -> Prefix<usize> {
    let mut p = Prefix::new(start);
    for i in 1..length {
        p.record(start + i - 1, Some(start + i)).unwrap();
    }
    if closed {
        p.record(start + length - 1, None).unwrap();
    }
    p
}

#[test]
fn declared_spine_substitutes_every_parameter_under_permutation_and_default_witness() {
    let mut cases = 0;
    for arity in [3u32, 4] {
        for mut i in 0..arity.pow(arity) {
            let order: Vec<_> = (0..arity)
                .map(|_| {
                    let a = i % arity;
                    i /= arity;
                    a
                })
                .collect();
            if order
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
                != order.len()
            {
                continue;
            }
            for witness in [false, true] {
                let d = declaration(&order, witness);
                for closed in [false, true] {
                    let p = prefix(101, 17, closed);
                    let s = Spine::derive(&d, p.clone()).unwrap();
                    assert!(s.matches(&p));
                    for depth in 0..17 + usize::from(closed) {
                        let row = s.arguments(depth).unwrap();
                        assert_eq!(
                            row[order[0] as usize],
                            if depth == 17 { End } else { At(101 + depth) }
                        );
                        assert_eq!(row[order[1] as usize], End);
                        assert_eq!(
                            row[order[2] as usize],
                            if depth == 0 { Outside } else { At(100 + depth) }
                        );
                        if let Some(&last) = order.get(3) {
                            assert_eq!(row[last as usize], if closed { At(117) } else { Last });
                        }
                        assert_eq!(s.child(101 + depth), (depth < 16).then_some(102 + depth));
                    }
                    assert!(s.arguments(17 + usize::from(closed)).is_none());
                    cases += 1;
                }
            }
        }
    }
    assert_eq!(cases, 120);
}

#[test]
fn declared_spine_unifies_only_the_direct_subterm_across_open_and_closed_prefixes() {
    let mut cases = 0;
    for order in [&[2, 0, 1][..], &[1, 3, 0, 2]] {
        let d = declaration(order, true);
        for closed in [false, true] {
            let p = Spine::derive(&d, prefix(50, 9, closed)).unwrap();
            for done in [false, true] {
                for len in 1..=10 {
                    let q = Spine::derive(&d, prefix(700, len, done)).unwrap();
                    for offset in 0..8 {
                        let remaining = 8 - offset;
                        let possible = (!closed || len <= remaining) && (!done || remaining <= len);
                        assert_eq!(p.admits(50 + offset, &q), Some(possible));
                        cases += 1;
                    }
                    assert_eq!(p.admits(58, &q), None);
                    assert_eq!(p.admits(700, &q), None);
                }
            }
        }
    }
    assert_eq!(cases, 640);
}

#[test]
fn declared_spine_damaged_substitutions_never_exclude_a_required_continuation() {
    let d = declaration(&[1, 3, 0, 2], true);
    let parent = Spine::derive(&d, prefix(10, 4, false)).unwrap();
    let candidate = Spine::derive(&d, prefix(100, 1, true)).unwrap();
    assert_eq!(parent.admits(10, &candidate), Some(false));
    for row in 0..4 {
        for arg in 0..4 {
            let mut bad = parent.clone();
            bad.arguments[row][arg] = At(99);
            assert!(!bad.matches(parent.prefix()));
            assert_eq!(bad.admits(10, &candidate), None);
            assert_eq!(parent.admits(10, &bad), None);
        }
    }
    let mut skipped = parent.clone();
    skipped.arguments[1][1] = At(12);
    assert_eq!(skipped.child(10), None);
    for i in 0..4 {
        let mut wrong = d.clone();
        wrong.step.children[0][i] = InductiveTerm::Parameter(0);
        assert!(Spine::derive(&wrong, parent.prefix().clone()).is_none());
    }
    let mut wrong = d.clone();
    wrong.step.witnesses[0].default = None;
    assert!(Spine::derive(&wrong, parent.prefix().clone()).is_none());
    let mut other = d;
    other.step.witnesses[0].default = Some(InductiveTerm::Field { root: 1, field: 33 });
    let foreign = Spine::derive(&other, candidate.prefix().clone()).unwrap();
    assert_eq!(parent.admits(10, &foreign), None);
}
