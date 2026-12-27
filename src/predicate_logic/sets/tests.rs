use super::*;
use Fact::*;
use Term::*;

#[test]
fn interning_is_scoped_and_disjointness_is_not_name_inequality() {
    let b = &mut LogicBudget::default();
    let mut a = Arena::new("Job").unwrap();
    let mut other = Arena::new("Job").unwrap();
    let x = a.input(0, b).unwrap();
    let y = a.input(1, b).unwrap();
    let l = a.intern(Singleton(x), b).unwrap();
    let r = a.intern(Singleton(y), b).unwrap();
    let sum = a.intern(Union(l, r), b).unwrap();
    assert_eq!(a.intern(Union(l, r), b), Ok(sum));
    assert_eq!(a.node_count(), 3);
    assert_eq!(
        a.intern(Singleton(other.input(0, b).unwrap()), b),
        Err(E::StaleInstance)
    );
    assert_eq!(other.intern(Union(l, r), b), Err(E::StaleInstance));
    let d = Disjoint(l, r);
    let proof = [
        Step {
            rule: Rule::Given(0),
            fact: d,
        },
        Step {
            rule: Rule::Union { disjoint: 0 },
            fact: Formed(sum),
        },
    ];
    assert_eq!(a.replay(&[], &proof, b).unwrap_err(), E::Unproved);
    let premises = [d];
    let conditional = a.replay(&premises, &proof, b).unwrap();
    let bindings = |v| Bindings {
        objects: [(x, 8), (y, v)].into(),
        variables: BTreeMap::new(),
    };
    assert_eq!(
        conditional.instantiate(&bindings(8), b).unwrap_err(),
        E::Unproved
    );
    assert_eq!(
        conditional
            .instantiate(&bindings(9), b)
            .unwrap()
            .value(sum)
            .unwrap(),
        &[8, 9].into()
    );
    assert_eq!(
        a.replay(&[Disjoint(l, l)], &[], b).unwrap_err(),
        E::Unproved
    );
    let duplicate = a.intern(Union(l, l), b).unwrap();
    assert_ne!(l, duplicate);
    assert_eq!(
        a.replay(
            &premises,
            &[
                proof[0],
                Step {
                    rule: proof[1].rule,
                    fact: Formed(duplicate)
                }
            ],
            b
        )
        .unwrap_err(),
        E::Unproved
    );
}

#[test]
fn empty_is_not_an_unbound_variable_and_removal_requires_membership() {
    let b = &mut LogicBudget::default();
    let mut a = Arena::new(7).unwrap();
    let x = a.input(2, b).unwrap();
    let empty = a.intern(Empty, b).unwrap();
    let v = a.intern(Variable(2), b).unwrap();
    let d = a.intern(Without(v, x), b).unwrap();
    let steps = [
        Step {
            rule: Rule::Empty,
            fact: Disjoint(empty, v),
        },
        Step {
            rule: Rule::Empty,
            fact: Subset(empty, v),
        },
        Step {
            rule: Rule::Given(0),
            fact: Member(x, v),
        },
        Step {
            rule: Rule::Without { member: 2 },
            fact: Formed(d),
        },
    ];
    assert_eq!(
        a.replay(&[Member(x, empty)], &steps, b).unwrap_err(),
        E::Unproved
    );
    assert_eq!(a.replay(&[Member(x, d)], &[], b).unwrap_err(), E::Unproved);
    assert_eq!(a.replay(&[], &[steps[3]], b).unwrap_err(), E::InvalidNode);
    let p = [Member(x, v)];
    let checked = a.replay(&p, &steps, b).unwrap();
    let mut m = Bindings {
        objects: [(x, 5)].into(),
        variables: BTreeMap::new(),
    };
    assert_eq!(checked.instantiate(&m, b).unwrap_err(), E::Unbound);
    m.variables.insert(v, [6].into());
    assert_eq!(checked.instantiate(&m, b).unwrap_err(), E::Unproved);
    m.variables.insert(v, [5, 6].into());
    assert_eq!(
        checked.instantiate(&m, b).unwrap().value(d).unwrap(),
        &[6].into()
    );
}

#[test]
fn shared_nodes_do_not_make_exponential_trees_or_allow_circular_evidence() {
    let b = &mut LogicBudget::default();
    let mut a = Arena::new(()).unwrap();
    let mut s = a.intern(Empty, b).unwrap();
    for _ in 1..MAX_EXPRESSION_NODES {
        s = a.intern(Union(s, s), b).unwrap()
    }
    assert_eq!(a.intern(Union(s, s), b), Err(E::Budget));
    assert_eq!(
        a.replay(
            &[],
            &[Step {
                rule: Rule::Union { disjoint: 0 },
                fact: Formed(s)
            }],
            b
        )
        .unwrap_err(),
        E::InvalidNode
    );
    assert_eq!(a.replay(&[Formed(s)], &[], b).unwrap_err(), E::Unproved);
    assert_eq!(
        a.replay(
            &[],
            &[Step {
                rule: Rule::Empty,
                fact: Disjoint(s, s)
            }],
            b
        )
        .unwrap_err(),
        E::Unproved
    );
    let m = Bindings::<u8> {
        objects: BTreeMap::new(),
        variables: BTreeMap::new(),
    };
    assert!(
        a.replay(&[], &[], b)
            .unwrap()
            .instantiate(&m, b)
            .unwrap()
            .value(s)
            .unwrap()
            .is_empty()
    );
}
