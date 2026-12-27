//! Optional mathematical interpretations of actual Nera operations.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, LogicError as E, MAX_SUBSTITUTION_NODES, models::Nat},
    verification::{
        VerificationPreview,
        arithmetic::{Sum, addition},
        verify_source,
    },
};

fn program(src: &str) -> (VerificationPreview, VirLocation) {
    let v = verify_source(&SourceFile::from_text("word.nera", src), Default::default());
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.frontend_issues(),
        v.diagnostics()
    );
    let mut location = None;
    for f in v.validated_unit().unwrap().runtime().functions {
        for block in &f.blocks {
            for (index, op) in block.instructions.iter().enumerate() {
                if matches!(op.instruction, VirInstruction::WordAdd { .. }) {
                    assert!(
                        location
                            .replace(VirLocation::Instruction {
                                function: f.id,
                                block: block.id,
                                ordinal: index as u64
                            })
                            .is_none()
                    );
                }
            }
        }
    }
    (v, location.unwrap())
}

#[test]
fn checked_wrapping_addition_is_not_always_an_equation_on_naturals() {
    for (x, y) in [(41, 1), (u64::MAX, 0), (u64::MAX, 1)] {
        let (v, site) = program(&format!("fn main()->u64 {{ let x={x}; return x+{y}; }}"));
        let old = v.verification().unwrap().clone();
        let expected = x
            .checked_add(y)
            .map(|n| {
                vec![Sum {
                    case: 0,
                    lower: Nat(n.into()),
                    upper: Nat(n.into()),
                }]
            })
            .ok_or(E::Overflow);
        assert_eq!(addition(&v, site, &mut LogicBudget::default()), expected);
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        assert_eq!(
            interpret(unit.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(x.wrapping_add(y))]
        );
        assert_eq!(v.verification(), Some(&old));
    }
}

#[test]
fn every_guarded_origin_must_fit_even_when_the_client_takes_the_other_arm() {
    // An ordinary join that projected away the guard is not a precise
    // two-case proof, even though each literal fits.
    let (joined, site) = program(
        "fn main()->u64 {return pick(0);} fn pick(x:u64)->u64 {let mut n=41; if x!=0 {n=7;} return n+1;}",
    );
    assert_eq!(
        addition(&joined, site, &mut LogicBudget::default()),
        Err(E::Unproved)
    );
    // Frozen induction routes preserve Empty, Step/Take and Step/Retain.
    let src = include_str!("../support/pool-loop.nera")
        .replace(
            "let saved=root.link;",
            "let mut offset=41; let saved=root.link;",
        )
        .replace("root=tail;", "root=tail; offset=7;")
        .replace("i=i+1;", "i=offset+1;");
    let (v, site) = program(&src);
    let bounds = addition(&v, site, &mut LogicBudget::default()).unwrap();
    let mut sums = bounds
        .iter()
        .map(|s| (s.lower, s.upper))
        .collect::<Vec<_>>();
    sums.sort();
    assert_eq!(
        sums,
        [(Nat(8), Nat(8)), (Nat(42), Nat(42)), (Nat(42), Nat(42))]
    );
    let (bad, site) = program(&src.replace("offset=7", "offset=18446744073709551615"));
    assert_eq!(
        addition(&bad, site, &mut LogicBudget::default()),
        Err(E::Overflow)
    );
    for preview in [v, bad] {
        let unit = preview.validated_unit().unwrap().resolve().unwrap();
        assert_eq!(
            interpret(unit.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert!(preview.is_checked());
    }
}

#[test]
fn an_update_can_preserve_a_map_domain_and_an_order_can_change_with_the_same_set() {
    use nera::predicate_logic::{
        models::{
            maps,
            sequence::{Piece, Proof, Seq},
        },
        sets::{Arena, Bindings, Fact, Rule, Step, Term},
    };
    use std::collections::BTreeMap;
    let b = &mut LogicBudget::default();
    let mut k = Arena::new("key").unwrap();
    let mut v = Arena::new("value").unwrap();
    let x = k.input(0, b).unwrap();
    let y = k.input(1, b).unwrap();
    let value = v.input(0, b).unwrap();
    let keys = BTreeMap::from([(x, 7u64), (y, 8)]);
    let values = BTreeMap::from([(value, 42)]);
    let query = maps::Query {
        key: y,
        edits: vec![maps::Edit::Put(x, value)],
        distinct: vec![(x, y)],
    };
    let proof = maps::Proof {
        rules: vec![maps::Rule::Other(0), maps::Rule::Base],
        answer: maps::Answer::Original(y),
    };
    let q = query.replay(&k, &v, &proof, b).unwrap();
    let original = BTreeMap::from([(7, 17), (8, 42)]);
    let updated = q.instantiate(&original, &keys, &values, b).unwrap();
    assert_eq!(updated.get(7), updated.get(8));
    assert_eq!(
        updated.domain(b).unwrap(),
        original.keys().copied().collect()
    );
    let domain = k.intern(Term::Variable(0), b).unwrap();
    let minus = k.intern(Term::Without(domain, x), b).unwrap();
    let assumptions = [Fact::Member(x, domain)];
    let steps = [
        Step {
            rule: Rule::Given(0),
            fact: assumptions[0],
        },
        Step {
            rule: Rule::Without { member: 0 },
            fact: Fact::Formed(minus),
        },
    ];
    let derivation = k.replay(&assumptions, &steps, b).unwrap();
    let bindings = Bindings {
        objects: keys.clone(),
        variables: BTreeMap::from([(domain, updated.domain(b).unwrap())]),
    };
    let sets = derivation.instantiate(&bindings, b).unwrap();
    let delete = maps::Query {
        key: x,
        edits: vec![maps::Edit::Delete(x)],
        distinct: vec![],
    };
    let gone = delete
        .replay(
            &k,
            &v,
            &maps::Proof {
                rules: vec![maps::Rule::Same],
                answer: maps::Answer::Missing,
            },
            b,
        )
        .unwrap();
    let rest = gone.instantiate(&original, &keys, &values, b).unwrap();
    assert_eq!(&rest.domain(b).unwrap(), sets.value(minus).unwrap());
    let law = Proof::propose().replay(b).unwrap();
    let [a, c] = [x, y].map(|o| Seq::piece(Piece::One(o)));
    let first = a
        .concat(&c, law, b)
        .unwrap()
        .instantiate(&keys, &BTreeMap::new(), b)
        .unwrap();
    let other = c
        .concat(&a, law, b)
        .unwrap()
        .instantiate(&keys, &BTreeMap::new(), b)
        .unwrap();
    assert_eq!(&first.identities(b).unwrap(), sets.value(domain).unwrap());
    assert_eq!(first.identities(b), other.identities(b));
    assert_ne!(first, other);
    let bad = Bindings {
        objects: keys,
        variables: BTreeMap::from([(domain, rest.domain(b).unwrap())]),
    };
    assert!(derivation.instantiate(&bad, b).is_err());
}

#[test]
fn segment_order_lemma_rebinds_the_real_two_packages_at_the_call() {
    use nera::verifier::inductive::{
        InductiveResourceDefinition,
        transform::{TransformEffect, TransformRequest, verify_concatenation},
    };
    let src = include_str!("../../spec/cases/verify/auxiliary-concat-call.nera");
    let (v, _) = program(src);
    let unit = v.validated_unit().unwrap().as_unit();
    let main = &v.verification().unwrap().functions()[&unit.runtime.entry];
    let call = &main.summary().call_uses[0].observation;
    let w = call.concatenation.as_ref().unwrap();
    let [left, right] = w.inputs;
    let VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. }) =
        call.finding.unwrap().site()
    else {
        panic!()
    };
    let snapshots = main.cfg().blocks()[&block].instruction_conditional_states();
    let state = &snapshots[ordinal as usize - 1].cases()[call.case_ordinal];
    let helper = &unit.specs.helpers[w.helper as usize];
    let [decl] = unit.specs.predicates() else {
        panic!()
    };
    let Some(PredicateBody::Inductive(body)) = &decl.representation else {
        panic!()
    };
    let d = InductiveResourceDefinition {
        declaration: decl.id,
        module: helper.definition.module,
        body: (**body).clone(),
    };
    let mut request = TransformRequest {
        definition: &d,
        memory: &unit.memory,
        module: d.module,
        helper,
        arguments: &w.arguments,
        effect: TransformEffect::Concatenate {
            left,
            right,
            end: w.boundary,
            destination: left.holder,
        },
    };
    let report = verify_concatenation(state, &request, &mut LogicBudget::default()).unwrap();
    assert_eq!(report.whole.pieces().len(), 2);
    assert_eq!(report.left.pieces().len(), 1);
    assert_eq!(report.right.pieces().len(), 1);
    let mut wrong = w.arguments.clone();
    wrong.swap(1, 2);
    request.arguments = &wrong;
    assert!(verify_concatenation(state, &request, &mut LogicBudget::default()).is_err());
    for selection in w.inputs {
        let resumed = &snapshots[ordinal as usize].cases()[call.case_ordinal];
        assert_eq!(
            resumed
                .inductive_predicate_instance(selection.holder)
                .unwrap()
                .id(),
            selection.instance
        );
    }
    assert!(v.is_checked());
}

#[test]
fn a_single_good_execution_does_not_certify_every_operand_of_the_same_body() {
    let src =
        "fn main()->u64 {return inc(41);} fn inc(x:u64)->u64 {if x<100 {return x+1;} return 0;}";
    let (v, site) = program(src);
    let bounds = addition(&v, site, &mut LogicBudget::default()).unwrap();
    assert_eq!(
        bounds,
        [Sum {
            case: 0,
            lower: Nat(1),
            upper: Nat(100)
        }]
    );
    let mut short = LogicBudget::default();
    short.charge(MAX_SUBSTITUTION_NODES - 1).unwrap();
    assert_eq!(addition(&v, site, &mut short), Err(E::Budget));
    let (unbounded, site) =
        program(&src.replace("if x<100 {return x+1;} return 0;", "return x+1;"));
    assert_eq!(
        addition(&unbounded, site, &mut LogicBudget::default()),
        Err(E::Overflow)
    );
    assert!(unbounded.is_checked());
}
