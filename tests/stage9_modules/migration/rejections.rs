use super::*;
use nera::{
    session::{Incompatibility, ReuseError},
    verifier::owner_sets::{buckets, shared::Failure as Shared},
};

#[test]
fn wrong_domain_wrong_sort_and_an_evaluated_expression_are_not_pure_arguments() {
    let text = index(true);
    let p = issuer("index", &text)
        .verify_provider_protocol(
            "index",
            "lookup",
            &Demand::Indexed(joint::lookup()),
            &mut LogicBudget::default(),
        )
        .unwrap();
    for args in [
        "2usize,1usize",
        "3usize,0usize",
        "2,0",
        "2usize,0u64",
        "2usize,0usize+0usize",
        "2usize",
        "2usize,0usize,0usize",
        "2usize,unknown",
    ] {
        let caller = app(&INDEX.replace("2usize,0usize", args));
        assert!(
            matches!(
                caller.verify_caller("app", &[p.root()]),
                Err(CallerError::Unsupported(_))
            ),
            "{args}"
        );
    }
    let mut projected = p.root().computations().clone();
    projected.values_mut().next().unwrap().result = 41;
    assert!(matches!(
        app(&INDEX.replace("x==42", "x==41")).verify_caller("app", &[p.root()]),
        Err(CallerError::Unproved(_))
    ));
}

#[test]
fn exact_private_query_does_not_bypass_imprecise_closed_verification() {
    let text = index(false);
    let session = issuer("index", &text);
    let goal = Demand::Indexed(joint::lookup());
    let p = session
        .verify_provider_protocol("index", "lookup", &goal, &mut LogicBudget::default())
        .unwrap();
    let proof = app(INDEX).verify_caller("app", &[p.root()]).unwrap();
    let full = link("index", &text, INDEX);
    assert!(!full.verify("app").unwrap().is_checked());
    assert_eq!(
        full.link_application(&proof, &[], &[&p]).unwrap_err(),
        LinkError::ClosedVerification
    );
    // Another client asks only for an upper bound. The protocol still
    // rejects the first inconsistent private world. Neither program runs.
    let other="module app; use index::lookup; fn main()->u64 { let x=lookup(2usize,0usize); assert x<=42; return x; }".to_owned();
    let proof = app(&other).verify_caller("app", &[p.root()]).unwrap();
    let full = link("index", &text, &other);
    assert!(full.verify("app").unwrap().is_checked());
    assert!(
        matches!(full.link_application(&proof,&[],&[&p]),Err(LinkError::Protocol(e)) if matches!(*e,nera::session::protocol::Failure::Route{case:0,world:Some(_),..}))
    );
}

#[test]
fn ordinary_safety_cannot_issue_the_wrong_protocol_or_a_compensating_constant() {
    let demand = Demand::Shared(shared::spec(false));
    for (old, new, err) in [
        ("d.refs=up;", "d.refs=2;", Shared::Count),
        (
            "if n>=limit",
            "let wrapped=n+1; if n>=limit",
            Shared::Overflow,
        ),
        ("return answer;", "return 42;", Shared::Return),
    ] {
        let text = sharing().replace(old, new);
        let session = issuer("sharing", &text);
        assert!(session.verify_provider("sharing").is_ok());
        assert!(
            matches!(session.verify_provider_protocol("sharing","read",&demand,&mut LogicBudget::default()),Err(ProviderError::Shared(e)) if e==err),
            "{old}"
        );
    }
    let session = issuer("sharing", &sharing());
    for (name, goal) in [
        ("reserve", &demand),
        ("read", &Demand::Pool),
        ("unknown", &demand),
    ] {
        assert!(
            session
                .verify_provider_protocol("sharing", name, goal, &mut LogicBudget::default())
                .is_err()
        );
    }
    let text = index(true).replace("return hit;", "return 42;");
    let s = issuer("index", &text);
    s.verify_provider("index").unwrap();
    assert!(matches!(
        s.verify_provider_protocol(
            "index",
            "lookup",
            &Demand::Indexed(joint::lookup()),
            &mut LogicBudget::default()
        ),
        Err(ProviderError::Indexed(buckets::Failure::Return))
    ));
    let session = issuer("index", &index(false));
    let mut mixed = joint::lookup();
    mixed.query.max = 5;
    assert!(matches!(
        session.verify_provider_protocol(
            "index",
            "lookup",
            &Demand::Indexed(mixed),
            &mut LogicBudget::default()
        ),
        Err(ProviderError::Indexed(buckets::Failure::Split))
    ));
}

#[test]
fn same_shape_different_proof_and_same_contract_different_implementation() {
    let original = batch();
    let changed = original.replace("job.key=i;", "job.key=i+1;");
    let value = original.replace("return 42;", "return 41;");
    let sign = |s: &str| {
        issuer("batch", s)
            .verify_provider_protocol(
                "batch",
                "process",
                &Demand::Pool,
                &mut LogicBudget::default(),
            )
            .unwrap()
    };
    let (a, b, c) = (sign(&original), sign(&changed), sign(&value));
    let only = app(BATCH);
    let proof = only.verify_caller("app", &[a.root()]).unwrap();
    assert_eq!(proof.check_reuse(&only, &[b.root()]), Ok(ReuseKind::Exact));
    assert_eq!(a.root().summary(), c.root().summary());
    assert!(matches!(
        proof.check_reuse(&only, &[c.root()]),
        Err(ReuseError::Incompatible {
            reason: Incompatibility::Ensures,
            ..
        })
    ));
    let full = link("batch", &changed, BATCH);
    assert_eq!(
        full.link_application(&proof, &[], &[&a]).unwrap_err(),
        LinkError::Input("batch".into())
    );
    full.link_application(&proof, &[], &[&b])
        .unwrap()
        .replay(&full)
        .unwrap();
    assert!(matches!(
        link("batch", &value, BATCH).link_application(&proof, &[], &[&c]),
        Err(LinkError::Import { .. })
    ));
    let lost = original.replace("attach_owner(job,root);", "");
    assert!(
        issuer("batch", &lost)
            .verify_provider_protocol(
                "batch",
                "process",
                &Demand::Pool,
                &mut LogicBudget::default()
            )
            .is_err()
    );
}
