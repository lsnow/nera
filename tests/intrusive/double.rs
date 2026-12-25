//! One opaque owning chain, with a second one retained across both walk exits.
use super::{stream_tests::owners, *};
use nera::{
    interface_contract::{EffectTarget::*, SealedExit},
    session::{ProviderError, ReuseKind},
    verifier::summary::{Knowledge, ResourceName},
};
use std::collections::BTreeSet;

fn issue(src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("double", src)]), Default::default())
        .unwrap()
        .verify_provider("double")
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("held", src)]), Default::default(), "held::main").unwrap()
}

#[test]
fn double_early_and_terminal_exits_restore_every_owner_and_keep_the_other_list() {
    let provider = issue(DOUBLE).unwrap();
    assert_eq!(provider.verified_function_count(), 3);
    let public = provider.root().summary();
    assert_eq!(&public.contracts().segments, public.opaque_types());
    assert_eq!(public.contracts().segments.len(), 1);
    assert!(public.module().types.is_empty() && public.contracts().predicates.is_empty());
    for private in [
        "prev",
        "next",
        "InductiveChild",
        "Chain(",
        "payload_offsets",
    ] {
        assert!(
            !format!("{:?}", provider.root()).contains(private),
            "{private}"
        );
    }
    let client = application(HELD);
    let proof = client.verify_caller("held", &[provider.root()]).unwrap();
    let imports = &proof.assumptions()["double"];
    assert_eq!(proof.calls().len(), 7);
    for (i, call) in proof.calls().iter().enumerate() {
        let effect = &imports.effects[&call.target];
        let expected = match i {
            0 | 1 => SealedExit::SegmentCreated,
            4 | 6 => SealedExit::SegmentReleased,
            _ => {
                assert_eq!(effect.may_read, [Parameter(0)].into());
                assert!(effect.may_write.is_empty() && effect.may_free.is_empty());
                SealedExit::SegmentReturned
            }
        };
        assert_eq!(imports.exits[&call.target], expected);
    }
    let full = held(DOUBLE, HELD);
    let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 42);
    let report = linked.preview().verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().audit_complete && f.summary().state == SummaryState::Closed)
    );
    let walk = report
        .functions()
        .values()
        .find(|f| {
            f.summary()
                .inductive
                .as_ref()
                .is_some_and(|i| !i.consumes_segment)
        })
        .unwrap();
    assert_eq!(walk.cfg().returns().len(), 2);
    let summary = walk.summary();
    let Knowledge::Known(reads) = &summary.effects.may_read else {
        panic!()
    };
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let child = ResourceName::InductiveChild { parameter: 0 };
    let ranges = |name| {
        reads
            .iter()
            .filter(|r| r.resource == name)
            .map(|r| &r.range)
            .collect::<Vec<_>>()
    };
    assert_eq!(ranges(root.clone()).len(), 2);
    assert_eq!(ranges(root), ranges(child));
    let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
    let [left, right, short, zero, second, long, first] = entry.summary().call_uses.as_slice()
    else {
        panic!()
    };
    let a = owners(left, true);
    let b = owners(right, true);
    assert_eq!((a.len(), b.len()), (3, 3));
    assert_eq!(a.iter().chain(&b).collect::<BTreeSet<_>>().len(), 6);
    for (call, original) in [(short, &a), (zero, &b), (long, &a)] {
        assert_eq!(
            call.observation
                .worlds
                .iter()
                .map(|w| w.return_evidence)
                .collect::<BTreeSet<_>>(),
            [0, 1].into()
        );
        assert_eq!(&owners(call, false), original);
    }
    assert_eq!(owners(second, false), b);
    assert_eq!(owners(first, false), a);
    for exit in entry.cfg().returns() {
        for id in a.iter().chain(&b) {
            let obj = exit.state().allocation(*id).unwrap();
            assert_eq!(
                (obj.liveness(), obj.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
    }
}

#[test]
fn double_explicit_and_inferred_transport_pay_the_same_public_debts() {
    let original = issue(DOUBLE_EXPLICIT).unwrap();
    let inferred = issue(DOUBLE).unwrap();
    assert_eq!(original.root().effects(), inferred.root().effects());
    let client = application(HELD);
    let proof = client.verify_caller("held", &[original.root()]).unwrap();
    assert_eq!(
        proof.check_reuse(&client, &[inferred.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = held(DOUBLE, HELD);
    assert!(full.link_application(&proof, &[], &[&original]).is_err());
    let compare = |src, provider: &VerifiedProvider| {
        let session = held(src, HELD);
        let linked = session.link_application(&proof, &[], &[provider]).unwrap();
        linked.replay(&session).unwrap();
        let report = linked.preview().verification().unwrap();
        assert!(report.is_memory_checked_core0() && report.trust_report().entries().is_empty());
        let entry = linked.validated_unit().as_unit().runtime.entry;
        let calls = &report.functions()[&entry].summary().call_uses;
        let physical = calls
            .iter()
            .enumerate()
            .map(|(i, call)| owners(call, i < 2))
            .collect::<Vec<_>>();
        let exits = report
            .functions()
            .values()
            .map(|f| (f.cfg().returns().len(), f.summary().effects.clone()))
            .collect::<Vec<_>>();
        (physical, exits, run(linked.validated_unit()))
    };
    assert_eq!(
        compare(DOUBLE_EXPLICIT, &original),
        compare(DOUBLE, &inferred)
    );
}

#[test]
fn double_changed_spine_and_reordered_fields_need_new_issuance_but_not_new_client_facts() {
    let original = issue(DOUBLE).unwrap();
    let caller = application(HELD);
    let proof = caller.verify_caller("held", &[original.root()]).unwrap();
    let changed = longer_double();
    let fresh = issue(&changed).unwrap();
    assert_eq!(
        proof.check_reuse(&caller, &[fresh.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = held(&changed, HELD);
    assert!(full.link_application(&proof, &[], &[&original]).is_err());
    let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 43);
    let entry = linked.validated_unit().as_unit().runtime.entry;
    let calls = &linked.preview().verification().unwrap().functions()[&entry]
        .summary()
        .call_uses;
    for (i, sites) in [(0, &[2, 5, 6][..]), (1, &[3, 4][..])] {
        let ids = owners(&calls[i], true);
        assert_eq!(ids.len(), 4);
        for &site in sites {
            assert_eq!(ids, owners(&calls[site], false));
        }
    }
}

#[test]
fn double_wrong_prior_unpaid_owner_and_erased_limit_are_not_client_operations() {
    let p = issue(DOUBLE).unwrap();
    let reject = |src: &str| {
        application(src)
            .verify_caller_detailed("held", &[p.root()])
            .unwrap_err()
    };
    for (old, new, at, reason) in [
        (
            "walk(right,",
            "walk(left,",
            "left,",
            "expected a live package of the declared type",
        ),
        (
            "destroy(again,",
            "destroy(moved,",
            "moved,",
            "expected a live package of the declared type",
        ),
        (
            "null<List>(),limit",
            "&raw mut *right,limit",
            "&raw",
            "expected the segment's typed null endpoint",
        ),
        (
            "null<List>(),0",
            "null<u64>(),0",
            "null<u64>",
            "expected the segment's typed null endpoint",
        ),
        (
            "destroy(second,null<List>(),null<List>()",
            "destroy(second,null<List>(),&raw mut *moved",
            "&raw",
            "expected the segment's typed null endpoint",
        ),
    ] {
        let src = HELD.replace(old, new);
        let failure = reject(&src);
        assert!(
            matches!(failure.error,CallerError::Unsupported(e) if e==reason),
            "{new}: {failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            HELD.find(old).unwrap() + new.find(at).unwrap()
        );
    }
    let bad = HELD.replace("null<List>(),limit", "&raw mut *right,limit");
    let v = held(DOUBLE, &bad).verify("held").unwrap();
    assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==bad.find("walk(left").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))));
    let unpaid = HELD.replace("let ignored=destroy(second,null<List>(),null<List>());", "");
    assert!(
        matches!(reject(&unpaid).error,CallerError::OutstandingOwner(s) if s.start()==unpaid.find("return value;").unwrap())
    );
    let bad = HELD.replace("let limit=1;", "let limit=true;");
    let failure = reject(&bad);
    assert!(
        matches!(failure.error, CallerError::Frontend(span,_) if span.start()==bad.find(",limit)").unwrap()+1),
        "{failure:?}"
    );
}

#[test]
fn double_each_backlink_and_the_actual_prior_are_checked_without_a_last_axiom() {
    for (old, new, site) in [
        ("first.prev=nil", "first.prev=c", "fold Chain(first"),
        ("middle.prev=a", "middle.prev=nil", "fold Chain(middle"),
        ("last.prev=b", "last.prev=a", "fold Chain(last"),
        ("prior=before", "prior=end", "assert view.prev"),
        ("prior=current", "prior=next", "assert view.prev"),
        (
            "return root;\n}",
            "assert prior==end;return root;\n}",
            "assert prior==end",
        ),
        (
            "destroy(saved,end,address)",
            "destroy(saved,end,before)",
            "return destroy(",
        ),
    ] {
        let src = DOUBLE.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{new}")
        };
        assert!(ds.iter().any(|d|d.source_span().start()==src.find(site).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if match site.split_whitespace().next().unwrap(){
            "fold"=>matches!(o.kind(),K::PredicateActionValid{..}),
            "assert"=>matches!(o.kind(),K::CheckTrue{..}),
            _=>matches!(o.kind(),K::PredicateInterfaceValid{..}),
        })),"{new}");
    }
}

#[test]
fn double_restored_write_is_not_a_read_only_public_return() {
    let src = DOUBLE.replace(
        "let view=&*current;",
        "let view=&mut *current; let old=view.prev; view.prev=end; view.prev=old;",
    );
    let full = held(&src, HELD);
    let v = full.verify("held").unwrap();
    let report = v.verification().unwrap();
    let f = report
        .functions()
        .values()
        .find(|f| {
            f.summary()
                .inductive
                .as_ref()
                .is_some_and(|p| !p.consumes_segment)
        })
        .unwrap();
    assert!(report.functions().values().all(|f| f.is_verified()));
    assert!(
        matches!(&f.summary().effects.may_write,Knowledge::Known(w) if w.iter().any(|r|matches!(r.resource,ResourceName::InductiveChild{parameter:0})))
    );
    assert!(matches!(
        issue(&src),
        Err(ProviderError::Interface(
            InterfaceArtifactError::Inconsistent("incomplete segment exit or effects")
        ))
    ));
}
