//! The recursive component belongs to the implementation closure only. No
//! inferred segment premise or selected owner is part of the import surface.
use super::*;
use nera::{
    session::{ProviderError, ReuseKind, SessionRequest},
    verifier::summary::{CallSummaryUse, Knowledge, ResourceName, SccOutcome},
};
use std::collections::BTreeSet;

fn library(src: &str) -> CompilerSession {
    CompilerSession::new(db(&[("enclosed", src)]), Default::default()).unwrap()
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("probe", src)]), Default::default(), "probe::main").unwrap()
}

fn members(call: &CallSummaryUse) -> Vec<AbstractAllocationId> {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    assert!(call.observation.mapping_loss.is_none());
    let worlds = &call.observation.worlds;
    let ids = worlds[0]
        .resources
        .iter()
        .map(|r| r.allocation)
        .collect::<Vec<_>>();
    assert_eq!(ids.len(), ids.iter().collect::<BTreeSet<_>>().len());
    for w in worlds {
        assert!(
            w.resources
                .iter()
                .map(|r| r.allocation)
                .eq(ids.iter().copied())
        );
    }
    ids
}

#[test]
fn enclosed_proof_is_private_and_both_paths_are_audited_before_linking() {
    let p = library(ENCLOSED).verify_provider("enclosed").unwrap();
    assert_eq!(p.verified_function_count(), 3);
    let public = p.root().summary();
    assert_eq!(public.module().functions.len(), 1);
    assert!(
        public.module().types.is_empty()
            && public.opaque_types().is_empty()
            && public.required_types().is_empty()
    );
    assert!(public.contracts().predicates.is_empty() && public.contracts().packages.is_empty());
    for secret in [
        "Segment",
        "Node",
        "take",
        "destroy",
        "InductiveChild",
        "payload_offsets",
        ".nera",
    ] {
        assert!(!format!("{:?}", p.root()).contains(secret), "{secret}")
    }
    let key = &public.module().functions[0].identity;
    let e = &p.root().effects()[key];
    assert!(e.may_free.is_empty() && e.may_read.is_empty() && e.may_write.is_empty());
    for (mode, answer) in [(0, 0), (1, 43)] {
        let app = PROBE.replace("transfer(1)", &format!("transfer({mode})"));
        let client = application(&app);
        let proof = client.verify_caller("probe", &[p.root()]).unwrap();
        assert_eq!(
            (proof.calls().len(), proof.verified_function_count()),
            (1, 1)
        );
        assert_eq!(&proof.calls()[0].target, key);
        let full = enclosed(ENCLOSED, &app);
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(run(linked.validated_unit()), answer);
        let r = linked.preview().verification().unwrap();
        assert_eq!(r.functions().len(), 4);
        assert!(r.trust_report().entries().is_empty());
        let function = |name: &str| {
            let id = linked
                .validated_unit()
                .as_unit()
                .runtime
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap()
                .id;
            &r.functions()[&id]
        };
        assert!(
            r.functions()
                .values()
                .all(|f| f.summary().state == SummaryState::Closed
                    && f.summary().audit_complete
                    && f.summary().link_requirements.is_empty())
        );
        let take = function("enclosed::take").summary();
        let scc = take.recursion.as_ref().unwrap();
        assert_eq!(scc.outcome, SccOutcome::Closed);
        assert!(scc.final_recheck);
        assert_eq!((scc.peak_worlds, scc.body_analyses), (5, 3));
        let [self_call] = take.call_uses.as_slice() else {
            panic!()
        };
        assert_eq!(self_call.outcome, CallSummaryOutcome::Inductive);
        assert_eq!(self_call.observation.worlds.len(), 4);
        assert!(
            matches!(&take.effects.may_write,Knowledge::Known(v) if v.iter().any(|w|matches!(w.resource,ResourceName::InductiveChild{parameter:0})))
        );
        let drain = function("enclosed::destroy");
        assert!(drain.cfg().closure_audited());
        assert!(
            matches!(&drain.summary().effects.may_free,Knowledge::Known(v) if v.contains(&ResourceName::InductiveChild{parameter:0}))
        );
        let host = function("enclosed::transfer");
        let calls = &host.summary().call_uses;
        assert_eq!(calls.len(), 8);
        let at = |text: &str| {
            calls
                .iter()
                .find(|c| {
                    c.observation.finding.unwrap().source_span().start()
                        == ENCLOSED.find(text).unwrap()
                })
                .unwrap()
        };
        let input = members(at("take(head,x)"));
        let [h, a, x, b, z] = input[..] else { panic!() };
        let [u, v] = members(at("destroy(other,stop,stop,v)"))[..] else {
            panic!()
        };
        assert_eq!(members(at("take(head,v)")), input);
        assert_eq!(members(at("destroy(query,end,end,z)")), input);
        assert_eq!(members(at("take(list,x)")), [h, a, b, z]);
        assert_eq!(members(at("destroy(absent,end,end,z)")), [h, a, b, z]);
        assert_eq!(members(at("take(other,x)")), [u, x, v]);
        assert_eq!(members(at("destroy(short,stop,stop,v)")), [u, v]);
        assert_eq!(host.cfg().returns().len(), 2);
        for exit in host.cfg().returns() {
            let s = exit.state();
            assert_eq!(s.predicate_instance_count(), 0);
            assert!(s.loans().is_empty());
            assert_eq!(
                s.allocations().keys().copied().collect::<BTreeSet<_>>(),
                [h, a, x, b, z, u, v].into()
            );
            assert!(
                s.allocations()
                    .values()
                    .all(|a| a.liveness() == LivenessState::Dead
                        && a.ownership() == OwnershipState::Unowned)
            );
        }
        let [external] = function("probe::main").summary().call_uses.as_slice() else {
            panic!()
        };
        assert!(members(external).is_empty());
        let a = full.analyze("probe").unwrap();
        let costs = a.source_costs().unwrap();
        let app = &costs["probe"];
        assert_eq!(
            (app.actions, app.lifetimes, app.predicates, app.contracts()),
            (0, 0, 0, 0)
        );
        if mode == 1 {
            eprintln!(
                "cost {costs:?}\nprovider {:?}\ncaller {:?}",
                p.verification_cost(),
                proof.verification_cost()
            );
        }
    }
}

#[test]
fn enclosed_private_changes_require_a_fresh_issuance_and_no_result_is_promised() {
    let p = library(ENCLOSED).verify_provider("enclosed").unwrap();
    let changed = ENCLOSED
        .replace("moved.value=43;", "moved.value=44;")
        .replace("assert value==43;", "assert value==44;")
        .replace("Node", "Cell")
        .replace("Segment", "Strip")
        .replace("take(", "pull(")
        .replace("next", "step");
    let fresh = library(&changed).verify_provider("enclosed").unwrap();
    let c = application(PROBE);
    let proof = c.verify_caller("probe", &[p.root()]).unwrap();
    assert_eq!(proof.check_reuse(&c, &[fresh.root()]), Ok(ReuseKind::Exact));
    let full = enclosed(&changed, PROBE);
    assert!(full.link_application(&proof, &[], &[&p]).is_err());
    let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 44);
    let private = PROBE.replace("return changed;", "assert changed==43; return changed;");
    let Err(CallerError::Unproved(ds)) = application(&private).verify_caller("probe", &[p.root()])
    else {
        panic!()
    };
    assert!(ds.iter().any(|d|d.source_span().start()==private.find("assert changed").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
    let private = PROBE.replace("transfer", "take");
    assert!(
        matches!(application(&private).verify_caller("probe",&[p.root()]),Err(CallerError::Import(n)) if n=="enclosed::take")
    );
}

#[test]
fn enclosed_private_protocol_cannot_export_unproved_recursion_or_drop_the_other_chain() {
    for (old, new, site, status) in [
        ("next.prev=a;", "next.prev=middle;", "take(head,v)", Unknown),
        ("take(item,target)", "take(item,a)", "take(head,x)", Unknown),
        ("take(head,v)", "take(head,x)", "assert p==h;", Refuted),
        ("attach_owner(head,left);", "", "take(head,v)", Unknown),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,x)",
            "take(head,x)",
            Unknown,
        ),
        (
            "let last=destroy(other,stop,stop,v);",
            "",
            "return 0;",
            Refuted,
        ),
        ("free(again);", "", "return value;", Refuted),
    ] {
        let src = ENCLOSED.replacen(old, new, 1);
        let Err(ProviderError::Unproved(ds)) = library(&src).verify_provider("enclosed") else {
            panic!("{old}")
        };
        assert!(ds.iter().any(|d|d.status()==status && d.source_span().start()==src.find(site).unwrap() && matches!(d.check(),DiagnosticCheck::Resource(o) if match old {
            "next.prev=a;"|"take(item,target)"=>matches!(o.kind(),K::CallContractAvailable{..}),
            "take(head,v)"=>matches!(o.kind(),K::CheckTrue{..}),
            "let last=destroy(other,stop,stop,v);"=>matches!(o.kind(),K::PermissionAvailable{..}),
            "free(again);"=>matches!(o.kind(),K::PredicateBoundaryRestored{..}),
            _=>matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..})
        })),"{old} {site}");
    }
}

#[test]
fn enclosed_private_scc_and_resource_scope_fail_closed() {
    let mut req = SessionRequest::default();
    req.analysis.summary_limits.max_body_analyses = 2;
    let c = CompilerSession::new(db(&[("enclosed", ENCLOSED)]), req).unwrap();
    let Err(ProviderError::Unproved(ds)) = c.verify_provider("enclosed") else {
        panic!()
    };
    assert!(ds.iter().any(|d|d.source_span().start()==ENCLOSED.find("take(head,x)").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CallContractAvailable{..}))));
    let escaped = ENCLOSED
        .replace("struct Node", "pub struct Node")
        .replace("fn take(root", "pub fn take(root");
    assert!(
        matches!(library(&escaped).verify_provider("enclosed"),Err(ProviderError::Frontend(issues)) if issues.iter().any(|i|i.diagnostic().message().contains("owner detach")))
    );
    let cycle = "module enclosed; pub fn recur(x:u64)->u64 {return recur(x);}";
    assert!(matches!(
        library(cycle).verify_provider("enclosed"),
        Err(ProviderError::Unsupported(_))
    ));
    // Outside this profile: one arm has an additional local allocation, even
    // though the ordinary CFG proves it is also freed. No partial issuance.
    let local = ENCLOSED.replacen(
        "            return 0;",
        "            let extra=alloc<Node>(1); free(extra); return 0;",
        1,
    );
    assert!(
        enclosed(&local, PROBE)
            .verify("probe")
            .unwrap()
            .is_checked()
    );
    assert!(
        matches!(library(&local).verify_provider("enclosed"),Err(ProviderError::Unclosed(n)) if n=="enclosed::transfer")
    );
}
