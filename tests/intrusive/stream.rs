//! A recursive construction lives across public calls, including a second
//! construction while the first chain is suspended in the caller's frame.
use super::*;
use nera::{
    session::{ProviderError, ReuseKind},
    verifier::summary::{CallSummaryUse, ResourceName},
};
use std::collections::BTreeSet;

fn library(src: &str) -> CompilerSession {
    CompilerSession::new(db(&[("stream", src)]), Default::default()).unwrap()
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("keep", src)]), Default::default(), "keep::main").unwrap()
}
pub(super) fn owners(call: &CallSummaryUse, fresh: bool) -> Vec<AbstractAllocationId> {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    assert_eq!(call.observation.mapping_loss, None);
    let mut actual = None;
    for world in &call.observation.worlds {
        let mut chain = vec![];
        for (index, r) in world.resources.iter().enumerate() {
            let expected = if fresh {
                ResourceName::Fresh(index)
            } else if index == 0 {
                ResourceName::Input {
                    parameter: 0,
                    payload_offsets: vec![],
                }
            } else {
                ResourceName::InductiveChild { parameter: 0 }
            };
            assert_eq!(r.formal, expected);
            assert_eq!(r.base, 0);
            chain.push(r.allocation);
        }
        if let Some(ids) = &actual {
            assert_eq!(ids, &chain)
        }
        actual = Some(chain);
    }
    actual.unwrap()
}
#[test]
fn attached_chain_crosses_real_calls_and_consumes_every_original_child() {
    let p = library(STREAM).verify_provider("stream").unwrap();
    let public = p.root().summary();
    assert_eq!(public.contracts().segments.len(), 1);
    assert_eq!(&public.contracts().segments, public.opaque_types());
    assert!(public.contracts().predicates.is_empty());
    assert!(public.module().types.is_empty());
    assert_eq!(p.verified_function_count(), 2);
    for hidden in [
        "Segment(",
        "next",
        "InductiveChild",
        "payload_offsets",
        ".nera",
    ] {
        assert!(!format!("{:?}", p.root()).contains(hidden), "{hidden}")
    }
    let caller = application(KEEP);
    let proof = caller.verify_caller("keep", &[p.root()]).unwrap();
    assert_eq!(proof.calls().len(), 4);
    use nera::interface_contract::{EffectTarget::*, SealedExit};
    let imports = &proof.assumptions()["stream"];
    for (i, call) in proof.calls().iter().enumerate() {
        let effects = &imports.effects[&call.target];
        if i < 2 {
            assert_eq!(imports.exits[&call.target], SealedExit::SegmentCreated);
            assert!(effects.may_read.is_empty() && effects.may_free.is_empty());
            assert_eq!(effects.may_write, [Fresh].into());
        } else {
            assert_eq!(imports.exits[&call.target], SealedExit::SegmentReleased);
            assert_eq!(effects.may_read, [Parameter(0)].into());
            assert_eq!(effects.may_free, [Parameter(0)].into());
            assert!(effects.may_write.iter().all(|e| *e == Parameter(0)));
        }
    }
    let full = keep(STREAM, KEEP);
    let linked = full.link_application(&proof, &[], &[&p]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 42);
    let report = linked.preview().verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let functions = report.functions();
    assert!(
        functions
            .values()
            .all(|v| v.summary().state == SummaryState::Closed && v.summary().audit_complete)
    );
    let entry = &functions[&linked.validated_unit().as_unit().runtime.entry];
    let [left, right, second, first] = entry.summary().call_uses.as_slice() else {
        panic!()
    };
    let a = owners(left, true);
    let b = owners(right, true);
    assert_eq!((a.len(), b.len()), (3, 3));
    assert_eq!(a.iter().chain(&b).collect::<BTreeSet<_>>().len(), 6);
    assert_eq!(a, owners(first, false));
    assert_eq!(b, owners(second, false));
    for exit in entry.cfg().returns() {
        for id in a.iter().chain(&b) {
            let obj = exit.state().allocation(*id).unwrap();
            assert_eq!(obj.liveness(), LivenessState::Dead);
            assert_eq!(obj.ownership(), OwnershipState::Unowned);
        }
    }
}

#[test]
fn chain_length_layout_and_allocation_order_are_private_but_require_new_issuance() {
    let old = library(STREAM).verify_provider("stream").unwrap();
    let c = application(KEEP);
    let proof = c.verify_caller("keep", &[old.root()]).unwrap();
    let changed = longer_stream();
    let fresh = library(&changed).verify_provider("stream").unwrap();
    assert_eq!(proof.check_reuse(&c, &[fresh.root()]), Ok(ReuseKind::Exact));
    let full = keep(&changed, KEEP);
    assert!(full.link_application(&proof, &[], &[&old]).is_err());
    let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 43);
    let entry = linked.validated_unit().as_unit().runtime.entry;
    let body = linked.preview().verification().unwrap().functions()[&entry].summary();
    let [a, b, y, x] = body.call_uses.as_slice() else {
        panic!()
    };
    assert_eq!(owners(a, true).len(), 4);
    assert_eq!(owners(a, true), owners(x, false));
    assert_eq!(owners(b, true), owners(y, false));
}

#[test]
fn secret_child_unpaid_chain_and_wrong_endpoint_cannot_be_imported() {
    let provider = library(STREAM).verify_provider("stream").unwrap();
    let check = |src: &str| {
        application(src)
            .verify_caller_detailed("keep", &[provider.root()])
            .unwrap_err()
    };
    for (old, new, consumer, error) in [
        (
            "destroy(moved,",
            "destroy(left,",
            "left,",
            "expected a live package of the declared type",
        ),
        (
            "destroy(moved,",
            "destroy(right,",
            "right,",
            "expected a live package of the declared type",
        ),
        (
            "destroy(right,null<Chain>())",
            "destroy(right,&raw mut *moved)",
            "&raw",
            "expected the segment's typed null endpoint",
        ),
        (
            "destroy(right,null<Chain>())",
            "destroy(right,null<u64>())",
            "null<u64>",
            "expected the segment's typed null endpoint",
        ),
    ] {
        let src = KEEP.replace(old, new);
        let failure = check(&src);
        assert!(
            matches!(failure.error,CallerError::Unsupported(e) if e==error),
            "{new} {failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            KEEP.find(old).unwrap() + new.find(consumer).unwrap()
        );
    }
    let missing = KEEP.replace("let ignored=destroy(right,null<Chain>());", "");
    assert!(
        matches!(check(&missing).error, CallerError::OutstandingOwner(s) if s.start()==missing.find("return value;").unwrap())
    );
    let hidden = KEEP.replace("let moved=left;", "let moved=left.next;");
    assert!(matches!(check(&hidden).error, CallerError::Unsupported(_)));
    let exact = KEEP.replace("return value;", "assert value==ignored;return value;");
    assert!(
        matches!(check(&exact).error,CallerError::Unproved(ds) if ds.iter().any(|d| d.source_span().start()==exact.find("assert value").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))))
    );
    for (new, site, status) in [
        ("free(right);", "free(right);", Refuted),
        (
            "let ignored=destroy(right,&raw mut *moved);",
            "destroy(right,",
            Unknown,
        ),
    ] {
        let bad = KEEP.replace("let ignored=destroy(right,null<Chain>());", new);
        let v = keep(STREAM, &bad).verify("keep").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==bad.find(site).unwrap() && d.status()==status && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!((status,o.kind()),(Refuted,K::PermissionAvailable{..})|(Unknown,K::PredicateInterfaceValid{ensures:false,..})))));
    }
}

#[test]
fn factory_and_drain_fail_at_real_slot_or_branch_consumers() {
    for missing in ["attach_owner(first,middle);", "attach_owner(middle,last);"] {
        let src = STREAM_EXPLICIT.replace(missing, "");
        let Err(ProviderError::Unproved(ds)) = library(&src).verify_provider("stream") else {
            panic!("{missing}")
        };
        assert!(ds.iter().any(|d|d.source_span().start()==src.find("return first;").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PermissionAvailable{..}))));
    }
    for (old, new, site) in [
        (
            "attach_owner(middle,last);",
            "attach_owner(first,last);",
            "attach_owner(first,last);",
        ),
        (
            "attach_owner(middle,last);",
            "attach_owner(middle,last); attach_owner(middle,last);",
            "attach_owner(middle,last);",
        ),
        (
            "middle.next=c;",
            "middle.next=end;",
            "fold Segment(middle,end);",
        ),
        ("last.next=end;", "last.next=b;", "fold Segment(last,end);"),
        (
            "return destroy(rest,end);",
            "return destroy(rest,address);",
            "return destroy(rest,address);",
        ),
    ] {
        let src = STREAM_EXPLICIT.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = library(&src).verify_provider("stream") else {
            panic!("{new}")
        };
        assert!(ds.iter().any(|d|d.source_span().start()==src.rfind(site).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if match site.split('(').next().unwrap(){
            "attach_owner"=>matches!(o.kind(),K::PredicateCarrierMovable{..}),
            "fold Segment"=>matches!(o.kind(),K::PredicateActionValid{..}),
            _=>matches!(o.kind(),K::PredicateInterfaceValid{..}),
        })),"{new}");
    }
}
