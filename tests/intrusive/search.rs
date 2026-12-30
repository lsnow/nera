//! The caller never sees a factory key, length, predicate or implementation.
//! A concrete link selects one path, but the independent proof must cover both.
use super::{stream_tests::owners, *};
use nera::{
    interface_contract::{EffectTarget::Parameter, SealedExit},
    session::{ProviderError, ReuseKind},
    verifier::{
        inductive::extraction::Case,
        summary::{Knowledge, ResourceName, SccOutcome},
    },
};
use std::collections::BTreeSet;

fn issue(src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("search", src)]), Default::default())
        .unwrap()
        .verify_provider("search")
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("found", src)]), Default::default(), "found::main").unwrap()
}

#[test]
fn search_conditional_result_keeps_the_selected_owner_and_the_other_live_list() {
    use Case::*;
    let provider = issue(SEARCH).unwrap();
    assert_eq!(provider.verified_function_count(), 4);
    let public = provider.root().summary();
    assert_eq!(&public.contracts().segments, public.opaque_types());
    assert!(public.module().types.is_empty() && public.contracts().predicates.is_empty());
    for private in [
        "prev",
        "next",
        "InductiveChild",
        "Path(",
        "payload_offsets",
        "ThereHit",
    ] {
        assert!(
            !format!("{:?}", provider.root()).contains(private),
            "{private}"
        );
    }
    for ((key, case, index), src) in [
        (42, ThereHit, 2),
        (11, Here, 1),
        (0, ThereMiss, 0),
        (99, ThereMiss, 0),
    ]
    .into_iter()
    .flat_map(|case| [FOUND, FOUND_MATCH].map(|src| (case, src)))
    {
        let app = src.replace("left,42", &format!("left,{key}"));
        let proof = application(&app)
            .verify_caller("found", &[provider.root()])
            .unwrap();
        let signed = &proof.assumptions()["search"];
        // Three operations before the discriminator, two in the miss arm,
        // and three after the mandatory unpack and free in the hit arm.
        assert_eq!(proof.calls().len(), 8);
        let op = &proof.calls()[2].target;
        assert_eq!(signed.exits[op], SealedExit::SegmentExtracted);
        let e = &signed.effects[op];
        assert_eq!(e.may_read, [Parameter(0)].into());
        assert_eq!(e.may_write, [Parameter(0)].into());
        assert!(e.may_free.is_empty());
        let full = search(SEARCH, &app);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(
            run(linked.validated_unit()),
            if index == 0 { 0 } else { 42 }
        );
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().audit_complete && f.summary().state == SummaryState::Closed)
        );
        let take = report
            .functions()
            .values()
            .find(|f| f.summary().extraction.is_some())
            .unwrap();
        let s = take.summary();
        let contract = s.extraction.as_ref().unwrap();
        let induction = s.recursion.as_ref().unwrap();
        assert_eq!(
            (
                induction.outcome,
                induction.peak_worlds,
                induction.body_analyses,
                induction.final_recheck
            ),
            (SccOutcome::Closed, 5, 3, true)
        );
        assert_eq!(take.cfg().returns().len(), 5);
        assert_eq!(take.postconditions().len(), 5);
        assert_eq!(s.call_uses[0].outcome, CallSummaryOutcome::Inductive);
        assert_eq!(
            s.call_uses[0]
                .observation
                .worlds
                .iter()
                .map(|w| w.return_evidence)
                .collect::<Vec<_>>(),
            [1, 2, 3, 4]
        );
        let Knowledge::Known(alts) = &s.normal_returns else {
            panic!()
        };
        assert_eq!(alts.len(), 1);
        assert!(alts[0].guard.is_empty());
        let Knowledge::Known(reads) = &s.effects.may_read else {
            panic!()
        };
        assert_eq!(reads.len(), 3);
        assert!(reads.iter().any(|r|r.resource==ResourceName::InductiveChild{parameter:0} && matches!(r.range, nera::verifier::summary::SummaryRange::Exact(b) if b.start()==0 && b.end()==8)));
        let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
        let [left, right, call, tail @ ..] = entry.summary().call_uses.as_slice() else {
            panic!()
        };
        let mut a = owners(left, true);
        let b = owners(right, true);
        let all = a.iter().chain(&b).copied().collect::<BTreeSet<_>>();
        assert_eq!(all.len(), 8);
        assert_eq!(owners(call, false), a);
        let [w] = call.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(contract.exits[w.return_evidence].0, case);
        assert_eq!(w.effects, s.effects);
        let [AbstractValue::Pointer(p), AbstractValue::Permission(t)] = w.results.as_slice() else {
            panic!()
        };
        assert_eq!(p.provenance(), AbstractProvenance::Known(a[index]));
        assert_eq!(p.provenance(), t.provenance());
        if index == 0 {
            let [one, two] = tail else { panic!() };
            assert_eq!(owners(one, false), a);
            assert_eq!(owners(two, false), b);
        } else {
            let [walk, other, shorter] = tail else {
                panic!()
            };
            a.remove(index);
            assert_eq!(owners(walk, false), a);
            assert_eq!(owners(other, false), b);
            assert_eq!(owners(shorter, false), a);
        }
        let [exit] = entry.cfg().returns() else {
            panic!()
        };
        for id in all {
            let obj = exit.state().allocation(id).unwrap();
            assert_eq!(
                (obj.liveness(), obj.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
    }
}

#[test]
fn forwarded_result_moves_never_select_the_disposition_or_create_an_owner() {
    let p = issue(SEARCH).unwrap();
    for (key, selected, steps, result) in [(42, 2, 384, 42), (0, 0, 332, 0)] {
        let src = forwarded_result(FOUND).replace("left,42", &format!("left,{key}"));
        let proof = application(&src)
            .verify_caller("found", &[p.root()])
            .unwrap();
        assert_eq!(proof.calls().len(), 8);
        let full = search(SEARCH, &src);
        let link = full.link_application(&proof, &[], &[&p]).unwrap();
        link.replay(&full).unwrap();
        let rt = link.validated_unit().resolve().unwrap();
        let entry = &link.preview().verification().unwrap().functions()[&rt.runtime().entry];
        assert!(entry.cfg().closure_audited());
        let [left, right, take, ..] = entry.summary().call_uses.as_slice() else {
            panic!()
        };
        let input = owners(left, true);
        assert_eq!(owners(take, false), input);
        let [world] = take.observation.worlds.as_slice() else {
            panic!()
        };
        let AbstractValue::Pointer(actual) = world.results[0] else {
            panic!()
        };
        assert_eq!(
            actual.provenance(),
            AbstractProvenance::Known(input[selected])
        );
        let [exit] = entry.cfg().returns() else {
            panic!()
        };
        for id in input.into_iter().chain(owners(right, true)) {
            let a = exit.state().allocation(id).unwrap();
            assert_eq!(
                (a.liveness(), a.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
        let run = nera::interpret(rt.runtime()).unwrap();
        assert_eq!(run.steps(), steps);
        assert_eq!(run.values(), [nera::VirRuntimeValue::U64(result)]);
    }
}

#[test]
fn forwarded_result_requires_the_current_token_on_both_arms() {
    let p = issue(SEARCH).unwrap();
    let src = forwarded_result(FOUND);
    for (from, to) in [
        ("let answer=mid;", "let answer=original;"),
        ("let mid=original;", "let mid=right;"),
        ("*answer;", "*mid;"),
        ("destroy(answer,", "destroy(mid,"),
        ("let carried=answer;", "let carried=right;"),
        ("let sealed=carried;", "let sealed=answer;"),
        ("detach_owner(sealed,h)", "detach_owner(carried,h)"),
        ("detach_owner(sealed,h)", "detach_owner(sealed,addr)"),
        ("let item=sealed;", "let item=carried;"),
        ("let sealed=carried;", "free(carried); let sealed=carried;"),
        (
            "let carried=answer;",
            "let stolen=right; let carried=answer;",
        ),
    ] {
        let bad = src.replace(from, to);
        assert_ne!(src, bad);
        assert!(
            application(&bad)
                .verify_caller("found", &[p.root()])
                .is_err(),
            "{to}"
        );
        // Also check the concrete hit. The unused miss arm must still have
        // a valid first use, not just an attractive concrete successor.
        assert!(
            !search(SEARCH, &bad).verify("found").unwrap().is_checked(),
            "{to}"
        );
    }
}

#[test]
fn search_repeated_removal_uses_current_membership_not_the_key_or_the_old_order() {
    for (src, key, second, answer) in [
        (SEARCH, 42, Case::ThereMiss, 43),
        (SEARCH, 11, Case::Here, 44),
        (
            &SEARCH.replace("first.key=11", "first.key=42"),
            42,
            Case::Here,
            44,
        ),
    ] {
        let app = again(key);
        let p = issue(src).unwrap();
        let proof = application(&app)
            .verify_caller("found", &[p.root()])
            .unwrap();
        let full = search(src, &app);
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(run(linked.validated_unit()), answer);
        let report = linked.preview().verification().unwrap();
        let contract = report
            .functions()
            .values()
            .find_map(|f| f.summary().extraction.as_ref())
            .unwrap();
        let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
        let [left, right, first, walk, next, rest, other] = entry.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let mut a = owners(left, true);
        assert_eq!(owners(first, false), a);
        let id = a.remove(if src == SEARCH { 2 } else { 1 });
        assert_eq!(owners(walk, false), a);
        assert_eq!(owners(next, false), a);
        let [world] = next.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(contract.exits[world.return_evidence].0, second);
        if second == Case::Here {
            assert_ne!(a.remove(1), id);
        }
        assert_eq!(owners(rest, false), a);
        assert_eq!(owners(other, false), owners(right, true));
    }
}

#[test]
fn search_private_key_change_can_flip_the_replayed_path_but_cannot_reuse_issuance() {
    let orig = issue(SEARCH).unwrap();
    // The old implementation hits. A private key change exercises the
    // direct read-only use of the miss that was proved without either body.
    let app = FOUND.replace(
        "let missed=destroy(answer,",
        "let intact=walk(answer,null<List>(),null<List>(),8);\n        let missed=destroy(intact,",
    );
    let client = application(&app);
    let proof = client.verify_caller("found", &[orig.root()]).unwrap();
    let initial = search(SEARCH, &app);
    let hit = initial.link_application(&proof, &[], &[&orig]).unwrap();
    hit.replay(&initial).unwrap();
    assert_eq!(run(hit.validated_unit()), 42);
    let changed = SEARCH
        .replace(
            "key:u64, prev:ptr<List>, next:ptr<List>",
            "next:ptr<List>, prev:ptr<List>, key:u64",
        )
        .replace("second.key=42", "second.key=92")
        .replace("Path", "Internal")
        .replace(".key", ".tag")
        .replace(" key:u64, }", " tag:u64, }");
    let fresh = issue(&changed).unwrap();
    assert_eq!(
        proof.check_reuse(&client, &[fresh.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = search(&changed, &app);
    assert!(full.link_application(&proof, &[], &[&orig]).is_err());
    let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 0);
    let report = linked.preview().verification().unwrap();
    let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
    let [left, right, take, walk, release, other] = entry.summary().call_uses.as_slice() else {
        panic!()
    };
    let intact = owners(left, true);
    for call in [take, walk, release] {
        assert_eq!(owners(call, false), intact);
    }
    assert_eq!(owners(other, false), owners(right, true));
}

#[test]
fn search_independent_client_must_pay_both_arms_and_discriminate_the_exact_root() {
    let p = issue(SEARCH).unwrap();
    let reject = |src: &str| {
        application(src)
            .verify_caller_detailed("found", &[p.root()])
            .unwrap_err()
    };
    for (from, to, site, kind) in [
        (
            "*left;",
            "*right;",
            "left,42",
            "expected the saved live segment",
        ),
        (
            "*answer;",
            "*right;",
            "&raw mut *right",
            "expected the actual extraction result address",
        ),
        (
            "addr==h",
            "addr==addr",
            "addr==addr",
            "compare the result with its saved root",
        ),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,addr)",
            "detach_owner(answer,addr)",
            "compare the result with its saved root",
        ),
        (
            "detach_owner(answer,h)",
            "detach_owner(right,h)",
            "detach_owner(right,h)",
            "unpack the original root from the returned member",
        ),
        (
            "free(item);",
            "free(rest);",
            "free(rest)",
            "expected release of the detached member",
        ),
        (
            "free(item);",
            "free(answer);",
            "free(answer)",
            "expected release of the detached member",
        ),
        (
            "let item=answer;",
            "let item=right;",
            "right;\n        free",
            "expected a detached member move or release",
        ),
        (
            "destroy(answer,",
            "destroy(right,",
            "let missed=",
            "miss must move the original segment",
        ),
    ] {
        let src = FOUND.replace(from, to);
        let bad = reject(&src);
        assert!(
            matches!(bad.error,CallerError::Unsupported(e) if e==kind),
            "{to}: {bad:?}"
        );
        let site = if to == "detach_owner(answer,addr)" {
            "addr==h"
        } else {
            site
        };
        assert_eq!(
            bad.diagnostic.primary.unwrap().start(),
            src.find(site).unwrap(),
            "{to}"
        );
    }
    for missing in [
        "let other=destroy(right,null<List>(),null<List>());",
        "let done=destroy(right,null<List>(),null<List>());",
    ] {
        let src = FOUND.replace(missing, "");
        let site = if missing.contains("other=") {
            "return 0"
        } else {
            "return value"
        };
        assert!(
            matches!(reject(&src).error,CallerError::OutstandingOwner(s) if s.start()==src.find(site).unwrap())
        );
    }
    let bad = FOUND.replace("return 0;", "assert false; return 0;");
    let v = search(SEARCH, &bad).verify("found").unwrap();
    assert!(v.verification().unwrap().is_memory_checked_core0());
    assert!(
        matches!(reject(&bad).error,CallerError::Unproved(ds) if ds.iter().any(|d|d.source_span().start()==bad.find("assert false").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))))
    );
}

#[test]
fn search_cannot_authorize_an_unrelated_detach_in_the_provider() {
    let src = format!(
        "{SEARCH}\npub fn other(root:Own<List>,address:ptr<List>)->Own<List> {{
        let child=detach_owner(root,address);
        free(root);
        return child;
    }}"
    );
    let full = search(&src, FOUND);
    let v = full.verify("found").unwrap();
    assert!(
        v.frontend_issues().iter().any(|i| i
            .diagnostic()
            .message()
            .contains("owner detach requires")
            && i.source_id() == full.sources().id("search")
            && i.diagnostic().primary_span().unwrap().start()
                == src.find("let child=detach_owner").unwrap()),
        "{:?}",
        v.frontend_issues()
    );
}

#[test]
fn search_invalid_comparison_descent_or_selected_token_is_not_a_miss() {
    for (old, new) in [
        ("item.key==key", "root.key==key"),
        ("item.key==key", "item.key!=key"),
        ("take(item,key)", "take(item,0)"),
        ("next.prev=a;", ""),
        ("item.prev=end;", ""),
    ] {
        let src = SEARCH.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{new}")
        };
        // With no authorized induction the provider falls back to ordinary
        // transfer: the first detach has no proof. A real consumer must also
        // fail at the external call, even on a concrete no-hit key.
        assert!(ds.iter().any(|d|d.source_span().start()==src.find("let item=detach_owner").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))),"{old}");
        let miss = FOUND.replace("left,42", "left,0");
        let v = search(&src, &miss).verify("found").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==miss.find("take(left,").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CallContractAvailable{..}))),"{new}");
    }
    for (old, new) in [
        ("addr==h", "addr!=h"),
        ("*left;", "*right;"),
        ("detach_owner(answer,h)", "detach_owner(answer,addr)"),
    ] {
        let app = FOUND.replace(old, new);
        let full = search(SEARCH, &app);
        let v = full.verify("found").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==app.find("take(left,").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))),"{new}");
    }
}
