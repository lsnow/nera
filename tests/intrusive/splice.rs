use super::*;
use nera::{
    interface_contract::{EffectTarget::*, SealedExit},
    session::{ProviderError, ReuseKind},
    verifier::summary::{CallSummaryUse, ResourceName},
};

fn library(src: &str) -> CompilerSession {
    CompilerSession::new(db(&[("splice", src)]), Default::default()).unwrap()
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("exchange", src)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap()
}

fn members(call: &CallSummaryUse) -> Vec<AbstractAllocationId> {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    let [world] = call.observation.worlds.as_slice() else {
        panic!()
    };
    world.resources.iter().filter(|r|matches!(&r.formal,ResourceName::Input{payload_offsets,..} if !payload_offsets.is_empty())).map(|r|r.allocation).collect()
}

#[test]
fn splice_caller_preserves_the_selected_member_across_independent_moves_and_cleanup() {
    let provider = library(SPLICE).verify_provider("splice").unwrap();
    assert_eq!(provider.verified_function_count(), 6);
    for (client, swap) in [(EXCHANGE, false), (reciprocal().as_str(), true)] {
        let c = application(client);
        let proof = c.verify_caller("exchange", &[provider.root()]).unwrap();
        assert_eq!(
            (proof.verified_function_count(), proof.calls().len()),
            (1, 8)
        );
        let imports = &proof.assumptions()["splice"];
        let public = &imports.summary;
        assert_eq!(public.opaque_types(), &public.contracts().packages);
        assert_eq!(public.opaque_types().len(), 3);
        assert!(
            public.module().types.is_empty()
                && public.required_types().is_empty()
                && public.contracts().predicates.is_empty()
        );
        let parts = public.contracts().products.values().next().unwrap();
        assert_eq!((&*parts[0].0, &*parts[1].0), ("rest", "item"));
        for private in [
            "Node",
            "Linked",
            "Pair",
            "Detached",
            "first",
            "payload_offsets",
            "offset_bytes",
        ] {
            assert!(!format!("{imports:?}").contains(private), "{private}")
        }
        for (idx, exit, parameters) in [
            (2, SealedExit::PackageSplit, 1),
            (4, SealedExit::PackageMerged, 2),
        ] {
            let key = &proof.calls()[idx].target;
            assert_eq!(imports.exits[key], exit);
            let e = &imports.effects[key];
            assert_eq!(e.may_read, (0..parameters).map(Parameter).collect());
            assert_eq!(
                e.may_write,
                (0..parameters)
                    .map(Parameter)
                    .chain([ResultBuffer(0)])
                    .collect()
            );
            assert!(e.may_free.is_empty());
        }
        let full = exchange(SPLICE, client);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        linked.replay(&full).unwrap();
        let r = linked.preview().verification().unwrap();
        assert!(r.trust_report().entries().is_empty());
        assert!(
            r.functions()
                .values()
                .all(|f| f.summary().state == SummaryState::Closed
                    && f.summary().link_requirements.is_empty())
        );
        let calls = &r.functions()[&VirFunctionId::new(0)].summary().call_uses;
        let [_, _, left, right, merge, one, two, drop] = calls.as_slice() else {
            panic!()
        };
        let [h, a, b] = members(left)[..] else {
            panic!()
        };
        let [u, v, w] = members(right)[..] else {
            panic!()
        };
        assert_eq!(
            [h, a, b, u, v, w]
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            6
        );
        assert_eq!(members(merge), [u, w, a]);
        if swap {
            assert_eq!(members(one), [h, b, v]);
            assert_eq!(members(two), [h, v, b]);
        } else {
            assert_eq!(members(one), [h, b]);
            assert_eq!(members(two), [v]);
        }
        assert_eq!(members(drop), [u, a, w]);
        assert_eq!(run(linked.validated_unit()), 42);
        let analysis = full.analyze("exchange").unwrap();
        let costs = analysis.source_costs().unwrap();
        let app = &costs["exchange"];
        assert_eq!(
            (app.contracts(), app.actions, app.lifetimes, app.predicates),
            (0, 0, 0, 0)
        );
        if !swap {
            eprintln!(
                "source {costs:?}\nprovider {:?}\ncaller {:?}",
                provider.verification_cost(),
                proof.verification_cost()
            );
        }
    }
}

#[test]
fn splice_reuse_hides_layout_but_not_the_public_product() {
    let c = application(EXCHANGE);
    let old = library(SPLICE).verify_provider("splice").unwrap();
    let proof = c.verify_caller("exchange", &[old.root()]).unwrap();
    let changed = SPLICE
        .replace(
            "value:u64, prev:ptr<Node>, next:ptr<Node>",
            "next:ptr<Node>, prev:ptr<Node>, value:u64",
        )
        .replace("Node", "Cell")
        .replace("Linked", "Connected")
        .replace("a.value=12;", "a.value=13;");
    let fresh = library(&changed).verify_provider("splice").unwrap();
    assert_eq!(proof.check_reuse(&c, &[fresh.root()]), Ok(ReuseKind::Exact));
    let full = exchange(&changed, EXCHANGE);
    assert!(full.link_application(&proof, &[], &[&old]).is_err());
    let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 43);
    let renamed = library(&SPLICE.replace("rest", "remaining"))
        .verify_provider("splice")
        .unwrap();
    assert!(proof.check_reuse(&c, &[renamed.root()]).is_err());
    let nested = format!("{SPLICE}\npub struct Nested {{ parts:Parts, }}\n");
    let a = exchange(&nested, EXCHANGE).analyze("exchange").unwrap();
    assert!(matches!(
        a.public_module_summary("splice"),
        Err(InterfaceArtifactError::Inconsistent(
            "package products are result-only"
        ))
    ));
}

#[test]
fn splice_wrong_group_repeated_projection_and_unpaid_halves_fail_at_the_consumer() {
    let p = library(SPLICE).verify_provider("splice").unwrap();
    let check = |src: &str| {
        application(src)
            .verify_caller_detailed("exchange", &[p.root()])
            .unwrap_err()
    };
    for (old, new, site, error) in [
        ("y.item;", "x.item;", "x.item;", "package already moved"),
        ("x.rest;", "y.rest;", "y.rest;", "package already moved"),
        (
            "remove(right)",
            "remove(first)",
            "first)",
            "expected a live package of the declared type",
        ),
        (
            "insert(other,first)",
            "insert(first,other)",
            "first,other)",
            "expected a live package of the declared type",
        ),
        (
            "discard(rest)",
            "insert(rest,first)",
            "first)",
            "expected a live package of the declared type",
        ),
        (
            "release(second)",
            "release(first)",
            "first)",
            "expected a live package of the declared type",
        ),
    ] {
        let src = EXCHANGE.replace(old, new);
        let failure = check(&src);
        assert!(
            matches!(failure.error,CallerError::Unsupported(e) if e==error),
            "{new} {failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            EXCHANGE.find(old).unwrap() + new.find(site).unwrap()
        );
    }
    for omitted in [
        "let tail=discard(rest);",
        "let value=release(second);",
        "let rest=x.rest;\n    let tail=discard(rest);",
        "let second=y.item;\n    let value=release(second);",
    ] {
        let src = EXCHANGE.replace(omitted, "");
        assert!(
            matches!(check(&src).error,CallerError::OutstandingOwner(span) if span.start()==src.find("return sum;").unwrap())
        );
    }
    assert!(
        matches!(check(&EXCHANGE.replace("use splice::Parts;","")).error,CallerError::Import(n) if n=="remove")
    );
    assert!(matches!(
        check(&EXCHANGE.replace("x.item;", "x.node;")).error,
        CallerError::Unsupported("unknown package field")
    ));
}

#[test]
fn splice_a_current_member_of_another_list_cannot_pay_for_the_missing_member() {
    let wrong=SPLICE.replace("pub fn remove(q:List)->Parts", "pub fn remove(q:List,foreign:List)->Parts\nrequires Linked(foreign.head,foreign.first,foreign.last);")
        .replace("    assert h.next==&raw mut *a; assert b.prev==&raw mut *a;", "    let u=foreign.head; let v=foreign.first; let w=foreign.last;\n    unfold Linked(u,v,w);\n    assert u.next==&raw mut *v;\n    assert h.next==&raw mut *v;")
        .replace("    fold Detached(a);","    fold Detached(v);");
    let Err(ProviderError::Unproved(ds)) = library(&wrong).verify_provider("splice") else {
        panic!()
    };
    let at = |s: &str| wrong.find(s).unwrap();
    assert!(
        !ds.iter()
            .any(|d| d.source_span().start() == at("assert u.next"))
    );
    assert!(ds.iter().any(|d|d.source_span().start()==at("assert h.next==&raw mut *v;") && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
    for site in ["fold Pair(h,b);", "fold Detached(v);"] {
        assert!(ds.iter().any(|d|d.source_span().start()==at(site) && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))));
    }
}

#[test]
fn splice_a_structurally_valid_different_partition_is_not_the_advertised_splice() {
    // Rewire H to A and return B instead. Both predicates hold, and no
    // owner is lost. Only the specific per-slot public exit must fail.
    let src=SPLICE.replace("h.next=&raw mut *b; b.prev=&raw mut *h;\n    a.prev=null<Node>(); a.next=null<Node>();", "a.next=null<Node>(); b.prev=null<Node>();")
        .replace("    fold Pair(h,b);\n    fold Detached(a);","    fold Pair(h,a);\n    fold Detached(b);")
        .replace("Short{head:h,last:b}","Short{head:h,last:a}").replace("Item{node:a}","Item{node:b}");
    let full = exchange(&src, EXCHANGE);
    let preview = full.verify("exchange").unwrap();
    assert!(preview.verification().unwrap().is_memory_checked_core0());
    // Both calls selected B instead of A, so the final sum is still 42.
    assert_eq!(run(preview.validated_unit().unwrap()), 42);
    assert!(matches!(
        library(&src).verify_provider("splice"),
        Err(ProviderError::Interface(
            InterfaceArtifactError::Inconsistent("incomplete package exit or effects")
        ))
    ));
}

#[test]
fn splice_both_folds_require_the_original_owners_and_current_links() {
    for (old, new, site) in [
        (
            "a.next=null<Node>();\n    fold Pair",
            "\n    fold Pair",
            "fold Detached(a);",
        ),
        (
            "h.next=&raw mut *b; b.prev=&raw mut *h;",
            "h.next=&raw mut *b;",
            "fold Pair(h,b);",
        ),
        (
            "    fold Detached(a);",
            "    fold Detached(b);",
            "fold Detached(b);",
        ),
        (
            "    fold Pair(h,b);\n    fold Detached(a);",
            "    let x=alloc<Node>(1); x.value=12; x.prev=null<Node>(); x.next=null<Node>(); fold Pair(h,b); fold Detached(x);",
            "fold Detached(x);",
        ),
        (
            "a.prev=&raw mut *h; a.next=&raw mut *b;\n    fold Linked",
            "a.next=&raw mut *b;\n    fold Linked",
            "fold Linked(h,a,b);",
        ),
    ] {
        let src = SPLICE.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = library(&src).verify_provider("splice") else {
            panic!("{site}")
        };
        let at = SPLICE.find(old).unwrap();
        let at = at + src[at..].find(site).unwrap();
        assert!(ds.iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))),"{site}: {ds:?}");
    }
}
