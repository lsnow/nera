use super::*;
use nera::interface_contract::{EffectTarget::*, SealedExit};
use nera::session::{ProviderError, ReuseKind};

fn library(src: &str) -> CompilerSession {
    CompilerSession::new(db(&[("chain", src)]), Default::default()).unwrap()
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("client", src)]), Default::default(), "client::main").unwrap()
}

#[test]
fn package_only_client_moves_two_live_lists_without_importing_the_invariant() {
    let client = application(CLIENT);
    let provider = library(CHAIN).verify_provider("chain").unwrap();
    assert_eq!(provider.verified_function_count(), 5);
    let proof = client.verify_caller("client", &[provider.root()]).unwrap();
    assert_eq!(proof.verified_function_count(), 1);
    assert_eq!(proof.calls().len(), 8);
    let imports = &proof.assumptions()["chain"];
    let public = &imports.summary;
    assert_eq!(public.contracts().packages, *public.opaque_types());
    assert_eq!(public.opaque_types().len(), 2);
    assert!(
        public.contracts().predicates.is_empty()
            && public.module().types.is_empty()
            && public.required_types().is_empty()
    );
    for forbidden in [
        "Linked",
        "Node",
        "first",
        "last",
        "payload_offsets",
        ".nera",
    ] {
        assert!(!format!("{imports:?}").contains(forbidden), "{forbidden}");
    }
    for (i, expected) in [
        SealedExit::PackageCreated,
        SealedExit::PackageReturned,
        SealedExit::PackageReleased,
    ]
    .into_iter()
    .enumerate()
    {
        let key = &proof.calls()[[0, 2, 6][i]].target;
        assert_eq!(imports.exits[key], expected);
        let effects = &imports.effects[key];
        assert_eq!(
            effects.may_write,
            [
                vec![Fresh, ResultBuffer(0)],
                vec![Parameter(0), ResultBuffer(0)],
                vec![Parameter(0)]
            ][i]
                .iter()
                .copied()
                .collect()
        );
        assert_eq!(effects.may_free.contains(&Parameter(0)), i == 2);
    }
    // Neither a changed private field order nor a different payload can be
    // observed through the public ownership protocol. Link each body anew.
    let changed = CHAIN
        .replace(
            "value:u64, prev:ptr<Node>, next:ptr<Node>",
            "next:ptr<Node>, value:u64, prev:ptr<Node>",
        )
        .replace("Linked", "Ordered")
        .replace("a.value=12;", "a.value=13;");
    let extra = guarded_chain();
    for (src, answer) in [(CHAIN, 42), (changed.as_str(), 43), (extra.as_str(), 42)] {
        let fresh = library(src).verify_provider("chain").unwrap();
        assert_eq!(
            proof.check_reuse(&client, &[fresh.root()]),
            Ok(ReuseKind::Exact)
        );
        let compiler = package(src, CLIENT);
        let linked = compiler.link_application(&proof, &[], &[&fresh]).unwrap();
        linked.replay(&compiler).unwrap();
        assert_eq!(run(linked.validated_unit()), answer);
        let r = linked.preview().verification().unwrap();
        assert!(r.trust_report().entries().is_empty());
        assert!(r.functions().values().all(|f| {
            f.summary().state == SummaryState::Closed
                && f.summary().link_requirements.is_empty()
                && f.summary()
                    .call_uses
                    .iter()
                    .all(|c| c.outcome == CallSummaryOutcome::Applied)
        }));
        let a = compiler.analyze("client").unwrap();
        let costs = a.source_costs().unwrap();
        let app = &costs["client"];
        assert_eq!(
            (app.contracts(), app.actions, app.lifetimes, app.predicates),
            (0, 0, 0, 0)
        );
        if src != CHAIN {
            assert!(
                compiler
                    .link_application(&proof, &[], &[&provider])
                    .is_err()
            );
        }
    }
    eprintln!(
        "provider {:?}\nclient {:?}",
        provider.verification_cost(),
        proof.verification_cost()
    );
}

#[test]
fn package_tokens_are_linear_and_never_predict_a_scalar() {
    let provider = library(CHAIN).verify_provider("chain").unwrap();
    let check = |s: &str| application(s).verify_caller_detailed("client", &[provider.root()]);
    for (old, new, site) in [
        ("rotate(right)", "rotate(left)", "reversed=rotate("),
        ("rotate(right)", "rotate(cut)", "reversed=rotate("),
        ("append(cut)", "append(reversed)", "changed=append("),
        ("rotate(changed)", "append(cut)", "restored=append("),
        ("destroy(restored)", "destroy(reversed)", "value=destroy("),
    ] {
        let src = CLIENT.replace(old, new);
        let failure = check(&src).unwrap_err();
        assert!(matches!(
            failure.error,
            CallerError::Unsupported("expected a live package of the declared type")
        ));
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            src.find(site).unwrap() + site.len()
        );
    }
    assert!(matches!(
        check(&CLIENT.replace("let other=destroy(reversed);", ""))
            .unwrap_err()
            .error,
        CallerError::OutstandingOwner(_)
    ));
    assert!(matches!(
        check(&CLIENT.replace(
            "let left=create();",
            "let left=create(); let secret=left.first;"
        ))
        .unwrap_err()
        .error,
        CallerError::Unsupported("private sealed storage")
    ));
    assert!(
        matches!(check(&CLIENT.replace("use chain::List;","")).unwrap_err().error,CallerError::Import(name) if name=="take_front")
    );
    let src = CLIENT.replace("return value;", "assert value==other; return value;");
    let CallerError::Unproved(ds) = check(&src).unwrap_err().error else {
        panic!()
    };
    assert!(ds.iter().any(|d|d.status()==Unknown && d.source_span().start()==src.find("assert value").unwrap() && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
}

#[test]
fn package_shapes_cannot_mix_invariants_or_carry_unchecked_vir_links() {
    let src = CHAIN.replace(
        "requires Apart(q.head,q.detached,q.last);",
        "requires Linked(q.head,q.detached,q.last);",
    );
    let compiler = package(&src, CLIENT);
    assert!(matches!(
        compiler
            .analyze("client")
            .unwrap()
            .public_module_summary("chain"),
        Err(InterfaceArtifactError::Inconsistent(
            "inconsistent or partial package invariant"
        ))
    ));
    let analysis = package(CHAIN, CLIENT).analyze("client").unwrap();
    let unit = analysis.frontend().vir().unwrap().as_unit();
    for mutation in 0..6 {
        let mut invalid = unit.clone();
        let p = &mut invalid.specs.predicates_mut()[0];
        let id = p.id;
        let body = p.representation.as_mut().unwrap().as_finite_mut().unwrap();
        match mutation {
            0 => body.links[0].source = 999,
            1 => body.links[0].target = Some(999),
            2 => body.links[0].offset = 0,
            3 => body.links.push(body.links[0]),
            4 => body.resources[0].initialized.clear(),
            _ => body.links[0].access = body.resources[0].pointee,
        }
        assert!(
            matches!(invalid.validate().unwrap_err().kind(),VirValidationErrorKind::InvalidPredicate(i) if *i==id)
        );
    }
}

#[test]
fn package_producer_must_establish_links_and_release_every_owner() {
    let fold = "fold Linked(h,b,a);";
    // Both impostors satisfy the new raw links. Neither owns the group
    // opened by the corresponding operation.
    let new = "let foreign=alloc<Node>(1); foreign.value=12; foreign.next=null<Node>();";
    for (src, site) in [
        (
            CHAIN.replace("b.prev=&raw mut *a;", "b.prev=&raw mut *h;"),
            "fold Linked(h,a,b);",
        ),
        (CHAIN.replace("a.prev=&raw mut *b;", ""), fold),
        (
            CHAIN.replacen("    fold Apart(h,a,b);", &format!("{new} foreign.prev=null<Node>(); fold Apart(h,foreign,b);"), 1),
            "fold Apart(h,foreign,b);",
        ),
        (
            CHAIN.replacen(fold, &format!("{new} foreign.prev=&raw mut *b; b.next=&raw mut *foreign; fold Linked(h,b,foreign);"), 1),
            "fold Linked(h,b,foreign);",
        ),
        (
            CHAIN.replace("return Split{head:h,detached:a,last:b};", "return Split{head:h,detached:b,last:a};"),
            "return Split",
        ),
        (
            CHAIN.replacen("b.prev=&raw mut *h;", "", 1),
            "fold Apart(h,a,b);",
        ),
        (
            CHAIN.replacen(
                "a.prev=null<Node>(); a.next=null<Node>();",
                "a.prev=null<Node>();",
                1,
            ),
            "fold Apart(h,a,b);",
        ),
        (
            CHAIN.replace(fold, "fold Linked(h,a,b);"),
            "    fold Linked(h,a,b);\n    return List{head:h,first:b",
        ),
        (
            CHAIN.replace("free(a); free(b);", "free(a);"),
            "finish Linked",
        ),
        (
            CHAIN.replace("free(a); free(b);", "free(a); free(a); free(b);"),
            "free(a); free(b);",
        ),
        (
            CHAIN.replace(
                "h.next=&raw mut *b; b.prev",
                "let hold=&mut *b; free(b); assert hold.value==0; h.next=&raw mut *b; b.prev",
            ),
            "free(b); assert hold",
        ),
    ] {
        let result = library(&src).verify_provider("chain");
        let Err(ProviderError::Unproved(ds)) = result else {
            panic!("{site}: {result:?}")
        };
        let at = src.find(site.trim_start()).unwrap();
        assert!(ds.iter().any(|d|d.source_span().start()==at && matches!(d.check(),DiagnosticCheck::Resource(o) if match site {
            "free(a); free(b);" => d.status()==Refuted && matches!(o.kind(),K::PermissionAvailable{..}),
            "free(b); assert hold"=>d.status()==Refuted && matches!(o.kind(),K::LoanCompatible{..}),
            "return Split"=>d.status()==Unknown && matches!(o.kind(),K::PredicateInterfaceValid{ensures:true,..}),
            _=>d.status()==Unknown && matches!(o.kind(),K::PredicateActionValid{..}),
        })),"{site} {ds:?}");
    }
}
