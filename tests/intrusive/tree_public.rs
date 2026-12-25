//! Separate provider, source-free caller and actual source link for branching packages.
use super::{
    parent_tree::{FOREST, GROVE, forest_path},
    stream_tests::owners,
    *,
};
use nera::{
    interface_contract::{EffectTarget::*, SealedExit},
    session::{LinkError, ProviderError, ReuseKind},
};
use std::collections::BTreeSet;

fn issue(source: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("forest", source)]), Default::default())
        .unwrap()
        .verify_provider("forest")
}
fn application(source: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("grove", source)]), Default::default(), "grove::main").unwrap()
}

#[test]
fn only_the_nominal_responsibility_and_the_checked_dispositions_cross_the_boundary() {
    let provider = issue(FOREST).unwrap();
    assert_eq!(provider.verified_function_count(), 3);
    let public = provider.root().summary();
    let contracts = public.contracts();
    assert_eq!(&contracts.trees, public.opaque_types());
    assert_eq!(contracts.trees.len(), 1);
    assert!(
        contracts.segments.is_empty()
            && contracts.packages.is_empty()
            && contracts.products.is_empty()
    );
    assert!(public.module().types.is_empty() && contracts.predicates.is_empty());
    for private in [
        "parent",
        "left",
        "right",
        "InductiveChild",
        "Tree(",
        "payload_offsets",
        "key",
        "fields",
    ] {
        assert!(
            !format!("{:?}", provider.root()).contains(private),
            "{private}"
        );
    }
    for hidden in [
        "attach_owner",
        "detach_owner",
        "alloc<",
        "free(",
        "&raw",
        "fold ",
        "requires ",
        "ensures ",
        "'",
        ".parent",
        ".left",
        ".right",
    ] {
        assert!(!GROVE.contains(hidden));
    }
    let app = application(GROVE);
    assert_eq!(app.sources().entries().len(), 1);
    let proof = app.verify_caller("grove", &[provider.root()]).unwrap();
    assert_eq!(proof.verified_function_count(), 1);
    let imports = &proof.assumptions()["forest"];
    assert_eq!(proof.calls().len(), 7);
    for (i, call) in proof.calls().iter().enumerate() {
        let e = &imports.effects[&call.target];
        let disposition = match i {
            0 | 1 => {
                assert!(e.may_read.is_empty() && e.may_free.is_empty());
                assert_eq!(e.may_write, [Fresh].into());
                SealedExit::TreeCreated
            }
            2..=4 => {
                assert_eq!(e.may_read, [Parameter(0)].into());
                assert!(e.may_write.is_empty() && e.may_free.is_empty());
                SealedExit::TreeReturned
            }
            _ => {
                assert_eq!(e.may_read, [Parameter(0)].into());
                assert_eq!(e.may_write, e.may_read);
                assert_eq!(e.may_free, e.may_read);
                SealedExit::TreeReleased
            }
        };
        assert_eq!(imports.exits[&call.target], disposition);
    }
    assert!(
        matches!(app.link_application(&proof,&[],&[&provider]),Err(LinkError::MissingSource(s)) if s=="forest")
    );
    let full = grove(FOREST, GROVE);
    let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
    linked.replay(&full).unwrap();
    let unit = linked.validated_unit();
    let resolved = unit.resolve().unwrap();
    let execution = interpret(resolved.runtime()).unwrap();
    assert_eq!(execution.values(), [VirRuntimeValue::U64(42)]);
    // Read only at the root and two descendants on a hit, twice before
    // reaching the limit, and all four nodes on the path ending at null.
    let mut views = vec![];
    let mut releases = 0;
    let runtime = resolved.runtime();
    for event in execution.trace() {
        let VirTracePoint::Instruction(i) = event.point else {
            continue;
        };
        let f = runtime
            .functions
            .iter()
            .find(|f| f.id == event.function)
            .unwrap();
        let block = f.blocks.iter().find(|b| b.id == event.block).unwrap();
        match block.instructions[i as usize].instruction {
            VirInstruction::Call { .. } if f.id == unit.as_unit().runtime.entry => views.push(0),
            VirInstruction::LoanBeginChecked { .. } => *views.last_mut().unwrap() += 1,
            VirInstruction::Free { .. } => releases += 1,
            _ => {}
        }
    }
    assert_eq!(views, [0, 0, 3, 2, 4, 0, 0]);
    assert_eq!(releases, 10);
    let report = linked.preview().verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(report.functions().len(), 4);
    for f in report.functions().values() {
        let s = f.summary();
        assert_eq!(s.state, SummaryState::Closed);
        assert!(s.audit_complete && f.cfg().all_obligations_proven());
        if s.inductive.is_some() {
            assert!(f.cfg().closure_audited());
            assert_eq!(f.cfg().returns().len(), 3);
        }
        if let Some(r) = &s.recursion {
            assert!(s.drain.is_some() && r.final_recheck && r.peak_worlds == 4);
        }
    }
    let entry = &report.functions()[&unit.as_unit().runtime.entry];
    let [first, second, hit, limit, end, drop_b, drop_a] = entry.summary().call_uses.as_slice()
    else {
        panic!()
    };
    let a = owners(first, true);
    let b = owners(second, true);
    assert_eq!((a.len(), b.len()), (5, 5));
    assert_eq!(a.iter().chain(&b).collect::<BTreeSet<_>>().len(), 10);
    for (call, original) in [(hit, &a), (limit, &b), (end, &a)] {
        assert_eq!(
            call.observation
                .worlds
                .iter()
                .map(|w| w.return_evidence)
                .collect::<BTreeSet<_>>(),
            [0, 1, 2].into()
        );
        assert_eq!(&owners(call, false), original);
    }
    assert_eq!(owners(drop_b, false), b);
    assert_eq!(owners(drop_a, false), a);
    for exit in entry.cfg().returns() {
        assert_eq!(exit.state().predicate_instance_count(), 0);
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
fn private_width_layout_height_and_result_change_without_reusing_source_authority() {
    let old = issue(FOREST).unwrap();
    let app = application(GROVE);
    let proof = app.verify_caller("grove", &[old.root()]).unwrap();
    let reordered = FOREST
        .replace(
            "key:u64, parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>,",
            "right:ptr<Node>, left:ptr<Node>, parent:ptr<Node>, key:u64,",
        )
        .replace(
            "Tree(l,end,root);\n        Tree(r,end,root);",
            "Tree(r,end,root); Tree(l,end,root);",
        )
        .replace("c.key=42;", "c.key=41;");
    let wider = forest_path(&[])
        .replace("key:u64, parent:", "key:u64, third:ptr<Node>, parent:")
        .replace("exists l:", "exists x:ptr<Node>=root.third; exists l:")
        .replace("Tree(r,end,root);", "Tree(r,end,root); Tree(x,end,root);")
        .replace("n0.parent=nil;", "n0.third=nil; n0.parent=nil;")
        .replace(
            "free(root);",
            "let other=root.third; if other!=nil { let paid=destroy(other); } free(root);",
        );
    for (lib, count, width) in [
        (forest_path(&[]), 1, 2),
        (forest_path(&["left"]), 2, 2),
        (forest_path(&["right", "left", "right"]), 4, 2),
        (reordered, 5, 2),
        (wider, 1, 3),
    ] {
        let lib = lib.replace("return 42;", "return 43;");
        let new = issue(&lib).unwrap();
        assert_eq!(proof.check_reuse(&app, &[new.root()]), Ok(ReuseKind::Exact));
        let full = grove(&lib, GROVE);
        assert!(
            matches!(full.link_application(&proof,&[],&[&old]),Err(LinkError::Input(s)) if s=="forest")
        );
        let linked = full.link_application(&proof, &[], &[&new]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(run(linked.validated_unit()), 43);
        let fs = linked.preview().verification().unwrap().functions();
        let calls = &fs[&linked.validated_unit().as_unit().runtime.entry]
            .summary()
            .call_uses;
        for (create, sites) in [(0, &[2, 4, 6][..]), (1, &[3, 5][..])] {
            let original = owners(&calls[create], true);
            assert_eq!(original.len(), count);
            for &i in sites {
                assert_eq!(owners(&calls[i], false), original);
            }
        }
        assert_eq!(
            fs.values()
                .find_map(|f| f.summary().recursion.as_ref())
                .unwrap()
                .peak_worlds,
            1 << width
        );
    }
}

#[test]
fn a_consumer_sorted_before_the_real_factory_does_not_become_an_application_entry() {
    let rename = |s: &str| {
        s.replace("create", "plant")
            .replace("walk", "inspect")
            .replace("destroy", "clear")
            .replace("Node", "Branch")
            .replace("Tree", "Crown")
    };
    let lib = rename(FOREST);
    let app = rename(GROVE).replace(
        "let again=inspect(hit,",
        "let moved=hit; let again=inspect(moved,",
    );
    let provider = issue(&lib).unwrap();
    let proof = application(&app)
        .verify_caller("grove", &[provider.root()])
        .unwrap();
    let full = grove(&lib, &app);
    let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 42);
}

#[test]
fn the_provider_must_pay_each_constructor_and_each_reader_back_edge_before_issuance() {
    for (old, new, at) in [
        ("a.parent=h", "a.parent=nil", "fold Tree(a,"),
        ("root.parent=nil", "root.parent=l", "fold Tree(root,"),
        ("prior=cursor;", "prior=low;", "invariant seen"),
        ("cursor=high;", "cursor=cursor;", "invariant seen"),
        ("let high=root.right;", "let high=root.left;", "low);"),
        (
            "if high!=nil { let right_done=destroy(high); }",
            "",
            "low);",
        ),
        (
            "if value==key { return root; }",
            "if value==key { assert false; return root; }",
            "assert false",
        ),
    ] {
        let src = FOREST.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{old}")
        };
        let start = src.find(at).unwrap();
        assert!(
            ds.iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == start
                    && match o.kind() {
                        K::PredicateActionValid { .. } => {
                            at.starts_with("fold") && d.status() == Unknown
                        }
                        K::LoopResourcesPreserved { .. } => {
                            at.starts_with("invariant") && d.status() == Unknown
                        }
                        K::PredicateCarrierMovable { .. } => at == "low);" && d.status() == Unknown,
                        K::CheckTrue { .. } => at == "assert false" && d.status() == Refuted,
                        _ => false,
                    }
            }),
            "{new}: {:?}",
            ds.first()
        );
    }
    let bad = FOREST.replace("let high=root.right;", "let high=root.parent;");
    let Err(ProviderError::Frontend(issues)) = issue(&bad) else {
        panic!()
    };
    let d = issues[0].diagnostic();
    assert_eq!(
        d.primary_span().unwrap().start(),
        bad.rfind("high);").unwrap()
    );
    assert_eq!(
        d.message(),
        "direct call argument type does not match the callee signature"
    );
}

#[test]
fn the_independent_client_cannot_copy_a_root_forge_an_endpoint_or_erase_word_arguments() {
    let p = issue(FOREST).unwrap();
    let reject = |src: &str| {
        application(src)
            .verify_caller_detailed("grove", &[p.root()])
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
            "destroy(again)",
            "destroy(hit)",
            "hit)",
            "expected a live package of the declared type",
        ),
        (
            "destroy(again)",
            "destroy(short)",
            "short)",
            "expected a live package of the declared type",
        ),
        (
            "null<Node>(),key",
            "&raw mut *right,key",
            "&raw",
            "expected the tree's typed null boundary",
        ),
        (
            "walk(left,null<Node>()",
            "walk(left,null<u64>()",
            "null<u64>",
            "expected the tree's typed null boundary",
        ),
        (
            "walk(right,null<Node>(),null<Node>(),11,2)",
            "walk(right,null<Node>(),null<Node>(),11)",
            "walk(",
            "wrong tree reader argument count",
        ),
    ] {
        let bad = GROVE.replace(old, new);
        let failure = reject(&bad);
        assert!(
            matches!(failure.error,CallerError::Unsupported(e) if e==reason),
            "{new}: {failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            GROVE.find(old).unwrap() + new.find(at).unwrap()
        );
    }
    for (old, new) in [("11,2", "true,2"), ("key,8", "key,true")] {
        let bad = GROVE.replace(old, new);
        assert!(
            matches!(reject(&bad).error,CallerError::Frontend(span,_) if span.start()==bad.find("true").unwrap())
        );
    }
    for (old, new, reason) in [
        (
            "let done=destroy(short);",
            "free(short);",
            "unsupported statement in sealed caller",
        ),
        (
            "let key=40+2;",
            "let x=left.left; let key=40+2;",
            "private sealed storage",
        ),
        (
            "key,8",
            "destroy(right),8",
            "unsupported expression or private resource use",
        ),
        (
            "let left=create();",
            "let left=alloc<Node>(1);",
            "unsupported expression or private resource use",
        ),
    ] {
        assert!(
            matches!(reject(&GROVE.replace(old,new)).error,CallerError::Unsupported(e) if e==reason)
        );
    }
    let unpaid = GROVE.replace("let done=destroy(short);", "");
    assert!(
        matches!(reject(&unpaid).error,CallerError::OutstandingOwner(span) if span.start()==unpaid.find("return value;").unwrap())
    );
    for check in ["assert value==42;", "assert value==done;"] {
        let bad = GROVE.replace("return value;", &format!("{check} return value;"));
        let CallerError::Unproved(ds) = reject(&bad).error else {
            panic!()
        };
        assert!(ds.iter().any(|d|d.source_span().start()==bad.find(check).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))));
    }
}

#[test]
fn separate_proofs_do_not_waive_the_concrete_link_budget() {
    // Both eight-node trees are live at the first reader. Its result
    // boundary has to replay the complete selection AND the retained tree.
    let lib = forest_path(&["right"; 7]);
    let provider = issue(&lib).unwrap();
    let proof = application(GROVE)
        .verify_caller("grove", &[provider.root()])
        .unwrap();
    let full = grove(&lib, GROVE);
    let preview = full.verify("grove").unwrap();
    let first = preview.diagnostics().unwrap().first().unwrap();
    let DiagnosticCheck::Resource(o) = first.check() else {
        panic!()
    };
    assert_eq!(
        first.source_span().start(),
        GROVE.find("walk(left,").unwrap()
    );
    assert_eq!(first.status(), Unknown);
    assert!(matches!(
        o.kind(),
        K::PredicateInterfaceValid { ensures: true, .. }
    ));
    assert_eq!(
        o.failure(),
        Some(ResourceFailure::Predicate(
            nera::verifier::PredicateError::Budget
        ))
    );
    assert!(matches!(
        full.link_application(&proof, &[], &[&provider]),
        Err(LinkError::ClosedVerification)
    ));
}

#[test]
fn identical_private_layouts_in_other_modules_do_not_supply_this_protocol() {
    let original = issue(FOREST).unwrap();
    let src = FOREST
        .replace("forest", "orchard")
        .replace("Node", "Seed")
        .replace("destroy", "retire");
    let other = CompilerSession::new(db(&[("orchard", &src)]), Default::default())
        .unwrap()
        .verify_provider("orchard")
        .unwrap();
    let bad = GROVE
        .replace(
            "use forest::Node;",
            "use forest::Node; use orchard::Seed; use orchard::retire;",
        )
        .replace("destroy(short)", "retire(short)");
    let failure = application(&bad)
        .verify_caller_detailed("grove", &[original.root(), other.root()])
        .unwrap_err();
    assert!(
        matches!(
            failure.error,
            CallerError::Unsupported("expected a live package of the declared type")
        ),
        "{failure:?}"
    );
    assert_eq!(
        failure.diagnostic.primary.unwrap().start(),
        bad.find("short);").unwrap()
    );
}
