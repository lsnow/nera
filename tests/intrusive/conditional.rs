//! Source patterns must pay both public alternatives without access to any
//! private field or to the physical return slot. Recheck concrete ABI separately.
use super::*;
use nera::interface_contract::SealedExit;

fn issue(module: &str, src: &str) -> VerifiedProvider {
    CompilerSession::new(db(&[(module, src)]), Default::default())
        .unwrap()
        .verify_provider(module)
        .unwrap()
}
fn client(module: &str, src: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[(module, src)]),
        Default::default(),
        format!("{module}::main"),
    )
    .unwrap()
}

#[test]
fn patterns_have_no_result_allocation_and_only_hits_execute_the_unpack() {
    use VirInstruction as I;
    for (provider, lib, module, app, sites, executed, answer) in [
        ("search", SEARCH, "found", FOUND_MATCH.to_owned(), 1, 1, 42),
        (
            "search",
            SEARCH,
            "found",
            FOUND_MATCH.replace("left,42", "left,0"),
            1,
            0,
            0,
        ),
        (
            "relocate",
            RELOCATE,
            "rehome",
            REHOME_MATCH.to_owned(),
            3,
            2,
            42,
        ),
        (
            "relocate",
            RELOCATE,
            "rehome",
            REHOME_MATCH.replace("left,42", "left,0"),
            3,
            0,
            0,
        ),
    ] {
        for forbidden in [
            "attach_owner",
            "detach_owner",
            "&raw",
            "==",
            "fold ",
            "alloc<",
        ] {
            assert!(!app.contains(forbidden))
        }
        let full = CompilerSession::modules(
            db(&[(module, &app), (provider, lib)]),
            Default::default(),
            format!("{module}::main"),
        )
        .unwrap();
        let a = full.analyze(module).unwrap();
        let costs = a.source_costs().unwrap()[module];
        assert_eq!(
            (costs.contracts(), costs.actions, costs.lifetimes),
            (0, 0, 0)
        );
        let v = full.verify(module).unwrap();
        assert!(v.is_checked(), "{:?}", v.outcome());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let f = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.id == unit.runtime().entry)
            .unwrap();
        let mut counts = [0; 3];
        for op in f.blocks.iter().flat_map(|b| &b.instructions) {
            match &op.instruction {
                I::Allocate { .. } | I::PermissionAttach { .. } => {
                    panic!("caller manufactured a carrier")
                }
                I::PermissionDetach { .. } => {
                    counts[0] += 1;
                    let span = op.source_span;
                    assert!(app[..span.start()].ends_with("take::Hit("));
                }
                I::PointerCompare { .. } => counts[1] += 1,
                I::Call { target, .. } if target.symbol.ends_with("::take") => {
                    counts[2] += 1;
                    assert!(matches!(
                        target.signature.results.as_slice(),
                        [VirType::Pointer { .. }, VirType::Permission]
                    ));
                }
                _ => {}
            }
        }
        assert_eq!(counts, [sites; 3]);
        let runtime = unit.runtime();
        let run = interpret(runtime).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(answer)]);
        let mut unpacked = 0;
        for step in run.trace().iter().filter(|s| s.function == f.id) {
            if let VirTracePoint::Instruction(i) = step.point {
                let block = f.blocks.iter().find(|b| b.id == step.block).unwrap();
                unpacked += usize::from(matches!(
                    block.instructions[i as usize].instruction,
                    I::PermissionDetach { .. }
                ));
            }
        }
        assert_eq!(unpacked, executed);
    }
}

#[test]
fn conditional_patterns_require_exact_exhaustive_bindings_and_real_key_types() {
    let signed = issue("search", SEARCH);
    let (prefix, _) = FOUND_MATCH.split_once("        take::Hit").unwrap();
    let missing = format!("{prefix}    }}\n}}\n");
    for (app, site, reason) in [
        (
            missing,
            "take(left,42)",
            "conditional result requires both arms",
        ),
        (
            FOUND_MATCH.replace("Hit(rest,item)", "Miss(rest)"),
            "take::Miss(rest)",
            "expected exactly one Miss(owner) and one Hit(remainder, member)",
        ),
        (
            FOUND_MATCH.replace("Hit(rest,item)", "Hit(rest)"),
            "take::Hit(rest)",
            "expected exactly one Miss(owner) and one Hit(remainder, member)",
        ),
        (
            FOUND_MATCH.replace("take::Hit", "create::Hit"),
            "create::Hit",
            "result pattern must name the matched operation",
        ),
        (
            FOUND_MATCH.replace("Hit(rest,item)", "Hit(rest,rest)"),
            "rest)",
            "conditional owners must be distinct",
        ),
        (
            FOUND_MATCH.replace("Hit(rest,item)", "Hit(rest,_)"),
            "_)",
            "expected a fresh owner binding",
        ),
        (
            FOUND_MATCH.replace("Miss(intact) =>", "Miss(intact) if true =>"),
            "true",
            "conditional result arms cannot have guards",
        ),
    ] {
        let at = app.find(site).unwrap();
        let failure = client("found", &app)
            .verify_caller_detailed("found", &[signed.root()])
            .unwrap_err();
        assert!(
            matches!(failure.error,CallerError::Frontend(s,r) if s.start()==at && r==reason),
            "{site}: {failure:?}"
        );
        assert_eq!(failure.diagnostic.primary.unwrap().start(), at);
        let closed = search(SEARCH, &app).verify("found").unwrap();
        let [issue] = closed.frontend_issues() else {
            panic!("{site}")
        };
        assert_eq!(issue.diagnostic().message(), reason);
        assert_eq!(issue.diagnostic().primary_span().unwrap().start(), at);
        assert!(closed.validated_unit().is_none());
    }
    let bad = FOUND_MATCH.replace("left,42", "left,true");
    let at = bad.find("true").unwrap();
    let e = client("found", &bad)
        .verify_caller("found", &[signed.root()])
        .unwrap_err();
    assert!(
        matches!(e,CallerError::Frontend(s,_) if s.start()==at),
        "{e:?}"
    );
    let closed = search(SEARCH, &bad).verify("found").unwrap();
    assert_eq!(
        closed.frontend_issues()[0]
            .diagnostic()
            .primary_span()
            .unwrap()
            .start(),
        at
    );
}

#[test]
fn independent_match_never_specializes_a_branch_to_the_private_key() {
    let signed = issue("search", SEARCH);
    for (key, exit) in [(42, "return 0;"), (0, "return value;")] {
        let app = FOUND_MATCH
            .replace("left,42", &format!("left,{key}"))
            .replace(exit, &format!("assert false; {exit}"));
        let closed = search(SEARCH, &app).verify("found").unwrap();
        assert!(closed.is_checked());
        let e = client("found", &app)
            .verify_caller("found", &[signed.root()])
            .unwrap_err();
        assert!(
            matches!(e,CallerError::Unproved(ref ds) if ds.iter().any(|d|d.source_span().start()==app.find("assert false").unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..})))),
            "{e:?}"
        );
    }
    for (drop, exit) in [
        (
            "let missed=destroy(intact,null<List>(),null<List>());",
            "return 0;",
        ),
        (
            "let done=destroy(right,null<List>(),null<List>());",
            "return value;",
        ),
        (
            "let value=destroy(shorter,null<List>(),null<List>());",
            "return value;",
        ),
    ] {
        let app = FOUND_MATCH.replace(drop, "");
        let e = client("found", &app)
            .verify_caller("found", &[signed.root()])
            .unwrap_err();
        assert!(
            matches!(e,CallerError::OutstandingOwner(s) if s.start()==app.find(exit).unwrap()),
            "{drop}: {e:?}"
        );
    }
    let app = FOUND_MATCH.replace("free(item);", "");
    let failure = client("found", &app)
        .verify_caller_detailed("found", &[signed.root()])
        .unwrap_err();
    assert!(matches!(
        failure.error,
        CallerError::Unsupported("expected a detached member move or release")
    ));
    assert_eq!(
        failure.diagnostic.primary.unwrap().start(),
        app.find("walk(rest,").unwrap()
    );
}

#[test]
fn no_same_typed_role_swap_stale_root_or_unrelated_operation_can_use_a_hit() {
    let provider = issue("relocate", RELOCATE);
    let reject = |s: &str| {
        client("rehome", s)
            .verify_caller_detailed("rehome", &[provider.root()])
            .unwrap_err()
    };
    for call in [
        "insert(item,right)",
        "insert(right,rest)",
        "insert(item,item)",
    ] {
        let app = REHOME_MATCH.replace("insert(right,item)", call);
        let failure = reject(&app);
        assert!(
            matches!(
                failure.error,
                CallerError::Unsupported("expected the detached member of this protocol")
            ),
            "{failure:?}"
        );
        let at = app.find(call).unwrap();
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            at + call.find(',').unwrap() + 1
        );
        let closed = rehome(RELOCATE, &app).verify("rehome").unwrap();
        assert!(
            closed.diagnostics().unwrap().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                if call == "insert(item,item)" {
                    d.source_span().start() == at + call.find(',').unwrap() + 1
                        && d.status() == Refuted
                        && matches!(o.kind(), K::PermissionAvailable { .. })
                } else {
                    d.source_span().start() == at
                        && d.status() == Unknown
                        && matches!(o.kind(), K::PredicateInterfaceValid { ensures: false, .. })
                }
            }),
            "{call}"
        );
    }
    let stale = REHOME_MATCH.replace("take(rest,42)", "take(left,42)");
    let failure = reject(&stale);
    assert!(matches!(
        failure.error,
        CallerError::Unsupported("expected a live segment of this protocol")
    ));
    assert_eq!(
        failure.diagnostic.primary.unwrap().start(),
        stale.rfind("left,42").unwrap()
    );
    let wrong = REHOME_MATCH
        .replace("match take(left,42)", "match insert(left,right)")
        .replacen("take::", "insert::", 2);
    let failure = reject(&wrong);
    assert!(matches!(
        failure.error,
        CallerError::Unsupported("expected conditional segment operation")
    ));
    let at = wrong.find("insert(left,right)").unwrap();
    assert_eq!(failure.diagnostic.primary.unwrap().start(), at);
    let closed = rehome(RELOCATE, &wrong).verify("rehome").unwrap();
    let [issue] = closed.frontend_issues() else {
        panic!()
    };
    assert_eq!(
        issue.diagnostic().message(),
        "operation has no conditional owner result"
    );
    assert_eq!(issue.diagnostic().primary_span().unwrap().start(), at);
}

#[test]
fn miss_can_move_the_whole_input_through_a_reader_but_hit_cannot_use_it() {
    let signed = issue("search", SEARCH);
    let app=FOUND_MATCH.replace("left,42","left,0").replace("let missed=destroy(intact,", "let whole=walk(intact,null<List>(),null<List>(),8);\n            let missed=destroy(whole,");
    let proof = client("found", &app)
        .verify_caller("found", &[signed.root()])
        .unwrap();
    let full = search(SEARCH, &app);
    let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 0);
    let cfg = linked.preview().verification().unwrap();
    let entry = &cfg.functions()[&linked.validated_unit().as_unit().runtime.entry];
    let [left, right, _, walk, release, other] = entry.summary().call_uses.as_slice() else {
        panic!()
    };
    use super::stream_tests::owners;
    assert_eq!(owners(left, true), owners(walk, false));
    assert_eq!(owners(left, true), owners(release, false));
    assert_eq!(owners(right, true), owners(other, false));
    for (old, new) in [
        ("walk(rest,", "walk(intact,"),
        ("destroy(whole,", "destroy(intact,"),
    ] {
        let bad = app.replace(old, new);
        let failure = client("found", &bad)
            .verify_caller_detailed("found", &[signed.root()])
            .unwrap_err();
        assert!(
            matches!(
                failure.error,
                CallerError::Unsupported("expected a live package of the declared type")
            ),
            "{failure:?}"
        );
        let span = failure.diagnostic.primary.unwrap();
        assert_eq!(
            span.start(),
            bad.rfind(new).unwrap() + new.find('(').unwrap() + 1,
            "{failure:?}"
        );
    }
}

#[test]
fn the_signed_operation_not_its_spelling_or_pattern_order_selects_the_protocol() {
    let lib = SEARCH.replace("take(", "select(");
    let (head, arms) = FOUND_MATCH.split_once("        take::Miss").unwrap();
    let (miss, tail) = arms.split_once("        take::Hit").unwrap();
    let (hit, close) = tail.rsplit_once("    }\n}").unwrap();
    let app = format!("{head}        take::Hit{hit}        take::Miss{miss}    }}\n}}{close}")
        .replace("take", "select")
        .replace("left,42", "left,40+2");
    let provider = issue("search", &lib);
    let proof = client("found", &app)
        .verify_caller("found", &[provider.root()])
        .unwrap();
    let call = &proof.calls()[2];
    assert_eq!(
        proof.assumptions()["search"].exits[&call.target],
        SealedExit::SegmentExtracted
    );
    assert_eq!(call.span.start(), app.find("select(left,40+2)").unwrap());
    let full = search(&lib, &app);
    let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 42);
}
