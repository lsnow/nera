//! Real replacement, independently checked caller and final closed implementation.
#[path = "support/bump.rs"]
mod fixture;
use ResourceObligationKind as K;
use fixture::*;
use nera::{
    session::{
        CallerError,
        diagnostics::{ModuleReason, SiteRole},
    },
    verification::{DiagnosticCheck, VerificationPreview},
    verifier::summary::*,
    *,
};
fn text(s: &str, span: ByteSpan) -> &str {
    &s[span.start()..span.end()]
}
fn run(v: &ValidatedVirUnit) -> u64 {
    let r = interpret(v.resolve().unwrap().runtime()).unwrap();
    let [VirRuntimeValue::U64(n)] = r.values() else {
        panic!()
    };
    *n
}
#[test]
fn replace_is_an_independent_linear_transition_not_an_in_place_cast() {
    let p = session(&[("bump", LIB)], None)
        .verify_provider("bump")
        .unwrap();
    assert_eq!(p.verified_function_count(), 7);
    for (entry, _, _) in CASES {
        let a = session(&[("app", APP)], Some(entry))
            .verify_caller("app", &[p.root()])
            .unwrap();
        assert_eq!((a.verified_function_count(), a.calls().len()), (6, 20));
        let compiler = full(LIB, APP, entry);
        let linked = compiler.link_application(&a, &[], &[&p]).unwrap();
        linked.replay(&compiler).unwrap();
        let preview = linked.preview();
        let report = preview.verification().unwrap();
        assert!(preview.is_checked() && report.trust_report().entries().is_empty());
        assert_eq!(report.functions().len(), 13);
        for f in report.functions().values() {
            let s = f.summary();
            assert_eq!(s.state, SummaryState::Closed);
            assert!(
                s.audit_complete
                    && s.call_uses
                        .iter()
                        .all(|c| c.outcome == CallSummaryOutcome::Applied)
            );
        }
        assert_eq!(run(linked.validated_unit()), 49);
    }
}
#[test]
fn normal_worlds_release_old_and_export_aligned_initialized_storage() {
    let compiler = full(LIB, APP, "app::main");
    let costs = compiler.analyze("app").unwrap();
    let costs = costs.source_costs().unwrap();
    eprintln!("{costs:?}");
    assert!(costs.values().all(|c| c.lifetimes == 0));
    assert_eq!(costs["app"].actions, 0);
    let (preview, measured) =
        nera::verification::costs::measure(|| compiler.verify("app").unwrap());
    assert!(preview.is_checked());
    let layers = preview.verification_costs().unwrap();
    assert_eq!((measured.programs, layers.len()), (1, 2));
    assert!(!measured.truncated);
    eprintln!("retained {layers:?}\nmeasured {measured:?}");
    let runtime = &preview.validated_unit().unwrap().as_unit().runtime;
    let report = preview.verification().unwrap();
    let id = |name: &str| {
        runtime
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id
    };
    for (name, capacity) in [("bump::reserve", 4), ("bump::allocate", 8)] {
        let f = id(name);
        let b = runtime
            .abis
            .function(f)
            .unwrap()
            .signature
            .borrow_result()
            .unwrap();
        assert_eq!((b.parameter, b.access), (0, BorrowAccess::Mutable));
        assert!(
            matches!(b.projection,BorrowProjection::ArraySlice{offset_bytes:8,stride_bytes:8,length,..} if length==capacity)
        );
        let body = &report.functions()[&f];
        let Knowledge::Known(alts) = &body.summary().normal_returns else {
            panic!()
        };
        let mut seen = 0;
        for w in alts.iter().flat_map(|a| &a.worlds) {
            let SummaryValue::Pointer(p) = &w.values[0].value else {
                panic!()
            };
            assert_eq!(p.alignment, 8);
            assert!(
                matches!(&p.resource,Knowledge::Known(ResourceName::Input{parameter:0,payload_offsets}) if payload_offsets.is_empty())
            );
            seen += 1;
        }
        assert!(seen >= 2);
    }
    let body = &report.functions()[&id("bump::grow")];
    let Knowledge::Known(alts) = &body.summary().normal_returns else {
        panic!()
    };
    let old = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let mut seen = 0;
    for w in alts.iter().flat_map(|a| &a.worlds) {
        seen += 1;
        let source = w.resources.iter().find(|r| r.name == old).unwrap();
        assert_eq!(
            (source.size, source.liveness, source.ownership),
            (40, LivenessState::Dead, OwnershipState::Unowned)
        );
        assert_eq!(w.effects.may_free, Knowledge::Known(vec![old.clone()]));
        let SummaryValue::Pointer(p) = &w.values[0].value else {
            panic!()
        };
        let Knowledge::Known(fresh @ ResourceName::Fresh(_)) = &p.resource else {
            panic!()
        };
        let target = w.resources.iter().find(|r| &r.name == fresh).unwrap();
        assert_eq!(
            (
                target.size,
                target.alignment,
                target.liveness,
                target.ownership
            ),
            (72, 8, LivenessState::Live, OwnershipState::Owned)
        );
        let all = ByteRange::new(0, 72).unwrap();
        assert!(target.initialization.initialized().contains(all));
        assert!(w.values.iter().any(|v|matches!(&v.value,SummaryValue::Permission(q) if q.resource==p.resource && q.authority==SummaryAuthority::Owner && q.free==FreeCapability::Yes && q.range==SummaryRange::Exact(all))));
    }
    assert!(seen > 0);
}
fn invalid(lib: &str, app: &str) -> VerificationPreview {
    let v = full(lib, app, "app::main").verify("app").unwrap();
    assert!(!v.is_checked());
    v.verification().unwrap();
    v
}
#[test]
fn overlapping_lease_overrun_and_wrong_cursor_fail_inside_the_provider() {
    use ObligationStatus::Unknown;
    for (from, to, site, kind, target) in [
        (
            "slots[start..end]",
            "slots[0usize..end]",
            "&mut p.slots[0usize..end]",
            "loan",
            "bump::reserve",
        ),
        (
            "while i<4usize",
            "while i<=4usize",
            "[i]",
            "index",
            "bump::grow",
        ),
        (
            "q.cursor=saved;",
            "q.cursor=0usize;",
            "ensures result.cursor==old(p.cursor);",
            "post",
            "bump::grow",
        ),
        (
            "    let empty=",
            "    p.cursor=0usize;\n    let empty=",
            "ensures p.cursor==old(p.cursor)+len(result);",
            "post",
            "bump::reserve",
        ),
        (
            "    q.slots=[0;8];",
            "",
            "fold Live(q);",
            "init",
            "bump::grow",
        ),
    ] {
        let lib = LIB.replacen(from, to, 1);
        let v = invalid(&lib, APP);
        let r = v.verification().unwrap();
        let id = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.name == target)
            .unwrap()
            .id;
        let mut sites = vec![];
        let found = r
            .diagnostics()
            .iter()
            .filter(|d| d.function() == id && d.status() == Unknown)
            .any(|d| {
                let at = text(&lib, d.source_span());
                sites.push(at);
                at == site
                    && (kind != "index"
                        || d.source_span().start() == lib.find("p.slots[i]").unwrap() + 7)
                    && match d.check() {
                        DiagnosticCheck::Postcondition(_) => kind == "post",
                        DiagnosticCheck::Resource(o) => matches!(
                            (kind, o.kind()),
                            ("loan", K::LoanCompatible { .. })
                                | ("index", K::IndexWithinBounds { .. })
                                | ("init", K::PredicateActionValid { .. })
                        ),
                        _ => false,
                    }
            });
        assert!(found, "{kind}: {sites:?}");
        assert!(
            r.functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == target && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}
fn client(body: &str) -> String {
    format!(
        "{}fn main()->u64 {{let s=create();{body}return 0;}}",
        APP.split_once("fn seed").unwrap().0
    )
}
#[test]
fn aliases_expire_at_growth_reset_and_both_destructors() {
    let p = session(&[("bump", LIB)], None)
        .verify_provider("bump")
        .unwrap();
    for (before, view, op, cleanup) in [
        (
            "",
            "reserve(&mut *s,1usize)",
            "let l=grow(s)",
            "release(l);",
        ),
        ("", "reserve(&mut *s,1usize)", "discard(s)", ""),
        (
            "let l=grow(s);",
            "allocate(&mut *l,1usize)",
            "reset(&mut *l)",
            "release(l);",
        ),
        (
            "let l=grow(s);",
            "allocate(&mut *l,1usize)",
            "release(l)",
            "",
        ),
    ] {
        let src = client(&format!(
            "{before}let v={view};let alias=&mut v[..];{op};let n=len(alias);{cleanup}"
        ));
        let e = session(&[("app", &src)], Some("app::main"))
            .verify_caller_detailed("app", &[p.root()])
            .unwrap_err();
        let d = e.diagnostic;
        assert_eq!(d.reason, ModuleReason::ExpiredView);
        assert_eq!(text(&src, d.primary.unwrap()), "alias");
        let call = op.trim_start_matches("let l=");
        assert!(
            d.related
                .iter()
                .any(|s| s.role == SiteRole::SourceReused && text(&src, s.span) == call)
        );
        // A length can be a detached word in closed VIR. Keep a real write
        // alive past the operation, not merely a use of that scalar.
        let src = client(&format!(
            "{before}let v={view};{op};if len(v)>0usize {{v[0]=1;}}{cleanup}"
        ));
        let v = invalid(LIB, &src);
        let expected = if call.starts_with("reset") {
            src.find(call).unwrap() + 6
        } else {
            src.find(call).unwrap()
        };
        let r = v.verification().unwrap();
        assert!(r.diagnostics().iter().any(|d| {
            d.source_span().start()==expected && d.status()==ObligationStatus::Refuted &&
            matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(),K::LoanCompatible{..}))
        }),"{op}");
    }
}
#[test]
fn delegation_tracks_both_protocols_and_cannot_swap_the_output_predicate() {
    let p = session(&[("bump", LIB)], None)
        .verify_provider("bump")
        .unwrap();
    let relay = "module relay;
        use bump::Live; use bump::Region; use bump::Ready; use bump::Expanded; use bump::grow;
        pub fn upgrade(old:Own<Region>)->Own<Expanded>
        requires Ready(old); ensures Live(result); {return grow(old);}";
    let r = session(&[("relay", relay)], None)
        .verify_caller("relay", &[p.root()])
        .unwrap();
    let app =
        client("let l=upgrade(s);release(l);").replace("use bump::grow;", "use relay::upgrade;");
    let a = session(&[("app", &app)], Some("app::main"))
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let compiler = session(
        &[("app", &app), ("relay", relay), ("bump", LIB)],
        Some("app::main"),
    );
    let linked = compiler.link_application(&a, &[&r], &[&p]).unwrap();
    assert_eq!(run(linked.validated_unit()), 0);
    for change in ["Ready(result)", "Live(old)"] {
        let bad = relay.replace("Live(result)", change);
        let e = session(&[("relay", &bad)], None)
            .verify_caller_detailed("relay", &[p.root()])
            .unwrap_err();
        assert_eq!(e.diagnostic.reason, ModuleReason::DelegateMismatch);
        assert_eq!(text(&bad, e.diagnostic.primary.unwrap()), "grow(old)");
    }
}

#[test]
fn memory_safety_and_cursor_preservation_do_not_imply_element_equality() {
    let changed = LIB.replace("q.slots[i]=p.slots[i];", "q.slots[i]=p.slots[0];");
    let v = full(&changed, APP, "app::main").verify("app").unwrap();
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 31);
}

#[test]
fn no_protocol_substitution_or_unconditional_progress() {
    let p = session(&[("bump", LIB)], None)
        .verify_provider("bump")
        .unwrap();
    for body in [
        "release(s);",
        "let l=grow(s);discard(l);",
        "let l=grow(s);let m=grow(l);release(m);",
    ] {
        let src = client(body);
        assert!(matches!(
            session(&[("app", &src)], Some("app::main")).verify_caller("app", &[p.root()]),
            Err(CallerError::Unsupported(
                "sealed operation signature mismatch"
            ))
        ));
    }
    for (body, site) in [
        ("let l=grow(s);discard(s);release(l);", "discard(s)"),
        (
            "let l=grow(s);let v=allocate(&mut *l,1usize);let x=v[0];release(l);",
            "[0]",
        ),
    ] {
        let src = client(body);
        let err = session(&[("app", &src)], Some("app::main"))
            .verify_caller("app", &[p.root()])
            .unwrap_err();
        let CallerError::Unproved(ds) = err else {
            panic!("{err:?}")
        };
        assert!(
            ds.iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                let at = text(&src, d.source_span());
                at.contains(site)
                    && matches!(
                        (site, o.kind(), o.status()),
                        (
                            "discard(s)",
                            K::PermissionAvailable { .. },
                            ObligationStatus::Refuted
                        ) | (
                            "[0]",
                            K::SliceIndexWithinBounds { .. },
                            ObligationStatus::Unknown
                        )
                    )
            }),
            "{body}: {:?}",
            ds.iter()
                .map(|d| (text(&src, d.source_span()), d.check()))
                .collect::<Vec<_>>()
        );
    }
}
