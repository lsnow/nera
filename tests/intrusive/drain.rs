use super::*;

#[test]
fn the_retained_suffix_can_move_and_cross_calls_after_releasing_its_predecessor() {
    let reordered = DRAIN
        .replace(
            "value:u64, prev:ptr<Node>, next:ptr<Node>",
            "next:ptr<Node>, value:u64, prev:ptr<Node>",
        )
        .replace("rest.prev==a", "a==rest.prev")
        .replace("last.prev==b", "b==last.prev")
        .replace("prev", "prior")
        .replace("next", "following")
        .replace("Segment", "Range")
        .replace("Node", "Item");
    for src in [DRAIN, reordered.as_str()] {
        let v = preview(src);
        assert!(v.is_checked(), "{:?}", v.outcome());
        assert_eq!(run(v.validated_unit().unwrap()), 42);
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().state == SummaryState::Closed && f.summary().audit_complete)
        );
        let main = report
            .functions()
            .values()
            .find(|f| !f.summary().call_uses.is_empty())
            .unwrap();
        let calls = &main.summary().call_uses;
        assert_eq!(calls.len(), 3);
        assert!(
            calls
                .iter()
                .all(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::Applied)
        );
        let [exit] = main.cfg().returns() else {
            panic!()
        };
        let state = exit.state();
        assert_eq!(state.predicate_instance_count(), 0);
        assert_eq!(state.allocations().len(), 3);
        assert!(state.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
    }
}

#[test]
fn a_dead_address_matching_the_argument_does_not_authorize_a_fresh_fold() {
    let src=DRAIN.replace("middle.value=12; middle.prev=a;", "let other=alloc<Node>(1); let prior=&raw mut *other;\n    middle.value=12; middle.prev=prior;")
        .replace("fold Segment(middle,end,a,c);", "free(other);\n    fold Segment(middle,end,prior,c);")
        .replace("rest,end,a,c", "rest,end,prior,c");
    let v = preview(&src);
    let report = v.verification().unwrap();
    let at = src.find("fold Segment(middle,end,prior,c);").unwrap();
    assert!(report.diagnostics().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))));
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| &f.summary().call_uses)
            .any(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::Preconditions)
    );
}

#[test]
fn an_old_link_is_not_a_live_owner_or_a_substitute_for_the_original_arguments() {
    let check = "assert rest.prev==a;";
    for (from, to, site, status) in [
        (
            "free(first);",
            "",
            "finish Segment(first,end,end,c);",
            Unknown,
        ),
        (
            check,
            "assert rest.prev!=a;",
            "assert rest.prev!=a;",
            Refuted,
        ),
        (
            check,
            "assert rest.prev==b;",
            "assert rest.prev==b;",
            Unknown,
        ),
        (check, "rest.prev=c; assert rest.prev==a;", check, Unknown),
        (check, "let stale=first.value;", "first.value", Refuted),
        (check, "free(first);", "free(first);", Refuted),
        (
            "let mut rest=middle;",
            "free(middle); let mut rest=middle;",
            "free(middle);",
            Refuted,
        ),
        (
            "rest=walk(rest,end,a,c",
            "rest=walk(rest,end,b,c",
            "walk(rest,end,b,c",
            Unknown,
        ),
    ] {
        let src = DRAIN.replace(from, to);
        let v = preview(&src);
        assert!(!v.is_checked());
        let report = v.verification().unwrap();
        let at = src.rfind(site).unwrap()
            + if site == "first.value" {
                "first".len()
            } else {
                0
            };
        assert!(
            report.diagnostics().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.status() == status
                    && d.source_span().start() == at
                    && match site {
                        "free(middle);" => matches!(o.kind(), K::PermissionAvailable { .. }),
                        "first.value" => matches!(o.kind(), K::AllocationLive { .. }),
                        "free(first);" => matches!(o.kind(), K::ObjectAllocationLive { .. }),
                        "finish Segment(first,end,end,c);" => {
                            matches!(o.kind(), K::PredicateActionValid { .. })
                        }
                        "walk(rest,end,b,c" => {
                            matches!(o.kind(), K::PredicateInterfaceValid { ensures: false, .. })
                        }
                        _ => matches!(o.kind(), K::CheckTrue { .. }),
                    }
            }),
            "{site} {to}"
        );
        let main = report
            .functions()
            .values()
            .find(|f| !f.summary().call_uses.is_empty())
            .unwrap();
        assert_ne!(main.summary().state, SummaryState::Closed);
        if site.starts_with("walk(") || site.starts_with("finish ") {
            assert!(
                main.summary()
                    .call_uses
                    .iter()
                    .any(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::Preconditions)
            );
        }
    }
    let src = DRAIN.replace(
        check,
        "let old=rest.prev; let stale=&*old; let bad=stale.value;",
    );
    let v = preview(&src);
    assert!(v.verification().is_none());
    assert!(v.frontend_issues().iter().any(|i| {
        i.diagnostic()
            .message()
            .contains("one unambiguous existing Own carrier")
            && i.diagnostic().primary_span().unwrap().start() == src.find("&*old").unwrap()
    }));
}
