use super::*;
use nera::verifier::summary::Knowledge;

#[test]
fn a_word_result_consumes_only_the_moved_owner_in_every_world() {
    let renamed = CONSUME
        .replace("prev", "back")
        .replace("next", "link")
        .replace("Node", "Cell")
        .replace("pop", "take")
        .replace("Segment", "Path")
        .replace(
            "value:u64, back:ptr<Cell>, link:ptr<Cell>",
            "link:ptr<Cell>, value:u64, back:ptr<Cell>",
        );
    for (src, n, expected) in [
        (CONSUME, 3, 42),
        (renamed.as_str(), 3, 42),
        (&consume_case(true), 1, 0),
        (&consume_case(false), 1, 42),
    ] {
        let v = preview(src);
        assert!(v.is_checked(), "{:?}", v.outcome());
        assert_eq!(run(v.validated_unit().unwrap()), expected);
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        let functions = report.functions();
        assert!(
            functions
                .values()
                .all(|f| f.summary().state == SummaryState::Closed && f.summary().audit_complete)
        );
        let leaf = functions
            .values()
            .find(|f| f.summary().inductive.is_some())
            .unwrap();
        let package = leaf.summary().inductive.as_ref().unwrap();
        assert!(package.consumes_head && !package.in_place && package.returns.is_empty());
        assert_eq!(leaf.cfg().returns().len(), 2);
        let Knowledge::Known(alts) = &leaf.summary().normal_returns else {
            panic!()
        };
        let mut evidence = Vec::new();
        for world in alts.iter().flat_map(|a| &a.worlds) {
            let [r] = world.resources.as_slice() else {
                panic!()
            };
            assert_eq!(
                (r.liveness, r.ownership),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
            assert_eq!(
                world.effects.may_free,
                Knowledge::Known(vec![r.name.clone()])
            );
            evidence.push(world.return_evidence);
        }
        evidence.sort();
        assert_eq!(evidence, [0, 1]);
        let main = functions
            .values()
            .find(|f| !f.summary().call_uses.is_empty())
            .unwrap();
        let calls = &main.summary().call_uses;
        assert_eq!(calls.len(), n);
        let mut freed = std::collections::BTreeSet::new();
        for call in calls {
            assert_eq!(call.outcome, CallSummaryOutcome::Applied);
            let worlds = &call.observation.worlds;
            assert_eq!(worlds.len(), 2);
            let root = worlds[0].resources[0].allocation;
            assert!(freed.insert(root));
            assert!(worlds.iter().all(|w| w.results.len() == 1
                && w.resources.len() == 1
                && w.resources[0].allocation == root));
        }
        let exit = main.cfg().returns()[0].state();
        assert_eq!(exit.predicate_instance_count(), 0);
        assert_eq!(exit.allocations().len(), n);
        assert!(exit.allocations().iter().all(|(id, a)| freed.contains(id)
            && a.liveness() == LivenessState::Dead
            && a.ownership() == OwnershipState::Unowned));
    }
}

#[test]
fn a_lone_requires_is_not_an_unrestricted_consume_annotation() {
    for src in [
        CONSUME.replacen("free(root);", "", 1),
        CONSUME.replace("free(root);\n        return 0;", "return 0;"),
        CONSUME.replace("let item=root.value;", "let item=root.value; root.value=0;"),
    ] {
        let v = preview(&src);
        assert!(v.verification().is_none());
        assert!(v.frontend_issues().iter().any(|i| {
            i.diagnostic()
                .message()
                .contains("head-consuming leaf profile")
                && i.diagnostic().primary_span().unwrap().start()
                    == src.find("predicate Segment").unwrap()
        }));
    }
}

#[test]
fn a_failed_leaf_or_mismatched_actual_cannot_consume_a_package() {
    for (old, new, site, status, outcome) in [
        (
            "pop(middle,end,a,c)",
            "pop(middle,end,b,c)",
            "pop(middle,end,b,c)",
            Unknown,
            CallSummaryOutcome::Preconditions,
        ),
        (
            "pop(middle,end,a,c)",
            "pop(last,end,b,c)",
            "pop(last,end,b,c)",
            Refuted,
            CallSummaryOutcome::Preconditions,
        ),
        (
            "free(root);",
            "free(root); free(root);",
            "free(root);\n        return item",
            Refuted,
            CallSummaryOutcome::NotClosed,
        ),
        (
            "let y=pop",
            "free(middle); let y=pop",
            "free(middle);",
            Refuted,
            CallSummaryOutcome::Applied,
        ),
        (
            "let y=pop",
            "let lost=first.value; let y=pop",
            ".value; let y=pop",
            Refuted,
            CallSummaryOutcome::Applied,
        ),
    ] {
        let src = CONSUME.replacen(old, new, 1);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let at = src.find(site).unwrap();
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==at && d.status()==status && matches!(d.check(),DiagnosticCheck::Resource(o) if match site {
            "free(middle);"=>matches!(o.kind(),K::PermissionAvailable{..}),
            ".value; let y=pop"=>matches!(o.kind(),K::AllocationLive{..}),
            _ if site.starts_with("free")=>matches!(o.kind(),K::ObjectAllocationLive{..}),
            _=>matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}),
        })),"{site}: {:?}",report.diagnostics());
        let main = report
            .functions()
            .values()
            .find(|f| !f.summary().call_uses.is_empty())
            .unwrap();
        let index = usize::from(outcome == CallSummaryOutcome::Preconditions);
        assert_eq!(main.summary().call_uses[index].outcome, outcome, "{site}");
        assert_ne!(main.summary().state, SummaryState::Closed);
    }
}
