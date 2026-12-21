use super::*;
use nera::verifier::summary::Knowledge;

#[test]
fn predecessor_equality_keeps_all_three_worlds_without_integer_address_guards() {
    let renamed = STEP
        .replace("prev", "back")
        .replace("next", "link")
        .replace("Node", "Record")
        .replace("Segment", "Route")
        .replace(
            "value:u64, back:ptr<Record>, link:ptr<Record>",
            "link:ptr<Record>, value:u64, back:ptr<Record>",
        );
    for src in [STEP, renamed.as_str()] {
        let v = preview(src);
        assert!(v.is_checked(), "{:?}", v.outcome());
        assert_eq!(run(v.validated_unit().unwrap()), 42);
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        let step = report
            .functions()
            .values()
            .find(|f| f.summary().call_uses.is_empty())
            .unwrap();
        assert_eq!(step.cfg().returns().len(), 3);
        assert_eq!(step.summary().state, SummaryState::Closed);
        let Knowledge::Known(alts) = &step.summary().normal_returns else {
            panic!()
        };
        assert!(alts.iter().all(|a| a.guard.is_empty()));
        let mut indices = alts
            .iter()
            .flat_map(|a| a.worlds.iter().map(|w| w.return_evidence))
            .collect::<Vec<_>>();
        indices.sort_unstable();
        assert_eq!(indices, [0, 1, 2]);
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "check_step" && c.outcome == CallSummaryOutcome::Applied)
        );
    }
}
#[test]
fn opening_proves_only_the_current_predecessor_not_an_access_right() {
    let eq = "assert view.prev==address;";
    for (from, to, site, status) in [
        (
            eq,
            "assert view.next==address;",
            "assert view.next==address;",
            Unknown,
        ),
        (
            eq,
            "assert view.prev==before;",
            "assert view.prev==before;",
            Unknown,
        ),
        (
            eq,
            "assert view.prev!=address;",
            "assert view.prev!=address;",
            Refuted,
        ),
        (
            "view.prev=saved;",
            "",
            "assert address==view.prev;",
            Refuted,
        ),
        (
            "unfold Segment(view,end,root,last);",
            "assert view.prev==address; unfold Segment(view,end,root,last);",
            eq,
            Unknown,
        ),
        (
            eq,
            "assert view.prev==address; let backwards=&mut *saved; backwards.value=42;",
            "&mut *saved",
            Refuted,
        ),
        (
            "let view=&mut *next;",
            "let view=&mut *next; free(root);",
            "free(root);",
            Refuted,
        ),
    ] {
        let src = STEP.replace(from, to);
        let v = preview(&src);
        assert!(!v.is_checked());
        let report = v.verification().unwrap();
        let at = src.find(site).unwrap();
        assert!(
            report.diagnostics().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == at
                    && d.status() == status
                    && match site {
                        "&mut *saved" => matches!(o.kind(), K::LoanCompatible { .. }),
                        "free(root);" => matches!(o.kind(), K::PermissionCanFree { .. }),
                        _ => matches!(o.kind(), K::CheckTrue { .. }),
                    }
            }),
            "{site}"
        );
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "check_step" && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}
