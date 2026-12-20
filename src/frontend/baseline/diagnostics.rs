//! Link failures back to actual verifier records, not English message text.
use super::*;
use crate::{
    ResourceObligationKind as K, VerifierDiagnosticKind as D, verification::PreviewOutcome,
};

type Probe = (&'static str, &'static str, &'static str, fn(K) -> bool);

#[test]
fn failure_sites_and_available_evidence() {
    let probes: [Probe; 3] = [
        (
            "count",
            "allocate(&mut *arena,6usize)",
            "allocate(&mut *arena,7usize)",
            |k| matches!(k, K::CallContractPrecondition { .. }),
        ),
        (
            "live_reset",
            "remaining[0]=7;",
            "clear(&mut *arena); remaining[0]=7;",
            |k| {
                matches!(
                    k,
                    K::PermissionAvailable { .. }
                        | K::PredicateInterfaceValid { .. }
                        | K::PredicateCarrierMovable { .. }
                )
            },
        ),
        (
            "live_free",
            "let total=client(&mut *arena,1usize,3usize);",
            "let view=allocate(&mut *arena,6usize); release(arena); let total=view[0];",
            |k| {
                matches!(
                    k,
                    K::PermissionAvailable { .. }
                        | K::PredicateInterfaceValid { .. }
                        | K::PredicateCarrierMovable { .. }
                )
            },
        ),
    ];
    for (label, from, to, target) in probes {
        let app = APP.replacen(from, to, 1);
        assert_ne!(app, APP);
        let session = modules(&[("arena", ARENA), ("forward", FORWARD), ("app", &app)]);
        let (preview, sample) = paired(&session, "app");
        assert!(sample.work.block_visits > 0);
        assert_eq!(preview.outcome(), PreviewOutcome::Unproved);
        let report = preview.verification().unwrap();
        let source = session.sources().id("app").unwrap();
        let layers = preview.verification_costs().unwrap();
        assert_eq!(layers.len(), 3);
        let app_cost = &layers[&Some(source)].retained;
        assert!(app_cost.cfg.refuted > 0);
        assert!(
            layers
                .iter()
                .filter(|(id, _)| **id != Some(source))
                .all(|(_, l)| l.retained.cfg.refuted == 0 && l.retained.cfg.unknown == 0)
        );
        eprintln!(
            "failure {label} total={} app={:?} work={:?} elapsed={:?}",
            preview.counts().unwrap().total(),
            app_cost.cfg,
            sample.work,
            sample.elapsed
        );
        let start = APP.find(from).unwrap();
        let mut hits = 0;
        let mut related_loan = false;
        for body in report.functions().values() {
            for c in body.cfg().obligations().iter().filter(|c| {
                !c.obligation().is_proven()
                    && target(c.obligation().kind())
                    && c.finding().source() == source
            }) {
                let kind = match c.obligation().status() {
                    crate::ObligationStatus::Unknown => D::MissingFact,
                    crate::ObligationStatus::Refuted => D::RefutedObligation,
                    _ => unreachable!(),
                };
                let diag = report
                    .diagnostics()
                    .iter()
                    .find(|d| d.finding() == c.finding() && d.kind() == kind && matches!(d.check(),crate::verification::DiagnosticCheck::Resource(o) if **o==c.obligation()))
                    .unwrap();
                let span = diag.source_span();
                assert_eq!(span, c.finding().source_span());
                let snippet = &app[span.start()..span.end()];
                assert!(!snippet.is_empty());
                eprintln!(
                    "{label} {kind:?} {snippet:?} queries={} provenance={} help={:?}",
                    diag.relation_queries().len(),
                    diag.provenance_notes().len(),
                    diag.suggestion()
                );
                // A later cascading failure (e.g. at release) is insufficient.
                if span.start() >= start
                    && span.end() <= start + to.len()
                    && kind == D::RefutedObligation
                {
                    hits += 1;
                    use crate::verification::AdviceTarget;
                    assert_eq!(
                        diag.advice().target,
                        if label == "count" {
                            AdviceTarget::Caller
                        } else {
                            AdviceTarget::Resource
                        }
                    );
                    let index = report
                        .diagnostics()
                        .iter()
                        .position(|item| std::ptr::eq(item, diag))
                        .unwrap();
                    if let Some(context) = preview.resource_context(index) {
                        use crate::verification::facts::{FactChange, FactKey, ResourceRelation};
                        for s in context.sites {
                            if let ResourceRelation::SameAllocationLoan {
                                loan,
                                activity: crate::LoanActivity::Active,
                                ..
                            } = s.relation
                            {
                                let trace = preview
                                    .fact_trace(diag.function(), FactKey::Loan(loan))
                                    .unwrap();
                                related_loan |= trace.events.iter().any(|e| {
                                    e.change == FactChange::Established
                                        && e.position.is_some_and(|pos| {
                                            pos.source == source && pos.span.start() < span.start()
                                        })
                                });
                            }
                        }
                    }
                }
            }
        }
        assert!(hits > 0, "{label}");
        assert_eq!(related_loan, label != "count", "{label}");
    }
}

#[test]
fn exhausted_budget_has_no_success_or_obligation_counts() {
    let config = crate::CfgAnalysisConfig {
        max_block_visits: 0,
        ..Default::default()
    };
    let session = CompilerSession::single(
        SourceFile::from_text("sample.nera", "fn main()->u64 { return 42; }"),
        config,
    );
    let (preview, sample) = paired(&session, "input.nera");
    assert!(sample.work.cfg_attempts > 0);
    assert!(preview.verification_costs().is_none());
    eprintln!(
        "budget {:?} {:?} work={:?} elapsed={:?}",
        preview.outcome(),
        preview.failure(),
        sample.work,
        sample.elapsed
    );
    assert_eq!(preview.outcome(), PreviewOutcome::BudgetAborted);
    assert!(preview.is_resolved());
    assert!(preview.failure().is_some());
    assert!(preview.counts().is_none());
}
