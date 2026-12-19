use super::*;
use DiagnosticReason as R;
use ObligationStatus::{Refuted, Unknown};

mod advice;

fn preview(text: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("diag.nera", text),
        Default::default(),
    )
}

#[test]
fn same_check_different_status_and_no_extra_obligations() {
    for (text, status) in [
        (
            "fn main()->u64 { let a=[42]; let i=2usize; return a[i]; }",
            Refuted,
        ),
        ("fn get(i:usize)->u64 { let a=[42]; return a[i]; }", Unknown),
    ] {
        let p = preview(text);
        let before = p.clone();
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
        let records = p.diagnostic_records().collect::<Vec<_>>();
        assert_eq!(records.len(), p.diagnostics().unwrap().len());
        assert!(
            records
                .iter()
                .any(|r| r.reason == R::Bounds && r.status == Some(status))
        );
        for record in &records {
            let DiagnosticEvidence::Check(d) = record.evidence else {
                panic!()
            };
            assert_eq!(record.stage, PreviewStage::Verification);
            assert_eq!(record.source, Some(d.finding().source()));
            assert_eq!(record.span, Some(d.source_span()));
            assert_eq!(record.status, Some(d.status()));
            if let DiagnosticCheck::Resource(o) = d.check() {
                assert_eq!(o.status(), d.status());
            }
            assert_eq!(
                d.signals()
                    .filter(|s| matches!(s, DiagnosticSignal::Query(_)))
                    .count(),
                d.relation_queries().len()
            );
        }
        let explanation = render_text(&p, TextReportMode::Explain);
        assert!(explanation.contains(&format!(
            "stage=Verification status={status:?} reason=Bounds"
        )));
        assert_eq!(records, p.diagnostic_records().collect::<Vec<_>>());
        assert_eq!(p, before);
    }
}

#[test]
fn contract_checks_retain_their_own_kind() {
    for (text, expected) in [
        (
            "fn main(x:u64)->u64 requires x == 1; {return x;}",
            R::EntryRequirement,
        ),
        (
            "fn main()->u64 { let mut n=1; update(&mut n); return n;} fn update(p:&mut u64) writes (); {*p=7; return;}",
            R::Frame,
        ),
        (
            "fn main()->u64 ensures result==0; {return 1;}",
            R::Postcondition,
        ),
        (
            "fn main()->u64 {return f(7);} fn f(x:u64)->u64 requires x<=6; {return x;}",
            R::Precondition,
        ),
    ] {
        let p = preview(text);
        let r = p
            .diagnostic_records()
            .find(|r| r.reason == expected)
            .unwrap_or_else(|| panic!("{text}: {:?}", p.diagnostics()));
        assert_eq!(r.outcome, PreviewOutcome::Unproved);
        let DiagnosticEvidence::Check(d) = r.evidence else {
            panic!()
        };
        match d.check() {
            DiagnosticCheck::Frame { write: true, .. } => assert_eq!(expected, R::Frame),
            DiagnosticCheck::Postcondition(_) => assert_eq!(expected, R::Postcondition),
            DiagnosticCheck::EntryRequirement(_) => assert_eq!(expected, R::EntryRequirement),
            DiagnosticCheck::Resource(o) => assert!(matches!(
                o.kind(),
                crate::ResourceObligationKind::CallContractPrecondition { .. }
            )),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn failed_pipeline_has_no_fabricated_check_or_source_position() {
    for (text, reason) in [
        ("fn main( {", R::InvalidInput),
        ("fn 名字()->u64 { return 42; }", R::UnsupportedCapability),
    ] {
        let p = preview(text);
        let first = p.diagnostic_records().next().unwrap();
        assert_eq!(first.reason, reason);
        assert_eq!(first.stage, PreviewStage::Frontend);
        assert_eq!(first.status, None);
        assert_eq!(first.source, Some(p.source_input().unwrap().source_id()));
        assert_eq!(
            first.span,
            p.frontend_issues()[0].diagnostic().primary_span()
        );
    }
    let inconsistent = preview("fn main()->u64 requires false; {return 0;}");
    assert_eq!(
        inconsistent.failure().unwrap().reason(),
        R::ContractInstantiation
    );
    assert!(matches!(
        inconsistent.diagnostic_records().next(),
        Some(DiagnosticRecord {
            status: None,
            evidence: DiagnosticEvidence::Pipeline(_),
            ..
        })
    ));
    let p = verify_source(
        &SourceFile::from_text("budget.nera", "fn main()->u64 {return 1;}"),
        CfgAnalysisConfig {
            max_block_visits: 0,
            ..Default::default()
        },
    );
    let record = p.diagnostic_records().next().unwrap();
    assert_eq!(record.outcome, PreviewOutcome::BudgetAborted);
    assert_eq!(record.reason, R::BudgetExhausted);
    assert_eq!(
        (record.source, record.span, record.status),
        (None, None, None)
    );
    assert!(p.precision_signals().is_none());
    assert_eq!(
        PreviewFailure::Verification(VerificationError::InvalidFinding).reason(),
        R::Unknown
    );
}

#[test]
fn loss_of_authority_is_not_evidence_of_a_prior_move() {
    use crate::{ResourceFailure as F, verifier::PredicateError as P};
    for (failure, expected) in [
        (F::PayloadMoved, R::ResourceConsumed),
        (F::PayloadUnknown, R::MissingFact),
        (F::PayloadOwnership, R::ResourceAuthority),
        (F::Predicate(P::MissingAuthority), R::ResourceAuthority),
        (F::Predicate(P::Borrowed), R::Borrow),
        (F::Predicate(P::Budget), R::BudgetExhausted),
        (F::Predicate(P::CallNotClosed), R::SummaryUnavailable),
    ] {
        assert_eq!(reason::specific(failure), Some(expected));
    }
}

#[test]
fn observations_do_not_reclassify_a_verdict() {
    use DiagnosticSignal as S;
    assert_eq!(
        S::Query(QueryOutcome::BudgetExhausted).related_reason(),
        Some(R::BudgetExhausted)
    );
    assert_eq!(
        S::Query(QueryOutcome::UnsupportedTheory).related_reason(),
        Some(R::UnsupportedTheory)
    );
    assert_eq!(
        S::PrecisionLoss(RelationPrecisionLoss::Widening).related_reason(),
        Some(R::PrecisionLoss)
    );
    assert_eq!(S::SourcesTruncated.related_reason(), None);
    assert_eq!(S::Query(QueryOutcome::Proven).related_reason(), None);
    let mut config = CfgAnalysisConfig::default();
    config.summary_limits.max_iterations = 0;
    let p = verify_source(
        &SourceFile::from_text(
            "rec.nera",
            "fn main()->u64 { return f(0); } fn f(n:u64)->u64 { if n==3 { return 42; } return f(n+1); }",
        ),
        config,
    );
    assert!(p.is_checked());
    assert!(
        p.precision_signals()
            .unwrap()
            .any(|(_, s)| matches!(s, S::Summary(_)))
    );
    assert_eq!(p.diagnostic_records().count(), 0);
}
