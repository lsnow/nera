use super::*;
#[test]
fn source_lines_count_mixed_lines_once() {
    let s = SourceFile::from_text(
        "a.nera",
        "// requires\nfn main()->u64\nrequires\n// comment\n true; ensures true;\n{assert true;return 0;}\n",
    );
    let cost = SourceCost::parse(&s, false).unwrap();
    assert_eq!(
        (
            cost.code_lines,
            cost.annotation_lines,
            cost.contracts(),
            cost.statements
        ),
        (4, 2, 2, 2)
    );
    assert_eq!(cost.density(), Some(100.0));
    assert_eq!(SourceCost::default().density(), None);
    assert!(SourceCost::parse(&SourceFile::from_text("broken", "fn main("), false).is_none());
}

#[test]
fn independent_source_uses_the_selected_snapshot_not_local_source_zero() {
    use crate::source::{SourceDatabase, SourceInput};
    let db = SourceDatabase::new(vec![
        SourceInput::new("a", SourceFile::from_text("a", "!")),
        SourceInput::new(
            "b",
            SourceFile::from_text("b", "fn main()->u64 { return 42; }"),
        ),
    ])
    .unwrap();
    let session = CompilerSession::new(db, Default::default()).unwrap();
    assert!(session.analyze("a").unwrap().source_costs().is_none());
    let analysis = session.analyze("b").unwrap();
    let costs = analysis.source_costs().unwrap();
    assert_eq!(costs.len(), 1);
    assert_eq!(costs["b"].statements, 1);
    let p = session.verify("b").unwrap();
    let (text, sample) = measure(|| render_text(&p, TextReportMode::Explain));
    assert!(text.contains("path=Some(\"b\")"));
    assert_eq!(sample.work, Work::default());
    assert!(!render_text(&p, TextReportMode::Summary).contains("retained costs"));
}
#[test]
fn generics_are_written_once_and_reports_do_not_repeat_verification() {
    let s = CompilerSession::single(
        SourceFile::from_text(
            "g.nera",
            "fn main()->u64{let t=id<bool>(true);assert t;return id<u64>(42);} fn id<T>(x:T)->T{return x;}",
        ),
        Default::default(),
    );
    let analysis = s.analyze("input.nera").unwrap();
    let p = s.verify("input.nera").unwrap();
    assert!(p.is_checked());
    let ((src, rows), m) = measure(|| {
        (
            analysis.source_costs().unwrap(),
            p.verification_costs().unwrap(),
        )
    });
    assert_eq!(m.work, Work::default());
    assert_eq!(m.programs, 0);
    assert_eq!(src["input.nera"].functions, 2);
    let cost = &rows.values().next().unwrap().retained;
    assert_eq!(cost.functions, 3);
    assert_eq!(cost.total(), p.counts().unwrap().total());
}

#[test]
fn absent_report_and_completed_failure_are_not_zero_cost_successes() {
    let s = SourceFile::from_text("a.nera", "fn main()->u64 {assert false;return 0;}");
    let (p, m) = measure(|| {
        verify_source(
            &s,
            CfgAnalysisConfig {
                max_block_visits: 0,
                ..Default::default()
            },
        )
    });
    assert_eq!(p.outcome(), PreviewOutcome::BudgetAborted);
    assert!(p.verification_costs().is_none());
    assert!(m.work.cfg_attempts > 0);
    assert_eq!(m.work.block_visits, 0);
    let p = verify_source(&s, Default::default());
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    let rows = p.verification_costs().unwrap();
    let c = &rows.values().next().unwrap().retained;
    assert!(c.cfg.refuted > 0);
    assert_eq!(c.total(), p.counts().unwrap().total());
}

#[test]
fn candidates_charge_work_but_do_not_create_final_obligations() {
    let src = SourceFile::from_text(
        "a.nera",
        "fn main()->u64 {let p=alloc<[u64;4]>(1); let mut i=0usize;
        while i<4usize {if i!=2usize {p[i]=42;} i=i+1usize;}
        assert i==4usize; if i!=4usize {free(p); return 99;} free(p); return 42;}",
    );
    let config = CfgAnalysisConfig {
        max_loop_partition_cuts: 0,
        ..Default::default()
    };
    let (p, m) = measure(|| verify_source(&src, config));
    assert!(p.is_checked());
    assert_eq!(p, verify_source(&src, config));
    let rows = p.verification_costs().unwrap();
    let row = rows.values().next().unwrap();
    let c = &row.retained;
    assert!(row.typed.inferred_loop > 0 && c.rejected_obligations > 0);
    assert_eq!(c.total(), p.counts().unwrap().total());
    assert_eq!(c.cfg.refuted + c.cfg.unknown, 0);
    assert!(m.work.failed_candidates >= 1 && m.work.candidate_attempts > m.work.failed_candidates);
    assert!(
        m.work.block_visits > c.block_visits
            && m.work.journal_queries > c.cfg_queries.total() as u64
    );
    assert!(m.work.difference_queries > 0);
    eprintln!("elimination {m:?} {row:?}");
    let (limited, budget) = measure(|| {
        verify_source(
            &src,
            CfgAnalysisConfig {
                max_loop_candidate_block_visits: 1,
                ..config
            },
        )
    });
    assert!(budget.work.candidate_errors > 0);
    assert!(!limited.is_checked());
}

#[test]
fn solve_calls_are_counted_even_on_early_budget_exit_and_across_nested_scopes() {
    use crate::verifier::relation::{RelationComparison, RelationTerm, difference::*};
    let solve = || {
        solve_difference(
            &[DifferencePremise::Interval {
                value: crate::VirValueId::new(0),
                interval: crate::U64Interval::exact(1),
            }],
            DifferenceGoal {
                left: RelationTerm::Constant(0),
                right: RelationTerm::Constant(1),
                comparison: RelationComparison::LessThan,
            },
            DifferenceLimits {
                max_constraints: 0,
                ..Default::default()
            },
        )
    };
    let (inner, outer) = measure(|| {
        let (e, inner) = measure(solve);
        assert_eq!(e.stop, DifferenceStop::Budget);
        let _ = std::thread::spawn(solve).join().unwrap();
        solve();
        inner
    });
    assert_eq!(inner.work.difference_queries, 1);
    assert_eq!(outer.work.difference_queries, 2);
    assert_eq!(outer.work.difference_budget, 2);
    // Clock granularity may give zero for an early exit. Never impose a
    // performance threshold, or count the inner solve twice in the parent.
    assert!(inner.difference_elapsed <= inner.elapsed);
    assert!(inner.difference_elapsed <= outer.difference_elapsed);
    assert!(outer.difference_elapsed <= outer.elapsed);
    let (evidence, sample) = measure(solve);
    assert_eq!(evidence, solve());
    assert_eq!(sample.work, inner.work);
    assert!(measure(|| ()).1.difference_elapsed.is_zero());
    assert_eq!(outer.work, outer.unattributed);
    let _ = std::panic::catch_unwind(|| measure(|| panic!("test scope cleanup")));
    assert_eq!(measure(|| ()).1.work, Work::default());
}
