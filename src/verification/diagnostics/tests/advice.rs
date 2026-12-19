use super::*;
use crate::{VerifierFindingSite, VirExecutionErrorKind, VirTracePoint, interpret};
use AdviceTarget as T;

#[test]
fn static_conflict_and_executed_counterexample_are_separate() {
    let p = preview("fn main()->u64 { let a=[42]; let i=2usize; return a[i]; }");
    let before = p.clone();
    let (text, m) = costs::measure(|| render_text(&p, TextReportMode::Explain));
    assert_eq!(m.programs, 0);
    assert_eq!(p, before);
    assert!(text.contains("suggestion[unchecked/Local]: ensure index < length"));
    assert!(text.contains("static conflict (not an execution): required [2, 2] < [1, 1]"));
    assert!(!render_text(&p, TextReportMode::Summary).contains("suggestion["));
    let d = p
        .diagnostics()
        .unwrap()
        .iter()
        .find(|d| d.bound_conflict().is_some())
        .unwrap();
    assert_eq!(d.status(), Refuted);
    let fault = interpret(p.validated_unit().unwrap().resolve().unwrap().runtime()).unwrap_err();
    assert_eq!(
        fault.kind(),
        &VirExecutionErrorKind::IndexOutOfBounds {
            index: 2,
            length: 1
        }
    );
    assert_eq!(fault.source_span(), d.source_span());
    let site = fault.trace().last().unwrap();
    let VirTracePoint::Instruction(ordinal) = site.point else {
        panic!()
    };
    assert_eq!(
        d.finding().site(),
        VerifierFindingSite::Runtime(VirLocation::Instruction {
            function: site.function,
            block: site.block,
            ordinal
        })
    );
    assert!(!p.is_checked());
}
#[test]
fn unknown_bounds_need_a_local_fact_not_a_guessed_input() {
    let p = preview("fn get(i:usize)->u64 { let a=[42]; return a[i]; }");
    let d = p
        .diagnostics()
        .unwrap()
        .iter()
        .find(|d| d.reason() == R::Bounds)
        .unwrap();
    assert_eq!(d.status(), Unknown);
    assert_eq!(d.advice().target, T::Local);
    assert!(d.bound_conflict().is_none());
    assert!(!render_text(&p, TextReportMode::Explain).contains("static conflict"));
    assert!(
        preview("fn get(i:usize)->u64 { let a=[42]; if i<1usize {return a[i];} return 0; }")
            .is_checked()
    );
}
#[test]
fn repairs_keep_the_contract_frame_and_assertion() {
    for (src, reason, target, bad, good) in [
        (
            "fn main()->u64 {return f(7);} fn f(x:u64)->u64 requires x<=6; {return x;}",
            R::Precondition,
            T::Caller,
            "f(7)",
            "f(6)",
        ),
        (
            "fn main()->u64 ensures result==0; {return 1;}",
            R::Postcondition,
            T::Implementation,
            "return 1",
            "return 0",
        ),
        (
            "fn main()->u64 { let mut n=1; update(&mut n); return n;} fn update(p:&mut u64) writes (); {*p=7; return;}",
            R::Frame,
            T::Implementation,
            "*p=7;",
            "",
        ),
        (
            "fn main()->u64 {let x=1; assert x==2; return x;}",
            R::RefutedCondition,
            T::Local,
            "x=1;",
            "x=2;",
        ),
    ] {
        let p = preview(src);
        let d = p
            .diagnostics()
            .unwrap()
            .iter()
            .find(|d| d.reason() == reason)
            .unwrap();
        assert_eq!(d.advice().target, target);
        assert!(!d.suggestion().unwrap_or_default().contains("weaken"));
        assert!(d.bound_conflict().is_none());
        assert!(preview(&src.replace(bad, good)).is_checked());
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    }
}
#[test]
fn aborted_analysis_is_not_a_callers_missing_precondition() {
    let p = verify_source(
        &SourceFile::from_text("abort.nera", "fn main()->u64 {return 0;}"),
        CfgAnalysisConfig {
            max_block_visits: 0,
            ..Default::default()
        },
    );
    assert_eq!(p.outcome(), PreviewOutcome::BudgetAborted);
    let t = render_text(&p, TextReportMode::Explain);
    assert!(t.contains("suggestion[unchecked/Analysis]: inspect the reported limit"));
    assert!(p.counts().is_none());
    for reason in [
        R::UnsupportedTheory,
        R::PrecisionLoss,
        R::BudgetExhausted,
        R::UnsupportedCapability,
    ] {
        assert_eq!(reason.advice().target, T::Analysis);
        assert!(!reason.advice().unchecked.contains("requires"));
    }
    assert_ne!(R::ResourceConsumed.advice(), R::ResourceAuthority.advice());
    assert_eq!(R::SummaryUnavailable.advice().target, T::Implementation);
}

const SRC: &str = include_str!("../../../../spec/cases/verify/loop-arena-initialize.nera");
const CLAUSE: &str = "invariant initialized(p, 1usize..i);";
#[test]
fn only_an_exact_already_verified_local_insertion_is_checked() {
    let offset = SRC.find(CLAUSE).unwrap();
    let original = preview(&SRC.replace(CLAUSE, ""));
    let good = preview(SRC);
    let i = original
        .diagnostics()
        .unwrap()
        .iter()
        .position(|d| d.reason() == R::Initialization)
        .unwrap();
    let (edit, m) = costs::measure(|| original.checked_invariant_insertion(i, offset, &good));
    assert_eq!(m.programs, 0);
    assert_eq!(edit.unwrap().inserted, CLAUSE);
    assert_eq!(original.outcome(), PreviewOutcome::Unproved);
    assert!(
        original
            .checked_invariant_insertion(i, usize::MAX, &good)
            .is_none()
    );
    assert!(
        original
            .checked_invariant_insertion(usize::MAX, offset, &good)
            .is_none()
    );
    let other = verify_source(
        good.source().unwrap(),
        CfgAnalysisConfig {
            max_loop_candidates: 0,
            ..Default::default()
        },
    );
    assert!(other.is_checked());
    let unrelated = preview(&SRC.replace("p[i] = 42;", "p[i] = 41;"));
    assert!(unrelated.is_checked());
    let two = preview(&SRC.replace(CLAUSE, &format!("{CLAUSE} invariant i <= end;")));
    assert!(two.is_checked());
    for alt in [&original, &other, &unrelated, &two] {
        assert!(
            original
                .checked_invariant_insertion(i, offset, alt)
                .is_none()
        );
    }
}
#[test]
fn invariant_is_not_a_repair_for_a_real_hole() {
    let damaged = SRC.replace("p[i] = 42;", "if i != 2usize {p[i] = 42;}");
    let original = preview(&damaged.replace(CLAUSE, ""));
    let revised = preview(&damaged);
    assert_eq!(revised.outcome(), PreviewOutcome::Unproved);
    assert!(
        revised
            .diagnostics()
            .unwrap()
            .iter()
            .any(|d| d.advice().target == T::Loop && d.advice().unchecked.contains("back edge"))
    );
    assert!(
        original
            .checked_invariant_insertion(0, SRC.find(CLAUSE).unwrap(), &revised)
            .is_none()
    );
}
