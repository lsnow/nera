//! R7: opt-in, thread-local probes around real verifier work. No measurements
//! become verification inputs, proof budgets, report data or acceptance limits.
use super::{peak_rss_kib, scale};
use crate::session::CompilerSession;
use crate::source::{SourceDatabase, SourceInput};
use crate::verification::{PreviewOutcome, prepare_session_source};
use crate::verifier::{relation::audit::RelationReplayCache, summary::audit::SummaryAudit};
use crate::{SourceFile, verify_program};
use std::{cell::Cell, time::Instant};

#[derive(Clone, Copy, Default)]
struct Cost {
    calls: usize,
    ns: u128,
}

#[derive(Clone, Copy, Default)]
struct Work {
    snapshot: Cost,
    compare: Cost,
    candidate: Cost,
    call: Cost,
    proof: Cost,
    decomposition: Cost,
    dump: Cost,
}
thread_local! { static ACTIVE: Cell<Option<Work>> = const { Cell::new(None) }; }

pub(crate) struct Span {
    start: Instant,
    select: fn(&mut Work) -> &mut Cost,
}

macro_rules! spans {
    ($($name:ident),*) => {$(
        pub(crate) fn $name() -> Option<Self> {
            ACTIVE.get().map(|_| Self { start: Instant::now(), select: |w| &mut w.$name })
        }
    )*};
}
impl Span {
    spans!(
        snapshot,
        compare,
        candidate,
        call,
        proof,
        decomposition,
        dump
    );
}
impl Drop for Span {
    fn drop(&mut self) {
        let ns = self.start.elapsed().as_nanos();
        let mut work = ACTIVE.get().expect("probe outside collection");
        let cost = (self.select)(&mut work);
        cost.calls += 1;
        cost.ns += ns;
        ACTIVE.set(Some(work));
    }
}

fn measured<T>(run: impl FnOnce() -> T) -> (T, Work, u128) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.set(None);
        }
    }
    assert!(ACTIVE.get().is_none());
    let _reset = Reset;
    ACTIVE.set(Some(Work::default()));
    let start = Instant::now();
    let result = run();
    (result, ACTIVE.get().unwrap(), start.elapsed().as_nanos())
}

fn relink(case: &str) -> CompilerSession {
    let original = include_str!("../../../spec/cases/modules/relink/nodes.nera");
    let nodes = original
        .lines()
        .filter(|line| {
            case == "E"
                || (!line.trim_start().starts_with("assert ")
                    && (case == "F"
                        || (!line.contains("=&raw") && !line.contains("item.prev=null"))))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let files = [
        (
            "app",
            include_str!("../../../spec/cases/modules/relink/app.nera"),
        ),
        ("nodes", &nodes),
        (
            "forward",
            include_str!("../../../spec/cases/modules/relink/forward.nera"),
        ),
    ]
    .into_iter()
    .map(|(name, src)| SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), src)))
    .collect();
    CompilerSession::modules(
        SourceDatabase::new(files).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap()
}

fn fixture(case: &str, size: usize) -> (CompilerSession, &'static str) {
    let src = match case {
        "E" | "F" | "G" => return (relink(case), "app"),
        "split" => include_str!("../../../spec/cases/verify/auxiliary-split-apply.nera").to_owned(),
        "concat" => {
            include_str!("../../../spec/cases/verify/auxiliary-concat-call.nera").to_owned()
        }
        _ => scale::source(case, size),
    };
    (
        CompilerSession::single(SourceFile::from_text("input.nera", src), Default::default()),
        "input.nera",
    )
}

#[test]
fn resource_work_and_replay_preserve_the_canonical_report() {
    let selected = std::env::var("NERA_RESOURCE_SCALE").ok();
    let mut ran = false;
    let sizes = ["chain", "escaping"]
        .into_iter()
        .flat_map(|case| scale::SIZES.map(|n| (case, n)));
    for (case, size) in sizes.chain(["split", "concat", "E", "F", "G"].map(|case| (case, 1))) {
        let key = format!("{case}-{size}");
        if selected.as_ref().is_some_and(|s| s != &key) {
            continue;
        }
        ran = true;
        let (session, entry) = fixture(case, size);
        let mut preview = prepare_session_source(&session, entry).unwrap();
        let (_, work, verify_ns) = measured(|| preview.analyze_unit());
        let counts = preview.counts().unwrap();
        let unknown = counts.cfg.unknown + counts.postconditions.unknown + counts.proofs.unknown;
        // E includes structural checks on the producers as well as the consumers.
        assert_eq!(unknown, 0, "{key}");
        assert_eq!(
            preview.outcome(),
            if unknown == 0 {
                PreviewOutcome::Checked
            } else {
                PreviewOutcome::Unproved
            },
            "{key}"
        );
        assert_eq!(
            work.snapshot.calls, 1,
            "one shared snapshot per verification"
        );
        assert_eq!(work.dump.calls, 0, "verification must not render a summary");
        if matches!(case, "split" | "concat") {
            assert_eq!(work.proof.calls, 1, "{key}");
            // One input and two outputs, or two inputs and one output.
            assert_eq!(work.decomposition.calls, 3, "{key}");
            assert!(work.candidate.calls > 0);
        }
        let expected_calls = match case {
            "chain" => size,
            "split" => 0,
            "escaping" | "concat" => 1,
            // Generic pass plus six refinements: insert now needs both
            // outer endpoint facts before it may publish the triple.
            "E" => 14 * 7,
            "F" | "G" => 14,
            _ => unreachable!(),
        };
        assert_eq!(work.call.calls, expected_calls, "{key}");
        let report = preview.verification().unwrap();
        let resolved = preview.validated_unit().unwrap().resolve().unwrap();
        let (audit, projection, audit_ns) = measured(|| SummaryAudit::from_report(report));
        let (cache, replay, replay_ns) =
            measured(|| RelationReplayCache::new(&resolved, preview.config()).unwrap());
        assert_eq!(replay.snapshot.calls, 1);
        assert_eq!(replay.dump.calls, 0);
        assert_eq!(replay.call.calls, work.call.calls);
        assert_eq!(replay.candidate.calls, work.candidate.calls);
        assert_eq!(replay.proof.calls, work.proof.calls);
        assert_eq!(replay.decomposition.calls, work.decomposition.calls);
        let (matches, check, check_ns) = measured(|| cache.accepts_summary_audit(&audit));
        assert!(matches && check.compare.calls > 0);
        assert_eq!(check.snapshot.calls, 0);
        assert_eq!(check.dump.calls, projection.dump.calls);
        let rss = peak_rss_kib();
        // R8 caches byte counts, not verdicts. A second comparison must still
        // visit the independently verified bindings without formatting again.
        let (matches, warm, warm_ns) = measured(|| cache.accepts_summary_audit(&audit));
        assert!(matches);
        assert_eq!(warm.compare.calls, check.compare.calls);
        assert_eq!(warm.dump.calls, 0);
        assert_eq!(warm.snapshot.calls, 0);
        // A matching audit of an Unproved report is not a successful proof.
        assert!(ACTIVE.get().is_none());
        assert_eq!(
            report,
            &verify_program(&resolved, preview.config()).unwrap()
        );
        let sum = |f: fn(&crate::verifier::summary::audit::SummaryMetrics) -> usize| {
            audit.functions.iter().map(|a| f(&a.metrics)).sum::<usize>()
        };
        eprintln!(
            "resource-scale case={key} functions={} obligations={} unknown={unknown} observations={} worlds={} summary_bytes={} verify_ns={verify_ns} snapshots={} snapshot_ns={} candidates={} candidate_ns={} calls={} call_ns={} proofs={} proof_ns={} decompositions={} decomposition_ns={} audit_ns={audit_ns} dumps={} dump_ns={} replay_ns={replay_ns} check_ns={check_ns} check_dump_ns={} comparisons={} compare_ns={} warm_ns={warm_ns} warm_dumps={} peak_rss_kib={}",
            counts.functions,
            counts.total(),
            sum(|m| m.call_observations),
            sum(|m| m.instantiations),
            sum(|m| m.summary_bytes),
            work.snapshot.calls,
            work.snapshot.ns,
            work.candidate.calls,
            work.candidate.ns,
            work.call.calls,
            work.call.ns,
            work.proof.calls,
            work.proof.ns,
            work.decomposition.calls,
            work.decomposition.ns,
            projection.dump.calls,
            projection.dump.ns,
            check.dump.ns,
            check.compare.calls,
            check.compare.ns,
            warm.dump.calls,
            rss.map_or_else(|| "NA".to_owned(), |n| n.to_string())
        );
    }
    assert!(ran, "unknown NERA_RESOURCE_SCALE case: {selected:?}");
}
