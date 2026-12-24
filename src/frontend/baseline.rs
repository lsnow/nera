//! 8.6.1: observation-only, fixed-input baseline. Never used for admission.
use super::*;
use crate::{
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verifier::relation::audit::QueryOutcome,
};
use std::fmt::Write;
mod diagnostics;
mod surface;
mod transport;

const ARENA: &str = include_str!("../../spec/cases/modules/arena/arena.nera");
const FORWARD: &str = include_str!("../../spec/cases/modules/arena/forward.nera");
const APP: &str = include_str!("../../spec/cases/modules/arena/app.nera");
fn modules(files: &[(&str, &str)]) -> CompilerSession {
    let entries = files
        .iter()
        .map(|&(name, text)| {
            SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
        })
        .collect();
    CompilerSession::modules(
        SourceDatabase::new(entries).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap()
}

// Include the unassigned part (e.g. global link rounds) exactly once. Listing
// all fields in the literal forces new counters to choose an accounting rule.
fn check_balance(sample: &crate::verification::costs::Measurement) {
    use crate::verification::costs::Work;
    macro_rules! sum {
        ($($field:ident),+ $(,)?) => {
            Work { $($field: sample.unattributed.$field + sample.layers.values().map(|w| w.$field).sum::<u64>()),+ }
        };
    }
    assert_eq!(
        sample.work,
        sum!(
            cfg_attempts,
            block_visits,
            refinement_passes,
            refinement_visits,
            link_rounds,
            accepted_rounds,
            candidate_attempts,
            failed_candidates,
            candidate_errors,
            journal_queries,
            difference_queries,
            difference_unknown,
            difference_refuted,
            difference_budget,
            difference_inconsistent,
            difference_invalid,
            difference_overflow,
            difference_steps,
            completed_branches,
        )
    );
}

// 8.6.8: the uninstrumented control is a separate verification, never part
// of the work sample. Compare complete reports, not just the success bit.
fn paired(
    session: &CompilerSession,
    path: &str,
) -> (
    crate::verification::VerificationPreview,
    crate::verification::costs::Measurement,
) {
    use crate::verification::{
        TextReportMode,
        costs::{Work, measure},
        render_text,
        scale_tests::Rendering,
    };
    let control = session.verify(path).unwrap();
    let (preview, sample) = measure(|| session.verify(path).unwrap());
    assert_eq!(sample.programs, 1);
    assert!(!sample.truncated);
    check_balance(&sample);
    assert!(
        sample
            .layers
            .keys()
            .all(|(run, id)| *run == 1 && session.sources().entry(*id).is_some())
    );
    assert!(
        control == preview,
        "metering changed the verification report for {path}"
    );
    let (_, observation) = measure(|| {
        let _guard = Rendering::begin();
        assert_eq!(
            control.diagnostic_records().collect::<Vec<_>>(),
            preview.diagnostic_records().collect::<Vec<_>>()
        );
        assert_eq!(control.verification_costs(), preview.verification_costs());
        for mode in [TextReportMode::Summary, TextReportMode::Explain] {
            let text = render_text(&preview, mode);
            assert!(
                text == render_text(&control, mode),
                "non-deterministic {mode:?} for {path}"
            );
            assert_eq!(
                text.contains("suggestion[unchecked/"),
                !preview.is_checked() && mode == TextReportMode::Explain
            );
        }
    });
    assert_eq!(
        (observation.programs, observation.work),
        (0, Work::default())
    );
    assert!(observation.layers.is_empty() && !observation.truncated);
    check_balance(&observation);
    assert!(control == preview);
    if let Some(counts) = preview.counts() {
        let layers = preview.verification_costs().unwrap();
        assert_eq!(
            layers.values().map(|l| l.retained.total()).sum::<usize>(),
            counts.total()
        );
        assert_eq!(
            layers
                .values()
                .map(|l| l.retained.cfg.unknown)
                .sum::<usize>(),
            counts.cfg.unknown
        );
        assert_eq!(
            layers
                .values()
                .map(|l| l.retained.cfg.refuted)
                .sum::<usize>(),
            counts.cfg.refuted
        );
    } else {
        assert!(preview.verification_costs().is_none());
    }
    (preview, sample)
}

fn measure(
    out: &mut String,
    work: &mut String,
    label: &str,
    session: CompilerSession,
    expected: u64,
) {
    let entry = session.entry_source();
    let path = entry.as_deref().unwrap_or("input.nera");
    let analysis = session.analyze(path).unwrap();
    let hir = analysis.frontend().hir().unwrap();
    let written = analysis.source_costs().unwrap();
    let (preview, sample) = paired(&session, path);
    eprintln!("{label} {:?} {:?}", sample.work, sample.elapsed);
    let layers = preview.verification_costs().unwrap();
    assert_eq!(layers.len(), written.len());
    assert!(preview.is_checked(), "{label}: {:?}", preview.diagnostics());
    let report = preview.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let unit = preview.validated_unit().unwrap().resolve().unwrap();
    assert_eq!(
        crate::interpret(unit.runtime()).unwrap().values(),
        [crate::VirRuntimeValue::U64(expected)],
        "{label}"
    );
    let mut total = 0;
    for file in session.sources().entries() {
        let module = entry.as_ref().map(|_| file.logical_name());
        let syntax = surface::row(written[file.logical_name()], hir, module);
        let mut cfg = 0;
        let mut post = 0;
        let mut proofs = 0;
        let mut queries = 0;
        let mut not_proven = 0;
        let mut attempts = 0;
        let mut rejected = 0;
        let mut functions = 0;
        for f in unit.runtime().functions {
            if module.is_some_and(|m| f.name.rsplit_once("::").map(|(name, _)| name) != Some(m)) {
                continue;
            }
            let body = &report.functions()[&f.id];
            functions += 1;
            cfg += body.cfg().obligations().len();
            post += body.postconditions().len();
            proofs += body.proofs().len();
            for attempt in body.cfg().loop_candidate_attempts() {
                attempts += 1;
                rejected += attempt.rejected.len();
            }
            for q in body.cfg().relation_queries() {
                queries += 1;
                not_proven += usize::from(q.query.outcome != QueryOutcome::Proven);
            }
        }
        assert!(functions > 0, "{label} {module:?}");
        let name = file.logical_name();
        let row = &layers[&session.sources().id(name)];
        let f = &row.retained;
        assert_eq!(
            (f.functions, f.cfg.total(), f.post.total(), f.proof.total()),
            (functions, cfg, post, proofs)
        );
        assert_eq!(
            (
                f.cfg_queries.total(),
                f.cfg_queries.total() - f.cfg_queries.proven,
                f.attempts,
                f.rejected_obligations
            ),
            (queries, not_proven, attempts, rejected)
        );
        let w = sample.layers[&(1, session.sources().id(name).unwrap())];
        let t = row.typed;
        let s = written[name];
        let count = s.requires + s.ensures + s.frames;
        assert_eq!(s.contracts(), count);
        assert_eq!(
            s.density(),
            Some(100.0 * count as f64 / s.statements as f64)
        );
        assert_eq!(f.trust_entries, 0);
        eprintln!(
            "layer {label}/{} contracts={count} density={:.1} lifetime={} visits={} journal={} difference={}",
            module.unwrap_or("local"),
            s.density().unwrap(),
            s.lifetimes,
            w.block_visits,
            w.journal_queries,
            w.difference_queries
        );
        writeln!(
            work,
            "{label}/{} {} {} {} {} | {} {} {} {} {} {} | {} {} {} {}",
            module.unwrap_or("local"),
            s.code_lines,
            s.annotation_lines,
            s.folds,
            s.unfolds,
            t.inferred_type,
            t.inferred_loop,
            t.pure_requires,
            t.pure_ensures,
            t.predicate_inputs,
            t.predicate_outputs,
            f.block_visits,
            w.block_visits,
            w.journal_queries,
            w.difference_queries
        )
        .unwrap();
        total += cfg + post + proofs;
        writeln!(
            out,
            "{label}/{} {syntax} | {cfg} {post} {proofs} {queries} {not_proven} {attempts} {rejected}",
            module.unwrap_or("local")
        )
        .unwrap();
    }
    assert_eq!(total, preview.counts().unwrap().total());
}

#[test]
fn fixed_source_and_verification_costs() {
    let mut out = String::from(
        "case/module fn stmt assert req ens frame inv pred witness action lemma using lifetime pred_use assertion | cfg post proof queries nonproven loop_attempts rejected\n",
    );
    let mut work = String::from(
        "case/module code annotations folds unfolds | type_auto loop_auto pure_req pure_ens pred_in pred_out | final_visits visits journal difference\n",
    );
    macro_rules! local {
        ($name:literal, $expected:literal) => {{
            let text = include_str!(concat!("../../spec/cases/verify/", $name, ".nera"));
            measure(
                &mut out,
                &mut work,
                $name,
                CompilerSession::single(
                    SourceFile::from_text(concat!($name, ".nera"), text),
                    Default::default(),
                ),
                $expected,
            );
        }};
    }
    local!("spec-arena-local", 49);
    local!("contract-arena", 49);
    local!("loop-arena-initialize", 58);
    // The same paired input as tests/loop_arena.rs, not an edit to the
    // canonical example. Both variants must independently verify.
    let original = include_str!("../../spec/cases/verify/loop-arena-initialize.nera");
    let inferred = original
        .lines()
        .filter(|line| !line.trim_start().starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(original.trim(), inferred.trim());
    measure(
        &mut out,
        &mut work,
        "loop-inferred",
        CompilerSession::single(
            SourceFile::from_text("loop-arena-initialize.nera", inferred),
            Default::default(),
        ),
        58,
    );
    local!("predicate-arena-reserve", 42);
    local!("auxiliary-concat-call", 42);
    local!("node-window", 42);
    measure(
        &mut out,
        &mut work,
        "relink",
        modules(&[
            (
                "nodes",
                include_str!("../../spec/cases/modules/relink/nodes.nera"),
            ),
            (
                "forward",
                include_str!("../../spec/cases/modules/relink/forward.nera"),
            ),
            (
                "app",
                include_str!("../../spec/cases/modules/relink/app.nera"),
            ),
        ]),
        42,
    );
    measure(
        &mut out,
        &mut work,
        "arena",
        modules(&[("arena", ARENA), ("forward", FORWARD), ("app", APP)]),
        49,
    );
    eprintln!("{out}{work}");
    assert_eq!(work, include_str!("baseline/work.txt"));
    assert_eq!(out, include_str!("baseline/costs.txt"));
}
