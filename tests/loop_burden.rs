//! 8.6.6: same executable and public preconditions, different local proofs.
use nera::{
    CfgAnalysisConfig, ResourceObligationKind as K, SourceFile, VirRuntimeValue, interpret,
    verification::{
        PreviewOutcome, VerificationPreview,
        costs::{SourceCost, measure},
        verify_source,
    },
};
#[path = "support/loop_burden.rs"]
mod fixture;
#[path = "support/runtime_origins.rs"]
mod runtime_origins;
use fixture::{BASE, variants};

fn target(p: &VerificationPreview, src: &str, read: &str, proven: bool) -> bool {
    let start = src.find(read).unwrap();
    p.verification()
        .unwrap()
        .functions()
        .values()
        .flat_map(|f| f.cfg().obligations())
        .any(|c| {
            let span = c.finding().source_span();
            span.start() < start + read.len()
                && start < span.end()
                && c.obligation().is_proven() == proven
                && matches!(
                    c.obligation().kind(),
                    K::MemoryInitialized { .. } | K::ObjectValueBytesInitialized { .. }
                )
        })
}
#[test]
fn explicit_local_prefix_and_inference_prove_the_same_read() {
    let mut runtime = None;
    for (i, src) in variants().into_iter().enumerate() {
        let file = SourceFile::from_text("init.nera", &src);
        let s = SourceCost::parse(&file, false).unwrap();
        assert_eq!(
            (s.invariants, s.requires, s.ensures, s.asserts, s.lifetimes),
            ([3, 2, 0][i], 2, 0, 0, 0)
        );
        assert_eq!(s.statements, 16);
        let (p, m) = measure(|| verify_source(&file, Default::default()));
        assert!(p.is_checked());
        assert!(p.trust_report().unwrap().entries().is_empty());
        assert!(target(&p, &src, "p[1]", true));
        let rows = p.verification_costs().unwrap();
        let layer = rows.values().next().unwrap();
        assert_eq!(layer.typed.inferred_loop, [0, 0, 2][i]);
        assert_eq!(layer.retained.total(), [189, 187, 187][i]);
        assert_eq!(m.work.candidate_attempts, [0, 0, 1][i]);
        assert!(
            p.verification()
                .unwrap()
                .functions()
                .values()
                .any(|f| f.cfg().closure_audited()
                    && f.cfg().obligations().iter().any(|o| matches!(
                        o.obligation().kind(),
                        K::LoopResourcesPreserved { .. }
                    ) && o.obligation().is_proven()))
        );
        let unit = p.validated_unit().unwrap();
        let dump = runtime_origins::runtime_with_resolved_origins(unit);
        assert_eq!(runtime.get_or_insert_with(|| dump.clone()), &dump);
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(58)]
        );
        eprintln!(
            "invariants={} final_queries={} {:?} {:?}",
            s.invariants,
            layer.retained.cfg_queries.total(),
            m.work,
            m.elapsed
        );
    }
}
#[test]
fn a_locally_checked_read_is_not_a_verified_application() {
    let [_, _, source] = variants();
    let file = SourceFile::from_text("init.nera", &source);
    let (p, m) = measure(|| {
        verify_source(
            &file,
            CfgAnalysisConfig {
                max_loop_candidates: 0,
                ..Default::default()
            },
        )
    });
    assert_eq!(m.work.candidate_attempts, 0);
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    assert!(target(&p, &source, "p[1]", true));
    let d = p.diagnostics().unwrap();
    eprintln!(
        "ordinary fixed point {:?} {:?}",
        m.work,
        d.iter()
            .map(|item| (item.source_span(), item.reason()))
            .collect::<Vec<_>>()
    );
    assert!(d.iter().any(|item| {
        let span = item.source_span();
        item.reason() == nera::verification::DiagnosticReason::SummaryUnavailable
            && source[span.start()..span.end()].contains("initialize(6usize)")
    }));
}
#[test]
fn simply_dropping_any_proper_subset_is_not_the_prefix_proof() {
    let lines: Vec<_> = BASE
        .lines()
        .filter(|l| l.trim_start().starts_with("invariant "))
        .collect();
    assert_eq!(lines.len(), 3);
    for mask in 1..(1 << lines.len()) - 1 {
        let mut src = BASE.to_owned();
        for (i, line) in lines.iter().enumerate() {
            if mask & (1 << i) != 0 {
                src = src.replace(line, &" ".repeat(line.len()));
            }
        }
        let p = verify_source(
            &SourceFile::from_text("subset.nera", src),
            Default::default(),
        );
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    }
}
#[test]
fn missing_initialization_and_bad_calls_still_fail_in_all_three_forms() {
    for src in variants() {
        for (from, to) in [
            ("let value = p[1];", "let value = p[6];"),
            ("p[i] = 42;", "if i != 1usize { p[i] = 42; }"),
            ("p[0] = 7;", ""),
            ("initialize(6usize)", "initialize(8usize)"),
            ("let left = p[0];", "assert false; let left = p[0];"),
        ] {
            let bad = src.replace(from, to);
            assert_ne!(bad, src);
            let p = verify_source(&SourceFile::from_text("bad.nera", &bad), Default::default());
            assert_eq!(
                p.outcome(),
                PreviewOutcome::Unproved,
                "{from}: {:?}",
                p.diagnostics()
            );
            if to.contains("p[6]") {
                assert!(target(&p, &bad, "p[6]", false));
            }
            if to.starts_with("assert false") {
                assert!(
                    p.verification()
                        .unwrap()
                        .functions()
                        .values()
                        .flat_map(|f| f.cfg().obligations())
                        .any(|c| matches!(c.obligation().kind(), K::CheckTrue { .. })
                            && !c.obligation().is_proven())
                );
            }
            if to.contains("8usize)") {
                assert!(
                    p.verification()
                        .unwrap()
                        .functions()
                        .values()
                        .flat_map(|f| f.cfg().obligations())
                        .any(|o| matches!(
                            o.obligation().kind(),
                            K::CallContractPrecondition { .. }
                        ) && !o.obligation().is_proven())
                );
            }
        }
    }
}
#[test]
fn local_partitions_can_preserve_a_hole_that_prefix_induction_cannot_cross() {
    let src = "fn main()->u64 {let p=alloc<[u64;4]>(1); for i in 0usize..4usize {if i==2usize {continue;} p[i]=42;} let x=p[3]; free(p); return x;}";
    let file = SourceFile::from_text("gap.nera", src);
    let (p, m) = measure(|| verify_source(&file, Default::default()));
    assert!(p.is_checked() && target(&p, src, "p[3]", true));
    assert!(m.work.failed_candidates > 0);
    let local = CfgAnalysisConfig {
        max_loop_candidates: 0,
        ..Default::default()
    };
    let (partitioned, work) = measure(|| verify_source(&file, local));
    assert!(partitioned.is_checked() && target(&partitioned, src, "p[3]", true));
    assert_eq!(work.work.candidate_attempts, 0);
    assert!(work.work.block_visits < m.work.block_visits);
    let merged = verify_source(
        &file,
        CfgAnalysisConfig {
            max_loop_partition_cuts: 0,
            ..local
        },
    );
    assert!(!merged.is_checked());
    let gap = src.replace("p[3]", "p[2]");
    for config in [local, Default::default()] {
        let p = verify_source(&SourceFile::from_text("gap.nera", &gap), config);
        assert!(target(&p, &gap, "p[2]", false));
    }
    eprintln!("partitioned={:?} automatic={:?}", work.work, m.work);
}
