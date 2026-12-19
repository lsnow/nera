//! Same input, entry, registry and budgets. Only the first scheduling point
//! differs. Compare complete reports, including failed attempts and audits.
use super::*;
use crate::{
    SourceFile,
    verification::costs::{Work, measure},
};

fn inferred() -> String {
    include_str!("../../../../../spec/cases/verify/loop-arena-initialize.nera")
        .lines()
        .filter(|l| !l.trim_start().starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n")
}
fn compare(
    text: &str,
    config: CfgAnalysisConfig,
) -> (Result<FunctionCfgAnalysis, CfgAnalysisError>, Work, Work) {
    let output = crate::analyze(&SourceFile::from_text("schedule.nera", text));
    let unit = output.vir().unwrap().resolve().unwrap();
    let id = unit.as_unit().specs.loop_invariants()[0].function;
    let contracts = instantiate_contracts(&unit).unwrap();
    let original = analyze_function_cfg(&unit, id).unwrap();
    let run = |early| {
        measure(|| {
            scheduled(
                &unit,
                id,
                original.function_entry_state(),
                config,
                Some(&contracts),
                None,
                early,
            )
        })
    };
    let (late, old) = run(false);
    let (early, new) = run(true);
    assert_eq!(early, late);
    assert_eq!(old.work.candidate_attempts, new.work.candidate_attempts);
    assert!(new.work.block_visits <= old.work.block_visits);
    (early, old.work, new.work)
}
#[test]
fn successful_induction_replaces_only_the_redundant_suffix() {
    let (out, old, new) = compare(&inferred(), Default::default());
    let cfg = out.unwrap();
    assert!(cfg.all_obligations_proven() && cfg.closure_audited());
    assert_eq!(cfg.loop_candidate_attempts().len(), 1);
    assert!(new.block_visits < old.block_visits);
    assert!(
        new.journal_queries < old.journal_queries
            && new.difference_queries < old.difference_queries
    );
    assert!(new.difference_steps < old.difference_steps);
}
#[test]
fn failed_or_disabled_search_resumes_without_a_second_budget() {
    let bad = inferred().replace("let value = p[1];", "let value = p[6];");
    let (out, old, new) = compare(&bad, Default::default());
    let cfg = out.unwrap();
    assert!(!cfg.all_obligations_proven());
    assert!(new.failed_candidates > 0);
    assert_eq!(old, new);
    for config in [
        CfgAnalysisConfig {
            max_loop_candidates: 0,
            ..Default::default()
        },
        CfgAnalysisConfig {
            max_loop_candidate_block_visits: 1,
            ..Default::default()
        },
        CfgAnalysisConfig {
            max_loop_candidate_rounds: 0,
            ..Default::default()
        },
        CfgAnalysisConfig {
            max_closure_audit_steps: 0,
            ..Default::default()
        },
        CfgAnalysisConfig {
            max_block_visits: 0,
            ..Default::default()
        },
        CfgAnalysisConfig {
            max_relation_evidence: 0,
            ..Default::default()
        },
    ] {
        let (out, old, new) = compare(&inferred(), config);
        if config.max_closure_audit_steps == 0
            || config.max_block_visits == 0
            || config.max_relation_evidence == 0
        {
            assert!(out.is_err());
        } else {
            // A widened local fixed point can discharge its own CFG even
            // when it cannot supply a sufficiently precise call summary.
            let fallback = out.unwrap();
            assert!(fallback.closure_audited() && !fallback.widened_blocks().is_empty());
            assert_eq!(
                new.candidate_attempts,
                u64::from(config.max_loop_candidate_block_visits == 1)
            );
            assert_eq!(new.candidate_errors, new.candidate_attempts);
        }
        assert_eq!(old, new);
    }
}
#[test]
fn rejected_prefix_and_surviving_scalar_keep_the_same_attempt_log() {
    let src = "fn main()->u64 {let p=alloc<[u64;4]>(1);let mut i=0usize;
        while i<4usize {if i!=2usize {p[i]=42;} i=i+1usize;}
        assert i==4usize; if i!=4usize {free(p); return 99;} free(p); return 42;}";
    let config = CfgAnalysisConfig {
        max_loop_partition_cuts: 0,
        ..Default::default()
    };
    let (out, old, new) = compare(src, config);
    let cfg = out.unwrap();
    assert!(cfg.closure_audited() && cfg.all_obligations_proven());
    assert_eq!((new.candidate_attempts, new.failed_candidates), (2, 1));
    assert!(new.block_visits < old.block_visits);
    let (out, old, new) = compare(
        src,
        CfgAnalysisConfig {
            max_loop_candidate_rounds: 1,
            ..config
        },
    );
    assert_eq!(old, new);
    assert_eq!(out.unwrap().loop_candidate_attempts().len(), 1);
}
