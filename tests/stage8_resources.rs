//! Stage 8.7.3: distinguish caller loans from provider postconditions.
use ResourceObligationKind as K;
use nera::{
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};
const SRC: &str = include_str!("../spec/cases/verify/resource-export.nera");

fn audit(
    src: &str,
    config: CfgAnalysisConfig,
    inspect: impl FnOnce(&VirFunction, &FunctionVerification),
) {
    let out = analyze(&SourceFile::from_text("export.nera", src));
    let u = out.vir().unwrap().resolve().unwrap();
    let r = verify_program(&u, config).unwrap();
    assert!(r.trust_report().entries().is_empty());
    let [main, prepare] = u.runtime().functions else {
        panic!()
    };
    assert_eq!(prepare.name, "prepare");
    assert_eq!(
        r.functions()[&prepare.id].summary().state,
        SummaryState::Closed
    );
    let caller = &r.functions()[&main.id];
    assert_eq!(caller.is_verified(), r.is_memory_checked_core0());
    assert!(
        caller
            .summary()
            .call_uses
            .iter()
            .all(|c| c.symbol == prepare.name)
    );
    inspect(main, caller);
}

#[test]
fn each_call_rebinds_one_loan_and_each_last_use_ends_only_its_own_view() {
    audit(SRC, Default::default(), |main, caller| {
        assert!(caller.is_verified());
        assert_eq!(caller.summary().call_uses.len(), 2);
        assert!(
            caller
                .summary()
                .call_uses
                .iter()
                .all(|c| c.outcome == CallSummaryOutcome::Applied)
        );
        let block = main
            .blocks
            .iter()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|ins| matches!(ins.instruction, VirInstruction::Call { .. }))
            })
            .unwrap();
        let states = caller.cfg().blocks()[&block.id]
            .instruction_states()
            .unwrap();
        let mut views = Vec::new();
        let mut ends = Vec::new();
        for (i, ins) in block.instructions.iter().enumerate() {
            let after = &states[i];
            match &ins.instruction {
                VirInstruction::Call {
                    arguments, results, ..
                } => {
                    let before = &states[i - 1];
                    let input = *arguments.last().unwrap();
                    let output = results.last().unwrap().id;
                    assert_ne!(input, output);
                    let (&id, old) = before
                        .loans()
                        .iter()
                        .find(|(_, l)| l.has_value_authority(input))
                        .unwrap();
                    let loan = after.loan(id).unwrap();
                    let (lo, hi) = [(8, 24), (24, 40)][views.len()];
                    assert_eq!(
                        loan.actual_range(),
                        AbstractByteRange::Exact(ByteRange::new(lo, hi).unwrap())
                    );
                    let mut expected = old.clone();
                    assert!(expected.move_authority(input, output));
                    assert_eq!(loan, &expected);
                    assert_eq!(loan.authorities().len(), 1);
                    assert_eq!(loan.activity(), LoanActivity::Active);
                    views.push((id, loan));
                }
                VirInstruction::LoanEnd { effect } => {
                    assert_eq!(views.len(), 2);
                    assert_eq!(effect.loan, views[ends.len()].0);
                    ends.push(effect.loan);
                    for &(id, original) in &views {
                        let loan = after.loan(id).unwrap();
                        if ends.contains(&id) {
                            assert_eq!(loan.activity(), LoanActivity::Ended);
                            assert!(loan.authorities().is_empty());
                        } else {
                            assert_eq!(loan, original);
                        }
                    }
                }
                _ => {}
            }
        }
        assert_eq!(ends.len(), 2);
        assert_ne!(ends[0], ends[1]);
        let AbstractProvenance::Known(backing) = views[0].1.provenance() else {
            panic!()
        };
        assert_eq!(views[1].1.provenance(), AbstractProvenance::Known(backing));
        let [exit] = caller.cfg().returns() else {
            panic!()
        };
        let object = exit.state().allocation(backing).unwrap();
        assert_eq!(
            (object.liveness(), object.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    });
}

fn rejected(
    src: &str,
    config: CfgAnalysisConfig,
    site: &str,
    calls: &[CallSummaryOutcome],
    check: impl Fn(K, ObligationStatus) -> bool,
) {
    audit(src, config, |_, caller| {
        assert!(!caller.is_verified());
        assert_ne!(caller.summary().state, SummaryState::Closed);
        assert_eq!(
            caller
                .summary()
                .call_uses
                .iter()
                .map(|c| c.outcome)
                .collect::<Vec<_>>(),
            calls
        );
        let start = src.find(site).unwrap();
        let failures = caller
            .cfg()
            .obligations()
            .iter()
            .filter(|c| !c.obligation().status().is_proven())
            .collect::<Vec<_>>();
        assert!(
            failures.iter().any(|c| {
                let span = c.finding().source_span();
                span.start() == start
                    && span.end() == start + site.len()
                    && check(c.obligation().kind(), c.obligation().status())
            }),
            "{site}: {failures:?}"
        );
    });
}

#[test]
fn overlap_release_and_uninitialized_neighbor_fail_at_distinct_caller_checks() {
    for (from, to, site, lo, hi, calls) in [
        (
            "backing[7] = 9;",
            "backing[1] = 9;",
            "backing[1] = 9;",
            8,
            16,
            2,
        ),
        (
            "backing[7] = 9;",
            "free(backing);",
            "free(backing);",
            0,
            64,
            2,
        ),
        (
            "backing[3usize..5usize]",
            "backing[2usize..4usize]",
            "&mut *backing[2usize..4usize]",
            16,
            32,
            1,
        ),
    ] {
        rejected(
            &SRC.replace(from, to),
            Default::default(),
            site,
            &vec![CallSummaryOutcome::Applied; calls],
            |k, s| {
                s == ObligationStatus::Refuted
                    && matches!(k, K::LoanCompatible {
                        loan, access: Some(range), required: AccessPermission::Write, ..
                    } if loan.is_some() == (calls == 1) && range == ByteRange::new(lo, hi).unwrap())
            },
        );
    }
    rejected(
        &SRC.replace(
            "let total = left[0]",
            "let hole = backing[6]; let total = hole + left[0]",
        ),
        Default::default(),
        "backing[6]",
        &[CallSummaryOutcome::Applied; 2],
        |k, s| {
            s == ObligationStatus::Unknown
                && matches!(k, K::MemoryInitialized { access: Some(range), .. }
                    if range == ByteRange::new(48, 56).unwrap())
        },
    );
}

#[test]
fn returned_views_survive_a_join_but_an_arm_cannot_reuse_the_backing() {
    let src = SRC.replace("fn main()", "fn main(flag:bool)").replace(
        "left[0] = 10;",
        "if flag { left[0] = 10; } else { right[0] = 9; }",
    );
    audit(&src, Default::default(), |main, caller| {
        assert!(caller.is_verified());
        let join = main
            .blocks
            .iter()
            .find(|b| {
                b.instructions.iter().any(|ins| {
                    let span = ins.source_span;
                    &src[span.start()..span.end()] == "left[1] = 11;"
                })
            })
            .unwrap();
        let entry = caller.cfg().blocks()[&join.id].entry_state().unwrap();
        let mut ranges = Vec::new();
        for loan in entry.loans().values() {
            assert_eq!(loan.activity(), LoanActivity::Active);
            assert_eq!(loan.authorities().len(), 1);
            ranges.push(loan.actual_range());
        }
        assert_eq!(
            ranges,
            [(8, 24), (24, 40)]
                .map(|(lo, hi)| AbstractByteRange::Exact(ByteRange::new(lo, hi).unwrap()))
        );
        assert!(!caller.cfg().returns().is_empty());
        for exit in caller.cfg().returns() {
            assert!(
                exit.state()
                    .loans()
                    .values()
                    .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
            );
        }
    });
    rejected(
        &src.replace("right[0] = 9;", "backing[3] = 8;"),
        Default::default(),
        "backing[3] = 8;",
        &[CallSummaryOutcome::Applied; 2],
        |k, s| {
            s == ObligationStatus::Refuted
                && matches!(k, K::LoanCompatible { loan: None, access: Some(range), required: AccessPermission::Write, .. } if range == ByteRange::new(24,32).unwrap())
        },
    );
}

#[test]
fn one_loan_budget_cannot_authorize_a_second_disjoint_export() {
    rejected(
        SRC,
        CfgAnalysisConfig {
            max_active_loans_per_case: 1,
            ..Default::default()
        },
        "&mut *backing[3usize..5usize]",
        &[
            CallSummaryOutcome::Applied,
            CallSummaryOutcome::Preconditions,
        ],
        |k, s| s == ObligationStatus::Unknown && matches!(k, K::LoanWithinBudget { limit: 1, .. }),
    );
}
