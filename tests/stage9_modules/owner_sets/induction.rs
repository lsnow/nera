//! Production verification, not a check against a finite interpreter trace.
use super::*;
use nera::{
    verification::verify_unit,
    verifier::{
        owner_sets::symbolic::{PoolEvent as P, PoolProof},
        relation::audit::RelationReplayCache,
        summary::audit::SummaryAudit,
    },
};
use std::collections::BTreeSet;
#[path = "../../support/pool_loop.rs"]
mod sample;
use sample::SOURCE;

fn preview(source: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("pool-loop.nera", source),
        Default::default(),
    )
}
fn checked(source: &str) -> VerificationPreview {
    let v = preview(source);
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.failure(),
        v.frontend_issues()
    );
    let report = v.verification().unwrap();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(report.functions().len(), 3);
    for (&id, f) in report.functions() {
        assert!(f.is_verified() && f.cfg().all_obligations_proven());
        assert!(f.summary().audit_complete && f.summary().state == SummaryState::Closed);
        f.summary()
            .validate_structure(&unit, id, v.config())
            .unwrap();
    }
    v
}
fn pool(v: &VerificationPreview) -> &PoolProof {
    v.verification()
        .unwrap()
        .functions()
        .values()
        .find_map(|f| f.summary().pool_proof())
        .unwrap()
}

#[test]
fn every_constructor_route_backedge_and_return_is_checked_before_publication() {
    let v = checked(SOURCE);
    let proof = pool(&v);
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let report = v.verification().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "process")
        .unwrap();
    let analysis = &report.functions()[&f.id];
    let cfg = analysis.cfg();
    assert!(cfg.closure_audited() && cfg.widened_blocks().is_empty());
    assert_eq!(
        cfg.blocks()[&proof.header]
            .entry_conditional_state()
            .cases()
            .len(),
        2
    );
    let sites = |b: VirBlockId| {
        (0..cfg.blocks()[&b].exit_conditional_state().cases().len()).map(move |case| (b, case))
    };
    let expected = f
        .blocks
        .iter()
        .filter(|b| {
            b.id != f.entry
                && matches!(&b.terminator.terminator,
            VirTerminator::Jump {target} if target.block == proof.header)
        })
        .flat_map(|b| sites(b.id))
        .collect::<BTreeSet<_>>();
    let mut backs = BTreeSet::new();
    let mut returns = BTreeSet::new();
    let mut opens = BTreeSet::new();
    let mut counts = [0; 9];
    for record in &proof.events {
        let case = record.case;
        let index = match &record.event {
            P::Entry { .. } => 0,
            P::Open { remainder, .. } => {
                assert!(opens.insert(remainder.is_some()));
                1
            }
            P::Fresh { .. } => 2,
            P::Insert { member, .. } => {
                assert_ne!(*member, Id::External(0));
                3
            }
            P::Take { member, .. } => {
                assert_eq!(*member, Id::External(0));
                4
            }
            P::Release { .. } => 5,
            P::Back { prefix, .. } => {
                let VirLocation::Terminator { block, .. } = record.location else {
                    panic!()
                };
                assert!(backs.insert((block, case)));
                assert!(!prefix.is_empty());
                6
            }
            P::Consume {
                callee,
                root,
                prefix,
                tail,
                frame,
            } => {
                let VirLocation::Instruction { block, ordinal, .. } = record.location else {
                    panic!()
                };
                let states = cfg.blocks()[&block].instruction_conditional_states();
                let before = &states[ordinal as usize - 1].cases()[case];
                let after = &states[ordinal as usize].cases()[case];
                let live = after
                    .allocations()
                    .iter()
                    .filter_map(|(&id, a)| (a.liveness() == LivenessState::Live).then_some(id))
                    .collect::<Vec<_>>();
                assert_eq!(&live, frame);
                assert_eq!(
                    frame.len(),
                    usize::from(ordinal as usize + 1 < states.len())
                );
                for &id in frame {
                    assert_eq!(before.allocation(id), after.allocation(id));
                }
                for &id in prefix.iter().chain([tail]) {
                    assert_eq!(
                        after.allocation(id).unwrap().liveness(),
                        LivenessState::Dead
                    );
                }
                let drain = &report.functions()[callee];
                assert!(drain.cfg().closure_audited());
                let call = analysis
                    .summary()
                    .call_uses
                    .iter()
                    .find(|c| {
                        c.observation.case_ordinal == case
                            && c.observation.finding.unwrap().site()
                                == VerifierFindingSite::Runtime(record.location)
                    })
                    .unwrap();
                let o = &call.observation;
                assert_eq!(call.outcome, CallSummaryOutcome::Applied);
                assert_eq!(o.dependency.as_ref(), Some(&drain.summary().binding));
                assert_eq!(
                    (o.arguments[0].0, o.arguments[1].0),
                    (root.pointer, root.permission)
                );
                assert!(!o.worlds.is_empty());
                for w in &o.worlds {
                    assert!(
                        w.resources
                            .iter()
                            .map(|r| r.allocation)
                            .eq(prefix.iter().copied().chain([*tail]))
                    );
                }
                7
            }
            P::Return => {
                let VirLocation::Terminator { block, .. } = record.location else {
                    panic!()
                };
                assert!(returns.insert((block, case)));
                8
            }
        };
        counts[index] += 1;
    }
    assert_eq!(counts, [1, 2, 9, 3, 1, 6, 6, 8, 8]);
    assert_eq!(proof.routes.len(), 48);
    assert_eq!(cfg.block_visits(), 48);
    assert_eq!(proof.logic_steps, 745);
    assert_eq!(v.counts().unwrap().total(), 1047);
    for (&(id, case), incoming) in &proof.routes {
        assert!(case < cfg.blocks()[&id].entry_conditional_state().cases().len());
        let Some(from) = incoming else {
            assert_eq!((id, case), (f.entry, 0));
            continue;
        };
        assert!(proof.routes.contains_key(&(from.block, from.case)));
        let pred = f.blocks.iter().find(|b| b.id == from.block).unwrap();
        let target = match (&pred.terminator.terminator, from.arm) {
            (VirTerminator::Jump { target }, 0) => target,
            (VirTerminator::Branch { then_target, .. }, 0) => then_target,
            (VirTerminator::Branch { else_target, .. }, 1) => else_target,
            _ => panic!("route is not a real edge"),
        };
        assert_eq!(target.block, id);
    }
    assert_eq!(backs, expected);
    assert_eq!(backs.iter().map(|x| x.0).collect::<BTreeSet<_>>().len(), 2);
    assert_eq!(
        returns,
        cfg.returns()
            .iter()
            .map(|r| (r.block(), r.case_ordinal()))
            .collect()
    );
    assert_eq!(counts[7], analysis.summary().call_uses.len());
    for r in cfg.returns() {
        assert!(r.state().allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
    }
    let mut audit = SummaryAudit::from_report(report);
    let cache = RelationReplayCache::new(&unit, v.config()).unwrap();
    assert!(cache.accepts_summary_audit(&audit));
    let dto = &mut audit
        .functions
        .iter_mut()
        .find(|a| a.function == f.id)
        .unwrap()
        .summary;
    let original = dto.clone();
    dto.call_uses.pop();
    assert!(dto.validate_structure(&unit, f.id, v.config()).is_err());
    *dto = original;
    dto.call_uses[0].observation.worlds[0].resources[0].allocation = Id::External(99);
    assert!(dto.validate_structure(&unit, f.id, v.config()).is_err());
    assert!(!cache.accepts_summary_audit(&audit));
}

#[test]
fn input_lengths_do_not_change_induction_or_bound_simultaneously_live_instances() {
    let baseline = checked(SOURCE);
    for &(args, iterations, allocations, _) in sample::CASES {
        let v = checked(&sample::program(args));
        assert_eq!(pool(&v), pool(&baseline));
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let run = interpret(unit.runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
        let mut counts = [0; 4];
        let mut sites = BTreeSet::new();
        let mut peak = 0;
        for e in run.trace() {
            let VirTracePoint::Instruction(index) = e.point else {
                continue;
            };
            let f = unit
                .runtime()
                .functions
                .iter()
                .find(|f| f.id == e.function)
                .unwrap();
            let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
            match b.instructions[index as usize].instruction {
                I::Allocate { .. } => {
                    counts[0] += 1;
                    peak = peak.max(counts[0] - counts[3]);
                }
                I::PermissionAttach { .. } => {
                    counts[1] += 1;
                    sites.insert((e.function, e.block, index));
                }
                I::PermissionDetach { .. } => counts[2] += 1,
                I::Free { .. } => counts[3] += 1,
                _ => {}
            }
        }
        assert_eq!(counts, [allocations, iterations, iterations, allocations]);
        assert_eq!(sites.len(), usize::from(iterations != 0));
        if iterations == 40 {
            assert_eq!(peak, 41);
        }
    }
}

#[test]
fn backedges_may_keep_different_prefixes_but_cannot_lose_the_suffix() {
    let source = SOURCE.replace(
        "continue;",
        "let old=detach_owner(root,prior); free(root); root=old; continue;",
    );
    let v = checked(&source);
    let mut widths = std::collections::BTreeMap::<_, BTreeSet<_>>::new();
    for r in &pool(&v).events {
        if let P::Back { prefix, .. } = &r.event {
            widths.entry(r.location).or_default().insert(prefix.len());
        }
    }
    assert!(widths.values().any(|s| *s == BTreeSet::from([0, 1])));
    assert!(widths.values().any(|s| *s == BTreeSet::from([1, 2])));
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    assert_eq!(
        interpret(unit.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn one_bad_incoming_route_or_missing_exit_cannot_be_covered_by_another() {
    for (a, b) in [
        ("continue;", "root.link=nil; continue;"),
        (
            "continue;",
            "let old=detach_owner(root,prior); free(old); continue;",
        ),
        ("continue;", "let old=detach_owner(root,prior); continue;"),
        ("break;", "root.link=nil; break;"),
        (
            "    }\n    // A separate",
            "        root.link=nil;\n    }\n    // A separate",
        ),
        ("return drain(root,nil);", "free(root); return 42;"),
        ("job.link=prior;", "job.link=nil;"),
        ("detach_owner(root,saved)", "detach_owner(root,nil)"),
        ("free(root);\n                root=tail;", "root=tail;"),
        (
            "free(root);\n                root=tail;",
            "let again=detach_owner(root,saved); free(again); free(root); root=tail;",
        ),
        (
            "let answer=drain(root,nil);",
            "let address=&raw mut *other; let answer=drain(root,address);",
        ),
        ("assert other.key==42;", "assert other.key==41;"),
        (
            "let saved=root.link;",
            "assert root.key==0; let saved=root.link;",
        ),
    ] {
        let v = preview(&SOURCE.replacen(a, b, 1));
        assert!(
            v.is_resolved() && !v.is_checked(),
            "{b}: {:?} {:?}",
            v.outcome(),
            v.frontend_issues()
        );
    }
}

#[test]
fn a_same_typed_ssa_cannot_replace_the_recovered_token_or_recursive_suffix() {
    let v = checked(SOURCE);
    for which in 0..4 {
        let mut unit = v.validated_unit().unwrap().as_unit().clone();
        let name = if which < 2 { "drain" } else { "process" };
        let f = unit
            .runtime
            .functions
            .iter_mut()
            .find(|f| f.name == name)
            .unwrap();
        let b = f
            .blocks
            .iter_mut()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|op| matches!(op.instruction, I::PermissionDetach { .. }))
            })
            .unwrap();
        let (old, spent) = b
            .instructions
            .iter()
            .find_map(|op| match op.instruction {
                I::Free {
                    pointer,
                    permission,
                } => Some((pointer, permission)),
                _ => None,
            })
            .unwrap();
        if which < 2 {
            let VirTerminator::Jump { target } = &mut b.terminator.terminator else {
                panic!()
            };
            target.arguments[which] = [old, spent][which];
        } else {
            let recovered = b
                .instructions
                .iter()
                .find_map(|op| match op.instruction {
                    I::PermissionDetach { result, .. } => Some(result.id),
                    _ => None,
                })
                .unwrap();
            for op in &mut b.instructions {
                match &mut op.instruction {
                    I::PermissionDetach { pointer, .. } if which == 2 => *pointer = old,
                    I::Free { permission, .. } if which == 3 => *permission = recovered,
                    _ => {}
                }
            }
        }
        let bad = verify_unit(unit, v.config());
        assert!(
            bad.is_resolved() && !bad.is_checked(),
            "{which} {:?}",
            bad.outcome()
        );
    }
}

#[test]
fn failure_to_audit_the_last_route_is_not_a_smaller_proof() {
    let v = checked(SOURCE);
    let unit = v.validated_unit().unwrap().as_unit();
    let cost = pool(&v).logic_steps as u64;
    for (config, ok) in [
        (
            CfgAnalysisConfig {
                max_closure_audit_steps: cost,
                ..v.config()
            },
            true,
        ),
        (
            CfgAnalysisConfig {
                max_closure_audit_steps: cost - 1,
                ..v.config()
            },
            false,
        ),
        (
            CfgAnalysisConfig {
                max_guarded_cases_per_block: 1,
                ..v.config()
            },
            false,
        ),
        (
            CfgAnalysisConfig {
                max_summary_evidence: 1,
                ..v.config()
            },
            false,
        ),
    ] {
        assert_eq!(verify_unit(unit.clone(), config).is_checked(), ok);
    }
}
