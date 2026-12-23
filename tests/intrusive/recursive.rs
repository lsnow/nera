//! Production verifier only. Neither replay helpers nor manually constructed
//! holders participate in these calls.
use super::extraction_sealed::{SOURCE, at, foreign};
use super::*;
use nera::verifier::{
    inductive::extraction::Case,
    summary::{Knowledge, ResourceName, SccOutcome, SummaryValue},
};
use std::collections::BTreeSet;
#[path = "reinsert.rs"]
mod reinsert;

fn verify(src: &str, cfg: CfgAnalysisConfig) -> ProgramVerification {
    let a = analyze(&SourceFile::from_text("sealed.nera", src));
    let u = a
        .vir()
        .unwrap_or_else(|| panic!("{:?}", a.issues()))
        .resolve()
        .unwrap();
    let report = verify_program(&u, cfg).unwrap();
    for (&id, f) in report.functions() {
        f.summary().validate_structure(&u, id, cfg).unwrap();
    }
    assert!(report.trust_report().entries().is_empty());
    report
}

#[test]
fn one_strict_child_hypothesis_closes_all_five_worlds_and_the_actual_caller() {
    use Case::*;
    let mut sizes = BTreeSet::new();
    for (src, n, selected, case) in [
        (SOURCE.to_string(), 5, 2, ThereHit),
        (at(1, None), 1, 0, Singleton),
        (at(2, Some(1)), 2, 0, LastChild),
        (at(3, Some(1)), 3, 1, Here),
        (at(6, Some(0)), 6, 0, ThereMiss),
        (at(6, Some(4)), 6, 4, ThereHit),
        (at(6, Some(5)), 6, 0, ThereMiss),
        (at(6, None), 6, 0, ThereMiss),
        (foreign(), 5, 0, ThereMiss),
        (at(11, Some(9)), 11, 9, ThereHit),
        (
            SOURCE
                .replace("Node", "Cell")
                .replace("Segment", "Range")
                .replace("take(", "pluck(")
                .replace("next", "fwd")
                .replace("prev", "back"),
            5,
            2,
            ThereHit,
        ),
    ] {
        let report = verify(&src, Default::default());
        assert!(
            report.is_memory_checked_core0(),
            "{n} {case:?} {:?}",
            report.diagnostics()
        );
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().state == SummaryState::Closed
            && f.summary().audit_complete));
        let take = &report.functions()[&VirFunctionId::new(1)];
        let s = take.summary();
        let contract = s.extraction.as_ref().unwrap();
        let recurrence = s.recursion.as_ref().unwrap();
        assert!(recurrence.final_recheck);
        assert_eq!(
            (
                recurrence.outcome,
                recurrence.peak_worlds,
                recurrence.body_analyses
            ),
            (SccOutcome::Closed, 5, 3)
        );
        assert_eq!(
            recurrence.final_candidates[0].extraction.as_ref(),
            Some(contract)
        );
        assert_eq!(
            recurrence.final_candidates[0].normal_returns,
            s.normal_returns
        );
        let [self_call] = s.call_uses.as_slice() else {
            panic!()
        };
        assert_eq!(self_call.outcome, CallSummaryOutcome::Inductive);
        assert_eq!(
            self_call
                .observation
                .worlds
                .iter()
                .map(|w| w.return_evidence)
                .collect::<Vec<_>>(),
            [1, 2, 3, 4]
        );
        assert_eq!(take.cfg().returns().len(), 5);
        assert_eq!(take.postconditions().len(), 5);
        sizes.insert((take.cfg().obligations().len(), take.cfg().block_visits()));
        let Knowledge::Known(alts) = &s.normal_returns else {
            panic!()
        };
        let worlds = &alts[0].worlds;
        let root = ResourceName::Input {
            parameter: 0,
            payload_offsets: vec![],
        };
        let child = ResourceName::InductiveChild { parameter: 0 };
        for (i, (exit, block)) in contract.exits.iter().enumerate() {
            let w = &worlds[i];
            assert_eq!(take.cfg().returns()[i].block(), *block);
            assert_eq!(w.effects, s.effects);
            assert_eq!(w.return_evidence, i);
            let SummaryValue::Pointer(p) = &w.values[0].value else {
                panic!()
            };
            let SummaryValue::Permission(t) = &w.values[1].value else {
                panic!()
            };
            let hit = matches!(exit, Here | ThereHit);
            assert_eq!(
                p.resource,
                Knowledge::Known(if hit { child.clone() } else { root.clone() })
            );
            assert_eq!(t.resource, p.resource);
            assert_eq!(w.resources.len(), 1 + usize::from(hit));
        }
        let main = &report.functions()[&VirFunctionId::new(0)];
        let [call, destroy] = main.summary().call_uses.as_slice() else {
            panic!()
        };
        for c in [call, destroy] {
            assert_eq!(c.outcome, CallSummaryOutcome::Applied);
        }
        let [w] = call.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(contract.exits[w.return_evidence].0, case);
        assert_eq!(w.effects, s.effects);
        assert_eq!(w.resources.len(), n);
        let original = w.resources[selected].allocation;
        let [AbstractValue::Pointer(p), AbstractValue::Permission(t)] = w.results.as_slice() else {
            panic!()
        };
        assert_eq!(p.provenance(), AbstractProvenance::Known(original));
        assert_eq!(p.provenance(), t.provenance());
        let remaining = w
            .resources
            .iter()
            .enumerate()
            .filter(|(i, _)| selected == 0 || *i != selected)
            .map(|(_, r)| r.allocation)
            .collect::<BTreeSet<_>>();
        assert!(!destroy.observation.worlds.is_empty());
        for d in &destroy.observation.worlds {
            assert_eq!(
                d.resources
                    .iter()
                    .map(|r| r.allocation)
                    .collect::<BTreeSet<_>>(),
                remaining
            );
        }
        let [exit] = main.cfg().returns() else {
            panic!()
        };
        assert_eq!(
            exit.values(),
            [AbstractValue::U64(U64Interval::exact(if selected == 0 {
                0
            } else {
                42
            }))]
        );
        assert_eq!(exit.state().predicate_instance_count(), 0);
        assert!(exit.state().allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        ));
    }
    assert_eq!(sizes.len(), 1);
}

#[test]
fn a_concrete_miss_does_not_hide_an_invalid_recursive_step_or_hit() {
    for (old, new) in [
        ("next.prev=a;", "next.prev=middle;"),
        ("item.prev=end;", ""),
        ("root.next=right;", "root.next=middle;"),
        ("take(item,target)", "take(item,middle)"),
        ("detach_owner(answer,middle)", "detach_owner(answer,target)"),
        ("item.prev=end;", "item.prev=middle;"),
    ] {
        let src = SOURCE
            .replace("take(head,x)", "take(head,end)")
            .replace(old, new);
        let report = verify(&src, Default::default());
        assert!(!report.is_memory_checked_core0(), "{old}");
        let body = report.functions()[&VirFunctionId::new(1)].summary();
        assert!(body.extraction.is_none() && body.state != SummaryState::Closed);
        let main = &report.functions()[&VirFunctionId::new(0)];
        assert_eq!(
            main.summary().call_uses[0].outcome,
            CallSummaryOutcome::NotClosed
        );
        assert!(main.cfg().obligations().iter().any(|o| matches!(
            o.obligation().kind(),
            K::CallContractAvailable { .. }
        ) && o.obligation().status() == Unknown
            && o.finding().source_span().start() == src.find("take(head,end)").unwrap()));
    }
}

#[test]
fn an_untransported_owner_cannot_enter_the_implicit_recursive_profile() {
    for (old, new) in [
        ("attach_owner(answer,root);", ""),
        ("attach_owner(root,rest);", "attach_owner(root,answer);"),
    ] {
        let src = SOURCE.replace(old, new);
        let v = preview(&src);
        assert!(v.verification().is_none());
        assert!(v.frontend_issues().iter().any(|i| {
            i.diagnostic().message().contains("owner detach requires")
                && i.diagnostic().primary_span().unwrap().start() == src.find("fn main").unwrap()
        }));
    }
}

#[test]
fn closed_recursive_code_does_not_supply_slots_or_discharge_the_callers_debt() {
    for (old, new, site, applied) in [
        ("attach_owner(left,item);", "", "take(head,x)", false),
        ("attach_owner(right,tail);", "", "take(head,x)", false),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,x)",
            "take(head,x)",
            false,
        ),
        ("if addr==h", "if addr!=h", "take(head,x)", false),
        (
            "let answer=take(head,x);",
            "let live=&mut *head; let answer=take(head,x); assert live.next==a;",
            "take(head,x)",
            false,
        ),
        (
            "let list=detach_owner(answer,h);",
            "let list=detach_owner(answer,h); let second=detach_owner(answer,h);",
            "let second=",
            true,
        ),
        ("free(answer);", "", "destroy(list,end,end,z)", true),
        (
            "free(answer);",
            "free(answer); free(answer);",
            "free(answer);",
            true,
        ),
        (
            "let sum=destroy(list,end,end,z);",
            "let sum=42;",
            "return value;",
            true,
        ),
    ] {
        let src = SOURCE.replace(old, new);
        let report = verify(&src, Default::default());
        assert!(!report.is_memory_checked_core0(), "{old}");
        assert_eq!(
            report.functions()[&VirFunctionId::new(1)].summary().state,
            SummaryState::Closed
        );
        let main = &report.functions()[&VirFunctionId::new(0)];
        let call = &main.summary().call_uses[0];
        assert_eq!(
            call.outcome,
            if applied {
                CallSummaryOutcome::Applied
            } else {
                CallSummaryOutcome::Preconditions
            }
        );
        assert_eq!(call.observation.worlds.len(), usize::from(applied));
        assert!(
            main.cfg()
                .obligations()
                .iter()
                .any(
                    |o| o.finding().source_span().start() == src.rfind(site).unwrap()
                        && match site {
                            "let second=" =>
                                matches!(o.obligation().kind(), K::PredicateCarrierMovable { .. })
                                    && o.obligation().status() == Unknown,
                            "free(answer);" | "return value;" =>
                                matches!(o.obligation().kind(), K::PermissionAvailable { .. })
                                    && o.obligation().status() == Refuted,
                            _ =>
                                matches!(
                                    o.obligation().kind(),
                                    K::PredicateInterfaceValid { ensures: false, .. }
                                ) && o.obligation().status() == Unknown,
                        }
                ),
            "{site}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn a_heap_self_address_survives_the_owner_move_but_never_funds_a_second_use() {
    use VirExecutionErrorKind as Fault;
    let src = extraction_move::moved();
    let report = verify(&src, Default::default());
    assert!(report.is_memory_checked_core0());
    let app = &report.functions()[&VirFunctionId::new(0)];
    assert_eq!(
        app.cfg().returns()[0].values(),
        [AbstractValue::U64(U64Interval::exact(43))]
    );
    for (old, new, site) in [
        ("item.home=x;", "item.home=b;", "assert answer.home==addr;"),
        (
            "free(moved);",
            "let slot=&mut *moved; free(moved); assert slot.home==addr;",
            "free(moved);",
        ),
        (
            "free(moved);",
            "free(moved); free(answer);",
            "free(answer);",
        ),
    ] {
        let bad = src.replace(old, new);
        let report = verify(&bad, Default::default());
        let p = bad.find(site).unwrap();
        let a = analyze(&SourceFile::from_text("sealed.nera", bad.as_str()));
        let error = interpret(a.vir().unwrap().resolve().unwrap().runtime()).unwrap_err();
        assert_eq!(error.source_span().start(), p);
        assert!(!report.is_memory_checked_core0());
        assert!(
            report.diagnostics().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == p
                    && matches!(
                        (o.kind(), o.status(), error.kind()),
                        (K::CheckTrue { .. }, Unknown, Fault::CheckFailed)
                            | (
                                K::LoanCompatible { .. },
                                Refuted,
                                Fault::LoanAccessConflict { .. }
                            )
                            | (
                                K::PermissionAvailable { .. },
                                Refuted,
                                Fault::PermissionAlreadyConsumed(_)
                            )
                    )
            }),
            "{site}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn incomplete_partition_trial_or_final_pass_is_never_published() {
    for budget in 0..5 {
        let mut cfg = CfgAnalysisConfig::default();
        match budget {
            0 => cfg.summary_limits.max_worlds = 4,
            1 => cfg.summary_limits.max_body_analyses = 2,
            2 => cfg.summary_limits.max_candidate_bytes = 1,
            3 => cfg.summary_limits.max_iterations = 0,
            _ => cfg.max_guarded_cases_per_block = 4,
        }
        let report = verify(SOURCE, cfg);
        assert!(!report.is_memory_checked_core0());
        let s = report.functions()[&VirFunctionId::new(1)].summary();
        assert!(s.extraction.is_none() && s.state != SummaryState::Closed);
        assert!(s.recursion.as_ref().unwrap().final_candidates.is_empty());
        assert_eq!(
            report.functions()[&VirFunctionId::new(0)]
                .summary()
                .call_uses[0]
                .outcome,
            CallSummaryOutcome::NotClosed
        );
    }
}
