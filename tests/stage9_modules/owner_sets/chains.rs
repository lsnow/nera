use super::*;
use ResourceObligationKind as K;
#[path = "chains/errors.rs"]
mod errors;
#[path = "chains/positions.rs"]
mod positions;
use chain_reverse::{RANGE, backward};
use nera::verifier::owner_sets::chains::{
    self,
    Action::{Scan, Splice},
    Checked,
    Direction::{Backward, Forward},
    Failure as F, Lists, Observation, Spec,
};

fn spec(x: &Example) -> Spec {
    let [a, b, c, d, e, f, g, h] = [0, 1, 2, 3, 4, 5, 6, 7].map(|i| x.id(i));
    Spec {
        prev: VirFieldId::new(1),
        next: VirFieldId::new(2),
        initial: Lists {
            chains: [(7, vec![a, b, c, d]), (42, vec![e, f]), (8, vec![g, h])].into(),
            ..Default::default()
        },
        actions: vec![
            Splice {
                from: A,
                first: b,
                last: c,
                to: B,
                before: Some(f),
            },
            Scan {
                set: 42,
                direction: Backward,
            },
            Scan {
                set: 42,
                direction: Forward,
            },
            Scan {
                set: 7,
                direction: Backward,
            },
            Scan {
                set: 8,
                direction: Backward,
            },
        ],
    }
}
fn check(x: &Example, s: &Spec) -> Result<Checked, F> {
    chains::check(&x.v, x.f, &x.plan, s, &mut LogicBudget::default())
}

#[test]
fn two_equal_keys_move_in_order_between_their_original_neighbors() {
    let x = Example::new(RANGE);
    let s = spec(&x);
    let (got, cost) = measure(|| check(&x, &s).unwrap());
    assert_eq!(cost.programs, 0);
    let [a, b, c, d, e, f, g, h] = [0, 1, 2, 3, 4, 5, 6, 7].map(|i| x.id(i));
    assert_eq!(
        got.final_lists.chains,
        [(7, vec![a, d]), (42, vec![e, b, c, f]), (8, vec![g, h])].into()
    );
    let Observation::Spliced { nodes, writes } = &got.observations[0] else {
        panic!()
    };
    assert_eq!(nodes, &[b, c]);
    assert_eq!(writes.len(), 6);
    for (obs, expected) in got.observations[1..].iter().zip([
        vec![f, c, b, e],
        vec![e, b, c, f],
        vec![d, a],
        vec![h, g],
    ]) {
        let Observation::Scanned { nodes, loads } = obs else {
            panic!()
        };
        assert_eq!(nodes, &expected);
        assert_eq!(loads.len(), expected.len());
    }
    let changes = got
        .partition
        .events
        .iter()
        .filter_map(|(site, event)| match event {
            Event::Changed {
                from: A,
                to: B,
                revisions,
            } => Some((*site, revisions)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(changes.len(), 1);
    assert_eq!(*changes[0].1, [(b, 2), (c, 2)].into());
    assert_eq!(x.run(), [5, 2, 1, 4, 3, 0, 7, 6]);
    let r = got.partition.replay;
    assert_eq!(
        (
            r.instructions,
            r.steps,
            r.logic_steps,
            got.partition.logic_steps,
            got.logic_steps
        ),
        (182, 75, 259, 506, 744)
    );
    for missing in [0, 1] {
        let mut budget = LogicBudget::default();
        budget
            .charge(MAX_SUBSTITUTION_NODES - got.logic_steps + missing)
            .unwrap();
        let r = chains::check(&x.v, x.f, &x.plan, &s, &mut budget);
        if missing == 0 {
            assert_eq!(r.unwrap(), got)
        } else {
            assert_eq!(r, Err(F::Partition(E::Budget)))
        }
    }
}

#[test]
fn the_reverse_loop_checks_real_predecessor_progress_on_every_back_edge() {
    let source = backward(RANGE);
    let v = verify_source(
        &SourceFile::from_text("back.nera", &source),
        Default::default(),
    );
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    let u = v.validated_unit().unwrap();
    let unit = u.resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "reverse")
        .unwrap();
    let report = v.verification().unwrap();
    let cfg = report.functions()[&f.id].cfg();
    let run = interpret(unit.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    assert_eq!(
        (
            cfg.obligations().len(),
            cfg.relation_queries().len(),
            run.steps()
        ),
        (69, 12, 285)
    );
    assert!(report.trust_report().entries().is_empty());
    assert!(report.functions().values().all(|p| p.is_verified()
        && p.summary().audit_complete
        && p.summary().state == SummaryState::Closed));
    assert_eq!(cfg.returns().len(), 2);
    for edge in [false, true] {
        assert!(cfg.obligations().iter().any(|o|matches!(o.obligation().kind(),K::LoopInvariantEstablished{back_edge,..} if back_edge==edge) && o.obligation().is_proven()));
    }
    assert!(cfg.obligations().iter().any(|o| matches!(
        o.obligation().kind(),
        K::LoopResourcesPreserved { .. }
    ) && o.obligation().is_proven()));
    for exit in cfg.returns() {
        assert!(
            exit.state()
                .loans()
                .values()
                .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
        );
    }
    let main = &report.functions()[&unit.runtime().entry];
    assert_eq!(
        main.summary().call_uses[0].outcome,
        CallSummaryOutcome::Applied
    );
    let end = main.cfg().returns()[0].state();
    assert_eq!(end.allocations().len(), 8);
    assert!(
        end.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    let count = |f: &VirFunction, run: &[VirTraceEvent]| {
        run.iter()
            .filter(|step| {
                let VirTracePoint::Instruction(i) = step.point else {
                    return false;
                };
                step.function == f.id
                    && matches!(
                        f.blocks
                            .iter()
                            .find(|b| b.id == step.block)
                            .unwrap()
                            .instructions[i as usize]
                            .instruction,
                        I::LoanBeginChecked { .. }
                    )
            })
            .count()
    };
    assert_eq!(count(f, run.trace()), 4);
    for n in [0, 2] {
        let early = source.replace("let limit=8;", &format!("let limit={n};"));
        let v = verify_source(
            &SourceFile::from_text("back.nera", &early),
            Default::default(),
        );
        assert!(v.is_checked());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let run = interpret(unit.runtime()).unwrap();
        let reader = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "reverse")
            .unwrap();
        assert_eq!(count(reader, run.trace()), n);
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    }
}
