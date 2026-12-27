//! Holdout: trade unequal interior runs, keeping a separate age queue.
//! No verifier or planner operation knows about a swap or about jobs.
use super::*;
use nera::verifier::{
    owner_sets::graph as strong, relation::audit::RelationReplayCache, summary::audit::SummaryAudit,
};
use range_exchange::{PAIR, fused, singles};
#[path = "exchange/joint.rs"]
mod joint;

const AGE: [usize; 7] = [0, 4, 5, 1, 2, 3, 6];
const OTHER: u32 = 1;
fn exchange(x: &Example, separate: bool) -> Spec {
    let [a, b, c, d, e, f, g] = [0, 1, 2, 3, 4, 5, 6].map(|i| x.id(i));
    let mut run = hook(0, 3, vec![a, b, c, d]);
    run.initial.chains.insert(OTHER, vec![e, f, g]);
    let timer = hook(1, 4, AGE.map(|i| x.id(i)).to_vec());
    let mut s = Spec {
        hooks: [(READY, run), (TIMER, timer)].into(),
        steps: vec![],
    };
    let shift = |from, first, last, to, before| Apply {
        hook: READY,
        action: Splice {
            from: Set(from),
            first,
            last,
            to: Set(to),
            before: Some(before),
        },
    };
    if separate {
        s.steps
            .extend([shift(LIST, b, b, OTHER, f), shift(LIST, c, c, OTHER, f)]);
    } else {
        s.steps.push(shift(LIST, b, c, OTHER, f));
    }
    s.steps.push(shift(OTHER, f, f, LIST, d));
    for (hook, set) in [(READY, LIST), (READY, OTHER), (TIMER, LIST)] {
        for direction in [Forward, Backward] {
            s.steps.push(Apply {
                hook,
                action: Scan { set, direction },
            });
        }
    }
    for i in AGE {
        let node = x.id(i);
        let from = Set(if [0, 5, 3].contains(&i) { LIST } else { OTHER });
        s.steps.extend([
            Apply {
                hook: READY,
                action: Splice {
                    from,
                    first: node,
                    last: node,
                    to: Loose,
                    before: None,
                },
            },
            remove(TIMER, node),
            Release(node),
        ]);
    }
    s
}

// Independent oracle from all actual loaded addresses, keyed by allocation
// ordinal and byte offset. No edits may intervene between the 28 reads.
fn orders(x: &Example, edits: usize) {
    let mut actual = std::collections::BTreeMap::new();
    let writes = x
        .instructions()
        .take_while(|op| !matches!(op, I::Load { .. }))
        .filter(|op| matches!(op, I::Store { .. }))
        .count();
    assert_eq!(writes, edits);
    let cfg = x.v.verification().unwrap().functions()[&x.f].cfg();
    let states = cfg
        .block(x.sites[0].block().unwrap())
        .unwrap()
        .instruction_states()
        .unwrap();
    let index = |p: AbstractPointer| {
        (0..7)
            .find(|&i| p.provenance() == AbstractProvenance::Known(x.id(i)))
            .unwrap()
    };
    for (i, op) in x.instructions().enumerate() {
        if !actual.is_empty() && actual.len() < 28 {
            assert!(matches!(
                op,
                I::Load { .. }
                    | I::PointerCompare { .. }
                    | I::Check { .. }
                    | I::FieldAddress { .. }
                    | I::Constant { .. }
            ));
        }
        let I::Load {
            pointer, result, ..
        } = op
        else {
            continue;
        };
        let Some(AbstractValue::Pointer(src)) = states[i - 1].value(*pointer) else {
            panic!()
        };
        let Some(AbstractValue::Pointer(dst)) = states[i].value(result.id) else {
            panic!()
        };
        let key = (index(*src), src.offset_bytes().exact_value().unwrap());
        let target = (!dst.is_exact_null()).then(|| {
            assert_eq!(dst.offset_bytes().exact_value(), Some(0));
            index(*dst)
        });
        assert!(actual.insert(key, target).is_none());
    }
    assert_eq!(actual.len(), 28);
    for (nodes, left, right) in [
        (&[0, 5, 3][..], 0, 24),
        (&[4, 1, 2, 6], 0, 24),
        (&AGE, 8, 32),
    ] {
        for (i, &node) in nodes.iter().enumerate() {
            assert_eq!(actual[&(node, left)], nodes[..i].last().copied());
            assert_eq!(actual[&(node, right)], nodes.get(i + 1).copied());
        }
    }
    assert_eq!(x.run(), AGE);
}

#[test]
fn exchanging_two_for_one_preserves_the_independent_order_and_each_cleanup() {
    for (src, separate, edits) in [
        (singles(), true, 18),
        (PAIR.to_owned(), false, 12),
        (fused(), false, 8),
    ] {
        let (v, base) =
            measure(|| verify_source(&SourceFile::from_text("jobs.nera", src), Default::default()));
        assert_eq!(base.programs, 1);
        let (x, proposal) = measure(|| Example::from_preview(v));
        assert_eq!(proposal.programs, 0);
        let proof = x.v.verification().unwrap();
        let body = &proof.functions()[&x.f];
        assert!(proof.trust_report().entries().is_empty());
        assert!(body.is_verified() && body.summary().audit_complete);
        assert_eq!(body.summary().state, SummaryState::Closed);
        orders(&x, edits);
        let s = exchange(&x, separate);
        let (graph, edges) = measure(|| {
            strong::check(&x.v, x.f, &x.plan, &[], &mut LogicBudget::default()).unwrap()
        });
        let (result, fields) = measure(|| verify(&x, &s));
        assert_eq!((edges.programs, fields.programs), (0, 0));
        let removed = graph
            .observations
            .iter()
            .filter_map(|(_, event)| match event {
                strong::Observation::Removed {
                    vertex,
                    checked_cells,
                    ..
                } => Some((*vertex, *checked_cells)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            removed,
            AGE.into_iter()
                .enumerate()
                .map(|(i, j)| (x.id(j), 4 * (7 - i)))
                .collect::<Vec<_>>()
        );
        let r = graph.partition.replay;
        let expected = match edits {
            18 => (327, 132, 461, 1704, 30, Some((1169, 2247))),
            12 => (315, 126, 443, 1656, 29, Some((1133, 2156))),
            8 => (307, 122, 431, 1624, 29, None),
            _ => unreachable!(),
        };
        assert_eq!(
            (
                r.instructions,
                r.steps,
                r.logic_steps,
                graph.logic_steps,
                s.steps.len(),
                result
                    .as_ref()
                    .ok()
                    .map(|o| (o.partition.logic_steps, o.logic_steps))
            ),
            expected
        );
        eprintln!(
            "exchange {edits} checks={} journal={} vir={} steps={} replay={} graph={} spec={} partition={:?} multi={:?} base_ns={} prepare_ns={} graph_ns={} multi_attempt_ns={}",
            x.v.counts().unwrap().total(),
            base.work.journal_queries,
            r.instructions,
            r.steps,
            r.logic_steps,
            graph.logic_steps,
            s.steps.len(),
            result.as_ref().ok().map(|o| o.partition.logic_steps),
            result.as_ref().ok().map(|o| o.logic_steps),
            base.elapsed.as_nanos(),
            proposal.elapsed.as_nanos(),
            edges.elapsed.as_nanos(),
            fields.elapsed.as_nanos()
        );
        if edits == 8 {
            // Valid endpoint, but no first closed splice. Do not silently
            // choose a weaker check or pretend the staged proof succeeded.
            let first = x.first(|i| matches!(i, I::Store { .. }));
            assert_eq!(result, Err(F::Chain(Chain::Write(first))));
            assert_eq!(
                verify(&x, &exchange(&x, true)),
                Err(F::Chain(Chain::Write(first)))
            );
            continue;
        }
        let got = result.unwrap();
        assert_eq!(got.partition.replay, r);
        assert_eq!(got.uses.len(), edits + 28 + 22);
        let seen = got
            .actions
            .iter()
            .filter_map(|(hook, o)| match o {
                Observation::Scanned { nodes, .. } => Some((*hook, nodes.clone())),
                _ => None,
            })
            .collect::<Vec<_>>();
        let expected = [
            (READY, &[0, 5, 3][..]),
            (READY, &[4, 1, 2, 6]),
            (TIMER, &AGE),
        ]
        .into_iter()
        .flat_map(|(hook, list)| {
            let ids = list.iter().map(|&i| x.id(i)).collect::<Vec<_>>();
            [(hook, ids.clone()), (hook, ids.into_iter().rev().collect())]
        })
        .collect::<Vec<_>>();
        assert_eq!(seen, expected);
        assert_eq!(got.reclaimed.len(), 7);
        for (i, receipt) in AGE.into_iter().zip(&got.reclaimed) {
            assert_eq!(receipt.site, x.drop_site(i));
            assert_eq!(receipt.hooks[&TIMER], stamp(x.id(i), TIMER, Loose, 2));
            assert_eq!(
                receipt.hooks[&READY],
                stamp(
                    x.id(i),
                    READY,
                    Loose,
                    if [1, 2, 5].contains(&i) { 3 } else { 2 }
                )
            );
        }
        for less in [0, 1] {
            let mut b = LogicBudget::default();
            b.charge(MAX_SUBSTITUTION_NODES - got.logic_steps + less)
                .unwrap();
            let checked = multi::check(&x.v, x.f, &x.plan, &s, &mut b);
            if less == 0 {
                assert_eq!(checked.unwrap(), got)
            } else {
                assert_eq!(checked, Err(F::Chain(Chain::Partition(E::Budget))))
            }
        }
    }
}

#[test]
fn matching_all_final_links_and_all_frees_does_not_establish_the_intermediate_frame() {
    let src = PAIR.replace("a.next=pd;", "b.newer=pa; b.newer=pc; a.next=pd;");
    let x = Example::new(&src);
    orders(&x, 14);
    strong::check(&x.v, x.f, &x.plan, &[], &mut LogicBudget::default()).unwrap();
    let first = x.first(|i| matches!(i, I::Store { .. }));
    assert_eq!(
        verify(&x, &exchange(&x, false)),
        Err(F::Chain(Chain::Write(first)))
    );
    let good = Example::new(PAIR);
    let mut s = exchange(&good, false);
    // The last job has no remaining physical links, but is still in the age queue.
    s.steps.remove(s.steps.len() - 2);
    assert_eq!(
        verify(&good, &s),
        Err(F::Fields(Field::Outstanding(
            good.drop_site(6),
            stamp(good.id(6), TIMER, Set(LIST), 1)
        )))
    );
}

#[test]
fn safety_replay_and_resource_replay_have_separate_complete_inputs() {
    let mut x = Example::new(PAIR);
    let s = exchange(&x, false);
    let report = x.v.verification().unwrap();
    let mut audit = SummaryAudit::from_report(report);
    assert!(audit.memory_checked && audit.trust.entries().is_empty());
    let unit = x.v.validated_unit().unwrap().resolve().unwrap();
    let (cache, m) = measure(|| RelationReplayCache::new(&unit, x.v.config()).unwrap());
    assert_eq!(m.programs, 1);
    assert!(cache.accepts_summary_audit(&audit));
    let last = audit.functions[0].requirements.pop().unwrap();
    assert!(!cache.accepts_summary_audit(&audit));
    verify(&x, &s).unwrap();
    audit.functions[0].requirements.push(last);
    let step = x.plan.steps.pop().unwrap();
    assert!(matches!(step.rule, Rule::Return { .. }));
    assert_eq!(
        verify(&x, &s),
        Err(F::Chain(Chain::Partition(E::Replay(ReplayError::Missing(
            step.site
        )))))
    );
    assert!(cache.accepts_summary_audit(&audit));
    x.plan.steps.push(step);
    verify(&x, &s).unwrap();
}
