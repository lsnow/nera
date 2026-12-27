//! Frozen-rule holdout. The proof uses the inverse (rank) map, not the
//! generator's link edits or the expected values of its assertions.
use super::*;
use multi::{Hole, Step::Replace};
use nera::{verification::costs::SourceCost, verifier::owner_sets::graph as strong};
#[path = "../../../support/deinterleave.rs"]
mod source;
use source::program;

fn rank(i: usize, k: usize) -> usize {
    if i >= k { i } else { i / 2 + (i % 2) * (k / 2) }
}
fn contract(x: &Example, k: usize) -> Spec {
    let nodes = (0..x.owners.len()).map(|i| x.id(i)).collect::<Vec<_>>();
    let holes = (1..k - 1)
        .map(|i| {
            let slot = stamp(nodes[rank(i, k)], READY, Set(LIST), 1);
            Hole {
                first: slot,
                last: slot,
                fill: nodes[i],
            }
        })
        .collect();
    let mut steps = vec![Replace { hook: READY, holes }];
    for hook in [READY, TIMER] {
        for direction in [Forward, Backward] {
            steps.push(Apply {
                hook,
                action: Scan {
                    set: LIST,
                    direction,
                },
            });
        }
    }
    for &id in nodes.iter().rev() {
        steps.extend([remove(READY, id), remove(TIMER, id), Release(id)]);
    }
    Spec {
        hooks: [
            (READY, hook(0, 3, nodes.clone())),
            (TIMER, hook(1, 4, nodes.into_iter().rev().collect())),
        ]
        .into(),
        steps,
    }
}

#[test]
fn equal_samples_do_not_make_an_unstable_permutation_or_duplicate_fill_valid() {
    let x = Example::new(&program(7, 6));
    let first = x.first(|op| matches!(op, I::Store { .. }));
    for duplicate in [false, true] {
        let mut s = contract(&x, 6);
        let Replace { holes, .. } = &mut s.steps[0] else {
            panic!()
        };
        holes[1].fill = x.id(4);
        if !duplicate {
            holes[3].fill = x.id(2);
        }
        let reason = if duplicate {
            F::Context(0)
        } else {
            F::Chain(Chain::Write(first))
        };
        assert_eq!(verify(&x, &s), Err(reason));
    }
    let mut stale = contract(&x, 6);
    // Reordering does not change membership. The old link observations
    // expire immediately, but this membership only expires after unlink.
    let claim = Require(stamp(x.id(2), READY, Set(LIST), 1));
    stale.steps.insert(1, claim.clone());
    verify(&x, &stale).unwrap();
    let i = stale
        .steps
        .iter()
        .position(|step| *step == remove(READY, x.id(2)))
        .unwrap();
    stale.steps.insert(i + 1, claim);
    assert!(matches!(
        verify(&x, &stale),
        Err(F::Fields(Field::Stale { .. }))
    ));
    let mut missing = contract(&x, 6);
    assert_eq!(
        missing.steps.remove(missing.steps.len() - 2),
        remove(TIMER, x.id(0))
    );
    assert_eq!(
        verify(&x, &missing),
        Err(F::Fields(Field::Outstanding(
            x.drop_site(0),
            stamp(x.id(0), TIMER, Set(LIST), 1)
        )))
    );
}

#[test]
fn a_repaired_frame_or_repeated_store_cannot_reuse_a_clean_edit() {
    let src = program(7, 6);
    let clean = Example::new(&src);
    for (extra, skip) in [("x2.older=nil; x2.older=p1; ", 0), ("x0.next=p2; ", 1)] {
        let x = Example::new(&src.replacen("x0.next=p2;", &format!("{extra}x0.next=p2;"), 1));
        let s = contract(&x, 6);
        let site = x
            .instructions()
            .zip(&x.sites)
            .filter_map(|(op, &site)| matches!(op, I::Store { .. }).then_some(site))
            .nth(skip)
            .unwrap();
        assert_eq!(verify(&x, &s), Err(F::Chain(Chain::Write(site))));
        assert_eq!(
            replay(&x.v, x.f, &clean.plan, &mut LogicBudget::default()),
            Err(ReplayError::Binding)
        );
    }
}

#[test]
fn every_record_belongs_once_at_its_original_site() {
    let x = Example::new(&program(7, 6));
    let check = |plan: &Plan| replay(&x.v, x.f, plan, &mut LogicBudget::default());
    let mut tape = x.plan.clone();
    let last = tape.steps.pop().unwrap();
    assert_eq!(check(&tape), Err(ReplayError::Missing(last.site)));
    tape.steps.push(last.clone());
    tape.steps.push(last.clone());
    assert_eq!(check(&tape), Err(ReplayError::Unexpected(last.site)));
    tape.steps.pop();
    let expected = tape.steps[0].site;
    let actual = tape.steps[1].site;
    assert_ne!(expected, actual);
    tape.steps.swap(0, 1);
    assert_eq!(
        check(&tape),
        Err(ReplayError::WrongSite { expected, actual })
    );
    assert_eq!(check(&x.plan).unwrap().steps, 130);
}

// Each input index in each of the four actual scans must land at its
// stipulated rank, including every untouched suffix node and both ends.
fn audit(x: &Example, k: usize, c: &Checked) {
    let n = x.owners.len();
    let [proof] = c.replacements.as_slice() else {
        panic!()
    };
    assert_eq!(
        (
            proof.input.owners.len(),
            proof.input.facts.len(),
            proof.delta.flows.len()
        ),
        (n, 4 * n, k)
    );
    assert_eq!(proof.delta.frame, (k..n).map(|i| x.id(i)).collect());
    assert_eq!(
        proof
            .delta
            .flows
            .iter()
            .map(|f| f.source)
            .collect::<std::collections::BTreeSet<_>>(),
        (0..k).map(|i| x.id(i)).collect()
    );
    let writes = 2 * (k - 1);
    assert_eq!(proof.delta.accesses.len(), writes);
    let invalidated = (0..k - 1)
        .flat_map(|i| {
            [
                (x.id(i), VirFieldId::new(3)),
                (x.id(i + 1), VirFieldId::new(0)),
            ]
        })
        .collect();
    assert_eq!(proof.delta.invalidated, invalidated);
    for flow in &proof.delta.flows {
        let old = &proof.input.owners[&flow.source];
        let dest = flow.destination.as_ref().unwrap();
        assert_eq!(old.carrier, dest.carrier);
        assert_eq!(old.groups, dest.groups);
    }
    let scans = c
        .actions
        .iter()
        .filter_map(|(h, a)| match a {
            Observation::Scanned { nodes, .. } => Some((*h, nodes)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(scans.len(), 4);
    for (j, (h, nodes)) in scans.into_iter().enumerate() {
        assert_eq!((h, nodes.len()), (if j < 2 { READY } else { TIMER }, n));
        for i in 0..n {
            let r = if j < 2 { rank(i, k) } else { n - 1 - i };
            assert_eq!(nodes[if j % 2 == 0 { r } else { n - 1 - r }], x.id(i));
        }
    }
    assert_eq!(c.reclaimed.len(), n);
    for (i, r) in (0..n).rev().zip(&c.reclaimed) {
        assert_eq!((r.node, r.site), (x.id(i), x.drop_site(i)));
        assert_eq!(r.hooks[&TIMER], stamp(x.id(i), TIMER, Loose, 2));
        assert_eq!(r.hooks[&READY], stamp(x.id(i), READY, Loose, 2));
    }
    assert_eq!(x.run(), (0..n).rev().collect::<Vec<_>>());
}

#[test]
fn stable_channels_and_untouched_suffix_have_different_cost_axes() {
    for (n, k) in [
        (6, 6),
        (7, 6),
        (8, 6),
        (9, 6),
        (10, 6),
        (9, 8),
        (10, 4),
        (8, 4),
        (8, 8),
        (7, 4),
    ] {
        let file = SourceFile::from_text("samples.nera", program(n, k));
        let syntax = SourceCost::parse(&file, false).unwrap();
        assert_eq!((syntax.asserts, syntax.annotation_lines), (4 * n, 0));
        let (v, base) = measure(|| verify_source(&file, Default::default()));
        let (x, prep) = measure(|| Example::from_preview(v));
        let body = &x.v.verification().unwrap().functions()[&x.f];
        assert!(body.is_verified() && body.summary().audit_complete);
        assert_eq!(body.summary().state, SummaryState::Closed);
        assert!(
            x.v.verification()
                .unwrap()
                .trust_report()
                .entries()
                .is_empty()
        );
        let s = contract(&x, k);
        let (g, graph) = measure(|| {
            strong::check(&x.v, x.f, &x.plan, &[], &mut LogicBudget::default()).unwrap()
        });
        let (result, m) = measure(|| verify(&x, &s));
        assert_eq!(
            (base.programs, prep.programs, graph.programs, m.programs),
            (1, 0, 0, 0)
        );
        let counts = g
            .observations
            .iter()
            .filter_map(|(_, e)| match e {
                strong::Observation::Removed { checked_cells, .. } => Some(*checked_cells),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(counts, (1..=n).rev().map(|i| 4 * i).collect::<Vec<_>>());
        let r = &g.partition.replay;
        let work = &base.work;
        let states = body
            .cfg()
            .block(x.sites[0].block().unwrap())
            .unwrap()
            .instruction_states()
            .unwrap()
            .len();
        eprintln!(
            "sample n={n} k={k} lines={} stmts={} checks={} queries={}/{} solver={} states={states} vir={} steps={} replay={} graph={} multi={:?} ns={},{},{},{}",
            syntax.code_lines,
            syntax.statements,
            x.v.counts().unwrap().total(),
            body.cfg().relation_queries().len(),
            work.journal_queries,
            work.difference_queries,
            r.instructions,
            r.steps,
            r.logic_steps,
            g.logic_steps,
            result
                .as_ref()
                .map(|c| (c.partition.logic_steps, c.logic_steps, c.uses.len())),
            base.elapsed.as_nanos(),
            prep.elapsed.as_nanos(),
            graph.elapsed.as_nanos(),
            m.elapsed.as_nanos()
        );
        if n == 10 {
            assert_eq!(result, Err(F::Chain(Chain::Partition(E::Budget))));
            continue;
        }
        let c = result.unwrap();
        assert_eq!(c.partition.replay, *r);
        assert_eq!(
            (
                states,
                work.cfg_attempts,
                work.block_visits,
                work.difference_queries
            ),
            (r.instructions, 1, 1, 0)
        );
        let runtime = x.v.validated_unit().unwrap().resolve().unwrap();
        assert_eq!(
            interpret(runtime.runtime()).unwrap().steps(),
            r.instructions as u64 + 1
        );
        audit(&x, k, &c);
        if (n, k) == (7, 6) {
            assert_eq!(
                (c.logic_steps, c.uses.len(), g.logic_steps),
                (2818, 66, 1747)
            );
            for short in [0, 1] {
                let mut b = LogicBudget::default();
                b.charge(MAX_SUBSTITUTION_NODES - c.logic_steps + short)
                    .unwrap();
                let got = multi::check(&x.v, x.f, &x.plan, &s, &mut b);
                if short == 0 {
                    assert_eq!(got, Ok(c.clone()));
                } else {
                    assert_eq!(got, Err(F::Chain(Chain::Partition(E::Budget))));
                }
            }
        }
    }
}
