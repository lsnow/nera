use super::*;
use multi_link::{TASKS, borrowed, reordered};
use nera::verifier::owner_sets::{
    access::Mode,
    chains::{
        Action::{Scan, Splice},
        Direction::{Backward, Forward},
        Failure as Chain, Lists, Observation,
        multi::{
            self, Checked, Failure as F, Hook, Spec, Step,
            Step::{Apply, Release, Require},
        },
    },
    fields::{Failure as Field, Stamp},
};
#[path = "multi/deinterleave.rs"]
mod deinterleave;
#[path = "multi/errors.rs"]
mod errors;
#[path = "multi/exchange.rs"]
mod exchange;
#[path = "multi/loans.rs"]
mod loans;
const READY: u32 = 4;
const TIMER: u32 = 12;
// List names can even coincide with the owner pool and across hooks.
const LIST: u32 = 0;
fn remove(hook: u32, node: Id) -> Step {
    Apply {
        hook,
        action: Splice {
            from: Set(LIST),
            first: node,
            last: node,
            to: Loose,
            before: None,
        },
    }
}
fn stamp(node: Id, hook: u32, place: Place, revision: usize) -> Stamp {
    Stamp {
        node,
        hook,
        place,
        revision,
    }
}
fn hook(prev: u32, next: u32, nodes: Vec<Id>) -> Hook {
    Hook {
        prev: VirFieldId::new(prev),
        next: VirFieldId::new(next),
        initial: Lists {
            chains: [(LIST, nodes)].into(),
            ..Default::default()
        },
    }
}
fn spec(x: &Example) -> Spec {
    let [a, b, c] = [0, 1, 2].map(|i| x.id(i));
    Spec {
        hooks: [
            (READY, hook(0, 4, vec![a, b, c])),
            (TIMER, hook(3, 1, vec![c, b, a])),
        ]
        .into(),
        steps: vec![
            remove(READY, b),
            Require(stamp(b, READY, Loose, 2)),
            Require(stamp(b, TIMER, Set(LIST), 1)),
            Apply {
                hook: TIMER,
                action: Scan {
                    set: LIST,
                    direction: Forward,
                },
            },
            Apply {
                hook: READY,
                action: Splice {
                    from: Loose,
                    first: b,
                    last: b,
                    to: Set(LIST),
                    before: Some(a),
                },
            },
            Require(stamp(b, READY, Set(LIST), 3)),
            remove(TIMER, b),
            Apply {
                hook: READY,
                action: Scan {
                    set: LIST,
                    direction: Backward,
                },
            },
            remove(READY, b),
            Release(b),
            Apply {
                hook: READY,
                action: Scan {
                    set: LIST,
                    direction: Forward,
                },
            },
            Apply {
                hook: TIMER,
                action: Scan {
                    set: LIST,
                    direction: Forward,
                },
            },
            remove(READY, a),
            remove(TIMER, a),
            Release(a),
            remove(READY, c),
            remove(TIMER, c),
            Release(c),
        ],
    }
}
#[test]
fn physical_field_steps_preserve_the_other_groups_and_all_retirements() {
    use nera::verifier::{algebra, proof::physical::Target};
    for text in [TASKS.to_owned(), reordered()] {
        let x = Example::new(&text);
        let s = spec(&x);
        let old = algebra::hooks(&x.v, x.f, &x.plan, &s, &mut LogicBudget::default()).unwrap();
        let t = Target::Fields {
            plan: &x.plan,
            spec: &s,
        };
        let (d, j) = super::super::physical::audited(&x.v, x.f, t, Some(&old));
        assert_eq!(j.steps().len(), 18);
        assert_eq!(j.logic_steps(), old.logic_steps + 520);
        let run = |d: &nera::verifier::proof::physical::Derivation| {
            nera::verifier::proof::physical::check(&x.v, x.f, t, d, &mut LogicBudget::default())
        };
        use nera::verifier::{algebra::Failure as A, proof::physical::Failure as P};
        let mut bad = d.clone();
        bad.steps[0].delta.accesses[0].range = ByteRange::new(0, 40).unwrap();
        assert!(matches!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Range(_)
            })
        ));
        let mut bad = d.clone();
        bad.steps[0].delta.invalidated.clear();
        assert_eq!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Effect
            })
        );
        let mut bad = d.clone();
        let (stamp, _, _) = bad.steps[0].delta.accesses[0].field.as_mut().unwrap();
        stamp.revision = 0;
        assert!(matches!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Generation
            })
        ));
        let mut bad = d.clone();
        bad.steps[0].delta.flows[0]
            .destination
            .as_mut()
            .unwrap()
            .groups
            .remove(&TIMER)
            .unwrap();
        assert!(matches!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Destination(_)
            })
        ));
        let mut bad = d.clone();
        let last = bad.steps[17].delta.flows.pop().unwrap();
        assert_eq!(
            run(&bad),
            Err(P::Step {
                index: 17,
                reason: A::Source(last.source)
            })
        );
        assert_eq!(run(&d), Ok(j));
    }
}

#[test]
fn physical_owner_store_observes_real_loans_and_invalidates_even_an_equal_link() {
    use nera::verifier::{
        algebra::Failure as A,
        proof::physical::{self as p, Failure as P, Target},
    };
    for (write, start) in [("a.key=42;", 16), ("a.timer_next=nil;", 8)] {
        let text = borrowed(TASKS).replace("*left=nil;", &format!("{write} *left=nil;"));
        let x = Example::new(&text);
        let mut ops = x.instructions().zip(&x.sites);
        let mut loan = || {
            ops.find(|(op, _)| matches!(op, I::LoanBegin { .. } | I::LoanBeginChecked { .. }))
                .unwrap()
        };
        loan();
        loan();
        let (_, &site) = ops
            .find(|(op, _)| matches!(op, I::Write { .. } | I::Store { .. }))
            .unwrap();
        let t = Target::Store(site);
        let (d, j) = super::super::physical::audited(&x.v, x.f, t, None);
        assert_eq!(j.logic_steps(), if start == 16 { 606 } else { 611 });
        let (before, after) = &j.endpoints()[0];
        assert_eq!(before, after);
        assert_eq!(before.loans.len(), 2);
        let delta = &d.steps[0].delta;
        assert_eq!(
            delta.accesses[0].range,
            ByteRange::new(start, start + 8).unwrap()
        );
        let id = x.id(0);
        let run = |d: &p::Derivation| p::check(&x.v, x.f, t, d, &mut LogicBudget::default());
        let mut bad = d.clone();
        if start == 16 {
            bad.steps[0].delta.accesses[0].range = ByteRange::new(16, 25).unwrap();
            assert_eq!(
                run(&bad),
                Err(P::Step {
                    index: 0,
                    reason: A::Borrowed(id)
                })
            );
        } else {
            assert_eq!(before.facts.len(), 1);
            assert_eq!(
                delta.invalidated.iter().copied().collect::<Vec<_>>(),
                [(id, VirFieldId::new(1))]
            );
            bad.steps[0].delta.invalidated.clear();
            assert_eq!(
                run(&bad),
                Err(P::Step {
                    index: 0,
                    reason: A::Effect
                })
            );
        }
        let mut bad = d.clone();
        bad.steps[0].delta.flows[0].destination = None;
        assert_eq!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Borrowed(id)
            })
        );
        let mut bad = d.clone();
        bad.steps[0].delta.accesses.clear();
        bad.steps[0].delta.invalidated.clear();
        assert_eq!(
            run(&bad),
            Err(P::Step {
                index: 0,
                reason: A::Effect
            })
        );
    }
}

#[test]
fn algebra_tracks_each_field_duty_without_copying_the_cleanup_owner() {
    use nera::verifier::algebra;
    for (src, units) in [(TASKS.to_owned(), 2240), (reordered(), 2246)] {
        let x = Example::new(&src);
        let s = spec(&x);
        let report = super::super::algebra::exact(|b| algebra::hooks(&x.v, x.f, &x.plan, &s, b));
        assert_eq!((report.steps.len(), report.logic_steps), (18, units));
        assert_eq!(
            report
                .steps
                .iter()
                .map(|s| s.delta.accesses.len())
                .sum::<usize>(),
            26
        );
        let actual = report
            .steps
            .iter()
            .filter_map(|s| match s.at {
                algebra::Boundary::Reclaimed { site, .. } => Some(site),
                _ => None,
            })
            .collect::<Vec<_>>();
        let expected = x
            .instructions()
            .zip(&x.sites)
            .filter_map(|(op, &site)| matches!(op, I::Free { .. }).then_some(site))
            .collect::<Vec<_>>();
        assert_eq!(actual, expected);
        let start = &report.steps[0];
        let after = &report.steps[1];
        assert_eq!((start.input.owners.len(), start.input.facts.len()), (3, 12));
        assert_eq!(start.delta.invalidated.len(), 4);
        assert!(after.delta.flows.is_empty());
        let b = x.id(1);
        assert_eq!(
            after.input.owners[&b].groups[&READY].stamp,
            stamp(b, READY, Loose, 2)
        );
        assert_eq!(
            start.input.owners[&b].groups[&TIMER],
            after.input.owners[&b].groups[&TIMER]
        );
        assert_eq!(
            report
                .steps
                .iter()
                .flat_map(|s| &s.delta.flows)
                .filter(|f| f.destination.is_none())
                .map(|f| f.source)
                .collect::<Vec<_>>(),
            [b, x.id(0), x.id(2)]
        );
    }
}
fn verify(x: &Example, s: &Spec) -> Result<Checked, F> {
    multi::check(&x.v, x.f, &x.plan, s, &mut LogicBudget::default())
}
#[test]
fn equivalent_write_order_and_interleaved_layout_follow_actual_fields() {
    let original = Example::new(TASKS);
    let permuted = Example::new(&reordered());
    let s = spec(&permuted);
    verify(&permuted, &s).unwrap();
    assert_eq!(permuted.run(), original.run());
    assert_eq!(
        multi::check(
            &permuted.v,
            permuted.f,
            &original.plan,
            &s,
            &mut LogicBudget::default()
        ),
        Err(F::Chain(Chain::Partition(E::Replay(ReplayError::Binding))))
    );
    let renamed=TASKS.replace("ready_prev:ptr<Task>, timer_next:ptr<Task>,\n    key:u64,\n    timer_prev:ptr<Task>, ready_next:ptr<Task>,","timer_prev:ptr<Task>, ready_next:ptr<Task>, key:u64, ready_prev:ptr<Task>, timer_next:ptr<Task>,").replace("ready_","alpha_").replace("timer_","beta_");
    let y = Example::new(&renamed);
    let mut s = spec(&y);
    assert!(matches!(verify(&y, &s), Err(F::Chain(Chain::Initial(..)))));
    for (hook, prev, next) in [(READY, 3, 1), (TIMER, 0, 4)] {
        let h = s.hooks.get_mut(&hook).unwrap();
        h.prev = VirFieldId::new(prev);
        h.next = VirFieldId::new(next);
    }
    let r = verify(&y, &s).unwrap();
    assert_eq!(r.uses[0].range.start(), 8);
    assert_eq!(r.uses[0].stamp.hook, READY);
    assert_eq!(y.run(), [1, 0, 2]);
}

#[test]
fn two_orders_edit_the_same_task_and_release_each_complete_owner_only_once() {
    let x = Example::new(TASKS);
    let [a, b, c] = [0, 1, 2].map(|i| x.id(i));
    let s = spec(&x);
    let (result, cost) = measure(|| verify(&x, &s));
    assert_eq!(cost.programs, 0);
    let r = result.unwrap();
    let scans = r
        .actions
        .iter()
        .filter_map(|(hook, o)| match o {
            Observation::Scanned { nodes, .. } => Some((*hook, nodes.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        scans,
        [
            (TIMER, vec![c, b, a]),
            (READY, vec![c, a, b]),
            (READY, vec![a, c]),
            (TIMER, vec![c, a])
        ]
    );
    let changes = r
        .partition
        .events
        .iter()
        .filter_map(|(_, ev)| match ev {
            Event::Changed {
                from,
                to,
                revisions,
            } => Some((*from, *to, revisions.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        changes,
        [
            (Loose, Set(0), [(a, 1), (b, 1), (c, 1)].into()),
            (Set(0), Loose, [(b, 2)].into()),
            (Set(0), Loose, [(a, 2)].into()),
            (Set(0), Loose, [(c, 2)].into())
        ]
    );
    assert_eq!(r.uses.len(), 26);
    for op in &r.uses {
        let (hook, start) = match op.field.index() {
            0 => (READY, 0),
            4 => (READY, 32),
            1 => (TIMER, 8),
            3 => (TIMER, 24),
            _ => panic!(),
        };
        assert_eq!(
            (op.stamp.hook, op.range.start(), op.range.end()),
            (hook, start, start + 8)
        );
    }
    let reads = r
        .uses
        .iter()
        .filter(|op| op.stamp.node == b && op.mode == Mode::Read)
        .map(|op| op.stamp)
        .collect::<Vec<_>>();
    assert_eq!(
        reads,
        [stamp(b, TIMER, Set(0), 1), stamp(b, READY, Set(0), 3)]
    );
    for (i, retired) in [1, 0, 2].into_iter().zip(&r.reclaimed) {
        assert_eq!((retired.node, retired.site), (x.id(i), x.drop_site(i)));
        assert_eq!(
            retired.hooks[&READY],
            stamp(x.id(i), READY, Loose, if i == 1 { 4 } else { 2 })
        );
        assert_eq!(retired.hooks[&TIMER], stamp(x.id(i), TIMER, Loose, 2));
    }
    let released = r
        .partition
        .events
        .iter()
        .filter_map(|(_, ev)| match ev {
            Event::Released { id, binding } => Some((*id, *binding)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        released,
        [(b, x.owners[1]), (a, x.owners[0]), (c, x.owners[2])]
    );
    assert_eq!(x.run(), [1, 0, 2]);
    let replay = r.partition.replay;
    assert_eq!(
        (
            replay.instructions,
            replay.steps,
            replay.logic_steps,
            r.partition.logic_steps,
            r.logic_steps
        ),
        (131, 54, 187, 388, 745)
    );
    for missing in [0, 1] {
        let mut budget = LogicBudget::default();
        budget
            .charge(MAX_SUBSTITUTION_NODES - r.logic_steps + missing)
            .unwrap();
        let result = multi::check(&x.v, x.f, &x.plan, &s, &mut budget);
        if missing == 0 {
            assert_eq!(result.unwrap(), r)
        } else {
            assert_eq!(result, Err(F::Chain(Chain::Partition(E::Budget))))
        }
    }
}
