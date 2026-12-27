//! The same input and retirement suffix as both staged histories, with a
//! different, simultaneous relation on original intervals.
use super::*;
use multi::{Hole, Step::Replace};
use nera::verifier::algebra;
use std::collections::BTreeSet;

fn hole(set: u32, first: Id, last: Id, fill: Id) -> Hole {
    Hole {
        first: stamp(first, READY, Set(set), 1),
        last: stamp(last, READY, Set(set), 1),
        fill,
    }
}
fn joint(x: &Example) -> Spec {
    let mut s = exchange(x, false);
    let [b, c, f] = [1, 2, 5].map(|i| x.id(i));
    s.steps.splice(
        ..2,
        [Replace {
            hook: READY,
            holes: vec![hole(LIST, b, c, f), hole(OTHER, f, f, b)],
        }],
    );
    s
}
fn reversed() -> String {
    fused()
        .replace(
            "a.next=pf; f.prev=pa; f.next=pd; d.prev=pf;",
            "g.prev=pc; c.next=pg; b.prev=pe; e.next=pb;",
        )
        .replace(
            "e.next=pb; b.prev=pe; c.next=pg; g.prev=pc;",
            "d.prev=pf; f.next=pd; f.prev=pa; a.next=pf;",
        )
}
#[test]
fn eight_writes_replace_both_runs_once_in_either_order() {
    for source in [fused(), reversed()] {
        let x = Example::new(&source);
        orders(&x, 8);
        let s = joint(&x);
        let (checked, cost) = measure(|| verify(&x, &s));
        assert_eq!(cost.programs, 0);
        let checked = checked.unwrap();
        assert_eq!(
            (s.steps.len(), checked.uses.len(), checked.actions.len()),
            (28, 58, 20)
        );
        let [proof] = checked.replacements.as_slice() else {
            panic!()
        };
        assert_eq!(proof.at, algebra::Boundary::Local(0));
        assert_eq!((proof.input.owners.len(), proof.input.facts.len()), (7, 28));
        let d = &proof.delta;
        assert_eq!(
            (d.flows.len(), d.accesses.len(), d.invalidated.len()),
            (7, 8, 10)
        );
        let written = d
            .accesses
            .iter()
            .map(|a| {
                let (stamp, field, site) = a.field.unwrap();
                assert_eq!(
                    (stamp.node, stamp.hook, stamp.revision),
                    (a.allocation, READY, 1)
                );
                assert_eq!(a.mode, Mode::Write);
                assert_eq!(proof.input.facts[&(stamp.node, field)].range, a.range);
                site
            })
            .collect::<Vec<_>>();
        assert_eq!(
            written,
            x.instructions()
                .zip(&x.sites)
                .filter_map(|(op, &site)| matches!(op, I::Store { .. }).then_some(site))
                .take(8)
                .collect::<Vec<_>>()
        );
        for (i, flow) in d.flows.iter().enumerate() {
            let id = x.id(i);
            assert_eq!(flow.source, id);
            let old = &proof.input.owners[&id];
            let new = flow.destination.as_ref().unwrap();
            assert_eq!(old.carrier, new.carrier);
            assert_eq!(old.groups[&TIMER], new.groups[&TIMER]);
            let dest = if [0, 5, 3].contains(&i) { LIST } else { OTHER };
            let moved = [1, 2, 5].contains(&i);
            assert_eq!(
                new.groups[&READY].stamp,
                stamp(id, READY, Set(dest), 1 + usize::from(moved))
            );
        }
        assert_eq!(checked.reclaimed.len(), 7);
        for (&i, r) in AGE.iter().zip(&checked.reclaimed) {
            assert_eq!(r.site, x.drop_site(i));
            assert_eq!(r.hooks[&TIMER], stamp(x.id(i), TIMER, Loose, 2));
            assert_eq!(
                r.hooks[&READY],
                stamp(
                    x.id(i),
                    READY,
                    Loose,
                    2 + usize::from([1, 2, 5].contains(&i))
                )
            );
        }
        assert_eq!(
            checked
                .partition
                .events
                .iter()
                .filter_map(|(_, e)| match e {
                    Event::Released { id, .. } => Some(*id),
                    _ => None,
                })
                .collect::<Vec<_>>(),
            AGE.map(|i| x.id(i))
        );
        assert_eq!(
            (checked.partition.logic_steps, checked.logic_steps),
            (1109, 2640)
        );
        // Collecting full algebra snapshots at every step is a separate,
        // more expensive check than the scoped proof of this one edit.
        assert_eq!(
            algebra::hooks(&x.v, x.f, &x.plan, &s, &mut LogicBudget::default()),
            Err(algebra::Failure::Budget)
        );
        for short in [0, 1] {
            let mut b = LogicBudget::default();
            b.charge(MAX_SUBSTITUTION_NODES - checked.logic_steps + short)
                .unwrap();
            let result = multi::check(&x.v, x.f, &x.plan, &s, &mut b);
            if short == 0 {
                assert_eq!(result.as_ref(), Ok(&checked))
            } else {
                assert_eq!(result, Err(F::Chain(Chain::Partition(E::Budget))))
            }
        }
    }
}

#[test]
fn replacement_is_not_a_fallback_for_any_sequence_with_the_same_final_heap() {
    for src in [PAIR.to_owned(), singles()] {
        let x = Example::new(&src);
        let first = x.first(|i| matches!(i, I::Store { .. }));
        assert_eq!(verify(&x, &joint(&x)), Err(F::Chain(Chain::Write(first))));
    }
    for edit in [
        "a.next=pb; a.next=pf;",
        "a.next=pf; a.next=pf;",
        "b.newer=pa; b.newer=pc; a.next=pf;",
        "b.next=pc; a.next=pf;",
        "a.next=pc; a.next=pf;",
    ] {
        let x = Example::new(&fused().replace("a.next=pf;", edit));
        let bad = x
            .instructions()
            .zip(&x.sites)
            .filter_map(|(op, &site)| matches!(op, I::Store { .. }).then_some(site))
            .nth(usize::from(edit.starts_with("a.next=pf;")))
            .unwrap();
        assert_eq!(
            verify(&x, &joint(&x)),
            Err(F::Chain(Chain::Write(bad))),
            "{edit}"
        );
    }
    // Keep every assertion. Defer the last write past the first load, or
    // interrupt the replacement with a real read of the other hook.
    let delayed = fused()
        .replace("c.next=pg; g.prev=pc;", "c.next=pg;")
        .replace("assert a.next==pf;", "assert a.next==pf; g.prev=pc;");
    let read = fused().replace("f.prev=pa;", "assert b.newer==pc; f.prev=pa;");
    let borrowed = Example::new(
        &fused().replace("f.prev=pa;", "let view=&a.key; assert *view==1; f.prev=pa;"),
    );
    let begin = borrowed.first(|op| matches!(op, I::LoanBegin { .. }));
    assert_eq!(
        verify(&borrowed, &joint(&borrowed)),
        Err(F::Chain(Chain::Missing(begin)))
    );
    for src in [delayed, read] {
        let x = Example::new(&src);
        let first = x.first(|op| matches!(op, I::Load { .. }));
        assert_eq!(verify(&x, &joint(&x)), Err(F::Chain(Chain::Missing(first))));
    }
}

#[test]
fn each_original_hole_and_filling_is_linear_and_bound_to_its_current_stamp() {
    let x = Example::new(&fused());
    let [a, b, c, f] = [0, 1, 2, 5].map(|i| x.id(i));
    for holes in [
        vec![],
        vec![hole(LIST, b, c, f), hole(OTHER, f, f, f)],
        vec![hole(LIST, b, c, f), hole(OTHER, f, f, c)],
        vec![hole(LIST, b, c, a), hole(LIST, a, b, b)],
        vec![hole(LIST, c, b, f), hole(OTHER, f, f, c)],
        vec![hole(LIST, b, c, f), hole(LIST, b, c, b)],
        vec![hole(LIST, b, f, f), hole(OTHER, f, f, b)],
    ] {
        let mut s = joint(&x);
        s.steps[0] = Replace { hook: READY, holes };
        assert_eq!(verify(&x, &s), Err(F::Context(0)));
    }
    let mut wrong = joint(&x);
    let Replace { holes, .. } = &mut wrong.steps[0] else {
        panic!()
    };
    holes[0].last.revision = 2;
    assert!(matches!(
        verify(&x, &wrong),
        Err(F::Fields(Field::Stale { .. }))
    ));
    let mut twice = joint(&x);
    twice.steps.insert(1, twice.steps[0].clone());
    assert_eq!(verify(&x, &twice), Err(F::Context(1)));
    // b, c and f share a key. Cutting just b still leaves a valid permutation
    // of two singletons but cannot justify the actual boundary writes.
    let mut short = joint(&x);
    short.steps[0] = Replace {
        hook: READY,
        holes: vec![hole(LIST, b, b, f), hole(OTHER, f, f, b)],
    };
    assert!(matches!(verify(&x, &short), Err(F::Chain(Chain::Write(_)))));
    let mut reordered = joint(&x);
    let Replace { holes, .. } = &mut reordered.steps[0] else {
        panic!()
    };
    holes.reverse();
    assert_eq!(
        verify(&x, &reordered).unwrap(),
        verify(&x, &joint(&x)).unwrap()
    );
}

#[test]
fn a_joint_delta_never_substitutes_for_the_original_permission_or_skips_a_call() {
    let mut x = Example::new(&fused());
    let s = joint(&x);
    let first = x.first(|op| matches!(op, I::Store { .. }));
    let foreign = x.owners[1].permission;
    let proof = x
        .plan
        .steps
        .iter_mut()
        .find(|s| s.site.location == first)
        .unwrap();
    let site = proof.site;
    let Rule::Use { inputs, .. } = &mut proof.rule else {
        panic!()
    };
    assert_ne!(inputs[0].ssa, foreign);
    inputs[0].ssa = foreign;
    assert_eq!(
        verify(&x, &s),
        Err(F::Chain(Chain::Partition(E::Replay(
            ReplayError::WrongRule(site)
        ))))
    );
    assert!(x.v.is_checked());
    let call = format!(
        "{}\nfn mark()->u64 {{return 1;}}",
        fused().replace("f.prev=pa;", "let k=mark(); assert k==1; f.prev=pa;")
    );
    let v = verify_source(
        &SourceFile::from_text("call.nera", call),
        Default::default(),
    );
    assert!(v.is_checked());
    let runtime = v.validated_unit().unwrap().runtime();
    let main = runtime
        .functions
        .iter()
        .find(|f| f.id == runtime.entry)
        .unwrap();
    assert!(
        main.blocks[0]
            .instructions
            .iter()
            .any(|op| matches!(op.instruction, I::Call { .. }))
    );
    assert_eq!(
        propose(&v, main.id, &mut LogicBudget::default()).err(),
        Some(ReplayError::Unsupported)
    );
}

#[test]
fn a_pure_replacement_of_whole_singletons_changes_membership_without_writing_nulls() {
    let x = Example::new(
        "struct V {p:ptr<V>,q:ptr<V>,} fn main()->u64 {let n=null<V>();let a=alloc<V>(1);let b=alloc<V>(1);a.p=n;a.q=n;b.p=n;b.q=n;free(a);free(b);return 42;}",
    );
    let (a, b) = (x.id(0), x.id(1));
    let mut h = hook(0, 1, vec![a]);
    h.initial.chains.insert(OTHER, vec![b]);
    let mut s = Spec {
        hooks: [(READY, h)].into(),
        steps: vec![Replace {
            hook: READY,
            holes: vec![hole(LIST, a, a, b), hole(OTHER, b, b, a)],
        }],
    };
    for (node, set) in [(a, OTHER), (b, LIST)] {
        s.steps.extend([
            Require(stamp(node, READY, Set(set), 2)),
            Apply {
                hook: READY,
                action: Splice {
                    from: Set(set),
                    to: Loose,
                    first: node,
                    last: node,
                    before: None,
                },
            },
            Release(node),
        ]);
    }
    let checked = verify(&x, &s).unwrap();
    assert!(checked.uses.is_empty());
    let d = &checked.replacements[0].delta;
    assert!(d.accesses.is_empty());
    assert_eq!((d.flows.len(), d.invalidated.len()), (2, 4));
    s.steps[1] = Require(stamp(a, READY, Set(LIST), 1));
    assert!(matches!(
        verify(&x, &s),
        Err(F::Fields(Field::Stale { .. }))
    ));
}

#[test]
fn three_adjacent_holes_share_boundaries_without_rewriting_an_unchanged_link() {
    let src = "struct V {p:ptr<V>,q:ptr<V>,} fn main()->u64 {
        let n=null<V>();let a=alloc<V>(1);let b=alloc<V>(1);let c=alloc<V>(1);
        let pa=&raw mut *a;let pb=&raw mut *b;let pc=&raw mut *c;
        a.p=n;a.q=pb;b.p=pa;b.q=pc;c.p=pb;c.q=n;
        a.q=n;b.p=n;c.q=pa;a.p=pc;
        b.q=n;c.p=n;free(b);c.q=n;a.p=n;free(c);free(a);return 42;}";
    for extra in [false, true] {
        let x = Example::new(&if extra {
            src.replace("a.q=n;", "b.q=pc;a.q=n;")
        } else {
            src.to_owned()
        });
        let [a, b, c] = [0, 1, 2].map(|i| x.id(i));
        let mut s = Spec {
            hooks: [(READY, hook(0, 1, vec![a, b, c]))].into(),
            steps: vec![Replace {
                hook: READY,
                holes: vec![
                    hole(LIST, a, a, b),
                    hole(LIST, b, b, c),
                    hole(LIST, c, c, a),
                ],
            }],
        };
        for id in [b, c, a] {
            s.steps.extend([remove(READY, id), Release(id)]);
        }
        if extra {
            assert_eq!(
                verify(&x, &s),
                Err(F::Chain(Chain::Write(
                    x.first(|op| matches!(op, I::Store { .. }))
                )))
            );
            continue;
        }
        let got = verify(&x, &s).unwrap();
        let proof = &got.replacements[0];
        let f = VirFieldId::new;
        assert_eq!(
            proof.delta.invalidated,
            BTreeSet::from([(a, f(0)), (a, f(1)), (b, f(0)), (c, f(1))])
        );
        assert_eq!(proof.delta.accesses.len(), 4);
        let full = algebra::hooks(&x.v, x.f, &x.plan, &s, &mut LogicBudget::default()).unwrap();
        assert_eq!(&full.steps[0], proof);
    }
}
