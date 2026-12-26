use super::*;

#[test]
fn unlinking_one_hook_is_not_a_whole_release_even_if_the_other_will_never_be_read() {
    let prefix = TASKS.split_once("assert c.timer_next").unwrap().0;
    let x = Example::new(&format!("{prefix}free(b); free(a); free(c); return 42; }}"));
    let b = x.id(1);
    let mut s = spec(&x);
    s.steps.truncate(3);
    s.steps.push(Release(b));
    assert_eq!(
        verify(&x, &s),
        Err(F::Fields(Field::Outstanding(
            x.drop_site(1),
            stamp(b, TIMER, Set(0), 1)
        )))
    );
    // Ordinary safety plus the original cleanup ledger still succeeds.
    x.check(&[]).unwrap();
    assert_eq!(x.run(), [1, 0, 2]);
    let x = Example::new(TASKS);
    let mut s = spec(&x);
    s.steps[9] = Release(x.id(0));
    assert_eq!(verify(&x, &s), Err(F::Chain(Chain::Extra(x.drop_site(1)))));
    let mut s = spec(&x);
    s.steps.pop();
    assert!(matches!(verify(&x, &s), Err(F::Chain(Chain::Missing(_)))));
}

#[test]
fn even_an_all_null_singleton_must_return_each_of_its_declared_hooks() {
    let x=Example::new("struct V { p:ptr<V>, q:ptr<V>, r:ptr<V>, s:ptr<V>, t:ptr<V>, u:ptr<V>, }
        fn main()->u64 {let a=alloc<V>(1);let n=null<V>();a.p=n;a.q=n;a.r=n;a.s=n;a.t=n;a.u=n;free(a);return 42;}");
    let a = x.id(0);
    for mask in 0..8 {
        let mut s = Spec {
            hooks: [
                (0, hook(0, 3, vec![a])),
                (1, hook(1, 4, vec![a])),
                (2, hook(2, 5, vec![a])),
            ]
            .into(),
            steps: vec![],
        };
        for h in (0..3).rev() {
            if mask & (1 << h) != 0 {
                s.steps.push(remove(h, a))
            }
        }
        s.steps.push(Release(a));
        if mask == 7 {
            let r = verify(&x, &s).unwrap();
            assert_eq!(r.reclaimed[0].hooks.len(), 3);
            assert!(r.uses.is_empty());
            assert_eq!(x.run(), [0]);
        } else {
            let missing = (0..3).find(|h| mask & (1 << h) == 0).unwrap();
            assert_eq!(
                verify(&x, &s),
                Err(F::Fields(Field::Outstanding(
                    x.drop_site(0),
                    stamp(a, missing, Set(0), 1)
                )))
            );
        }
    }
}

#[test]
fn hooks_cannot_duplicate_or_hide_cells_or_omit_a_vertex() {
    let x = Example::new(TASKS);
    for overlap in [0, 3, 4] {
        let mut s = spec(&x);
        let field = VirFieldId::new(overlap);
        s.hooks.get_mut(&TIMER).unwrap().next = field;
        assert_eq!(verify(&x, &s), Err(F::Fields(Field::Duplicate(field))));
    }
    let mut s = spec(&x);
    s.hooks.remove(&TIMER);
    assert_eq!(
        verify(&x, &s),
        Err(F::Fields(Field::Unclaimed(VirFieldId::new(1))))
    );
    let mut s = spec(&x);
    s.hooks.get_mut(&READY).unwrap().prev = VirFieldId::new(2);
    assert_eq!(verify(&x, &s), Err(F::Fields(Field::Schema)));
    let mut s = spec(&x);
    let h = s.hooks.get_mut(&TIMER).unwrap();
    h.initial.detached.insert(x.id(1));
    assert_eq!(verify(&x, &s), Err(F::Chain(Chain::Coverage)));
    let mut s = spec(&x);
    s.hooks
        .get_mut(&TIMER)
        .unwrap()
        .initial
        .chains
        .get_mut(&0)
        .unwrap()
        .pop();
    assert!(matches!(verify(&x, &s), Err(F::Chain(Chain::Initial(..)))));
    let mut s = spec(&x);
    s.steps[0] = remove(99, x.id(1));
    assert_eq!(verify(&x, &s), Err(F::Hook(99)));
}

#[test]
fn membership_history_is_scoped_to_one_hook_and_ends_at_physical_cleanup() {
    let x = Example::new(TASKS);
    let b = x.id(1);
    for (at, expected, actual) in [
        (1, stamp(b, TIMER, Loose, 2), stamp(b, TIMER, Set(0), 1)),
        (5, stamp(b, READY, Set(0), 1), stamp(b, READY, Set(0), 3)),
        (7, stamp(b, TIMER, Set(0), 3), stamp(b, TIMER, Loose, 2)),
    ] {
        let mut s = spec(&x);
        s.steps.insert(at, Require(expected));
        assert_eq!(
            verify(&x, &s),
            Err(F::Fields(Field::Stale { expected, actual }))
        );
    }
    let mut s = spec(&x);
    s.steps.insert(10, Require(stamp(b, READY, Loose, 4)));
    assert_eq!(verify(&x, &s), Err(F::Fields(Field::Missing(b, READY))));
    let mut s = spec(&x);
    s.steps.insert(1, remove(READY, b));
    assert_eq!(verify(&x, &s), Err(F::Chain(Chain::Cut(1))));
}

#[test]
fn even_a_same_value_store_into_the_other_hook_or_payload_breaks_the_edit_frame() {
    for extra in [
        "b.timer_next=pa;",
        "b.timer_prev=nil; b.timer_prev=pc;",
        "a.timer_prev=pb;",
        "c.timer_next=pb;",
        "b.key=42;",
    ] {
        let src = TASKS.replace("a.ready_next=pc;", &format!("a.ready_next=pc; {extra}"));
        let x = Example::new(&src);
        let site = x
            .instructions()
            .enumerate()
            .filter_map(|(i, op)| {
                matches!(op, I::Store { .. } | I::Write { .. }).then_some(x.sites[i])
            })
            .nth(1)
            .unwrap();
        assert_eq!(
            verify(&x, &spec(&x)),
            Err(F::Chain(Chain::Write(site))),
            "{extra}"
        );
        assert_eq!(x.run(), [1, 0, 2]);
    }
    let x = Example::new(TASKS);
    let mut wrong = spec(&x);
    wrong.steps[0] = remove(TIMER, x.id(1));
    assert!(matches!(verify(&x, &wrong), Err(F::Chain(Chain::Write(_)))));
    // Both cells contain null, but a.ready_prev is not the timer terminator.
    let x = Example::new(&TASKS.replace("assert a.timer_next==nil;", "assert a.ready_prev==nil;"));
    assert!(matches!(
        verify(&x, &spec(&x)),
        Err(F::Chain(Chain::Read(_)))
    ));
}
