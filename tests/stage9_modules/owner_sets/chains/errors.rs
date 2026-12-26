use super::*;

#[test]
fn a_safe_program_can_still_write_the_wrong_edge_or_damage_the_frame() {
    for (new, bad_index) in [
        ("a.next=pg;", 0),            // foreign list, valid raw address
        ("a.next=pb; a.next=pd;", 0), // redundant store
        ("a.next=pd; g.next=ph;", 1), // third list, same value
        ("a.next=pd; g.next=pb; g.next=ph;", 1),
        ("a.next=pd; a.next=pd;", 1),
        ("a.next=pd; c.key=42;", 1),
        ("a.next=pd; b.next=pb; b.next=pc;", 1), // restore before reading
    ] {
        let bad = RANGE.replace("a.next=pd;", new);
        let x = Example::new(&bad);
        let writes = x
            .instructions()
            .enumerate()
            .filter(|(_, op)| matches!(op, I::Store { .. }))
            .map(|(i, _)| x.sites[i])
            .collect::<Vec<_>>();
        assert_eq!(
            check(&x, &spec(&x)),
            Err(F::Write(writes[bad_index])),
            "{new}"
        );
        assert!(x.v.is_checked());
        assert_eq!(x.run(), [5, 2, 1, 4, 3, 0, 7, 6]);
    }
    let x = Example::new(&RANGE.replace("a.next=pd;", ""));
    let first = x.first(|op| matches!(op, I::Load { .. }));
    assert_eq!(check(&x, &spec(&x)), Err(F::Missing(first)));
    let x = Example::new(&RANGE.replace("a.next=pd;", "a.next=pd; let early=b.next;"));
    let first = x.first(|op| matches!(op, I::Load { .. }));
    assert_eq!(check(&x, &spec(&x)), Err(F::Missing(first)));
}

#[test]
fn the_initial_partition_cut_direction_and_exact_coverage_are_not_assumptions() {
    let x = Example::new(RANGE);
    let original = spec(&x);
    let mut s = original.clone();
    s.next = s.prev;
    assert_eq!(check(&x, &s), Err(F::Schema));
    s = original.clone();
    s.next = VirFieldId::new(0);
    assert_eq!(check(&x, &s), Err(F::Schema));
    s = original.clone();
    s.initial.detached.insert(x.id(1));
    assert_eq!(check(&x, &s), Err(F::Coverage));
    s = original.clone();
    s.initial.chains.remove(&8);
    assert_eq!(check(&x, &s), Err(F::Coverage));
    s = original.clone();
    s.initial.chains.get_mut(&7).unwrap().swap(1, 2);
    assert_eq!(check(&x, &s), Err(F::Initial(x.id(0), original.next)));
    let [a, b, c, d, e] = [0, 1, 2, 3, 4].map(|i| x.id(i));
    for (first, last, to, before, err) in [
        (c, b, B, None, F::Cut(0)),
        (b, e, B, None, F::Cut(0)),
        (b, c, B, Some(a), F::Gap(0)),
        (b, c, A, Some(b), F::Gap(0)),
        (b, c, A, Some(d), F::Gap(0)),
        (b, c, Loose, None, F::Gap(0)),
    ] {
        s = original.clone();
        s.actions[0] = Splice {
            from: A,
            first,
            last,
            to,
            before,
        };
        assert_eq!(check(&x, &s), Err(err));
    }
    let first = x.first(|op| matches!(op, I::Load { .. }));
    s = original.clone();
    s.actions[1] = Scan {
        set: 42,
        direction: Forward,
    };
    assert_eq!(check(&x, &s), Err(F::Read(first)));
    s.actions.truncate(1);
    assert_eq!(check(&x, &s), Err(F::Extra(first)));
    let copy = Example::new(&RANGE.replace(
        "a.next=pd; d.prev=pa;",
        "let unused=true; d.prev=pa; a.next=pd;",
    ));
    assert!(check(&copy, &spec(&copy)).is_ok());
    assert_eq!(
        chains::check(
            &copy.v,
            copy.f,
            &x.plan,
            &spec(&copy),
            &mut LogicBudget::default()
        ),
        Err(F::Partition(E::Replay(ReplayError::Binding)))
    );
    assert!(check(&x, &original).is_ok());
}

#[test]
fn roles_follow_the_real_layout_and_each_scan_requires_the_next_actual_load() {
    let renamed = RANGE
        .replace(
            "key:u64, prev:ptr<Item>, next:ptr<Item>",
            "next:ptr<Item>, key:u64, prev:ptr<Item>",
        )
        .replace("Item", "Entry")
        .replace("prev", "back")
        .replace("next", "link");
    let x = Example::new(&renamed);
    let mut s = spec(&x);
    assert_eq!(check(&x, &s), Err(F::Schema));
    s.prev = VirFieldId::new(2);
    s.next = VirFieldId::new(0);
    assert!(check(&x, &s).is_ok());
    let extra = RANGE.replace(
        "assert c.prev==pb;",
        "assert f.prev==pc; assert c.prev==pb;",
    );
    let x = Example::new(&extra);
    let second = x
        .instructions()
        .enumerate()
        .filter(|(_, op)| matches!(op, I::Load { .. }))
        .nth(1)
        .unwrap()
        .0;
    assert_eq!(check(&x, &spec(&x)), Err(F::Read(x.sites[second])));
    let initial = Example::new(&RANGE.replace("b.prev=pa;", "b.prev=pg;"));
    let s = spec(&initial);
    assert_eq!(check(&initial, &s), Err(F::Initial(initial.id(1), s.prev)));
}

#[test]
fn a_wrong_loop_advance_or_rebuilt_segment_fails_at_the_actual_consumer() {
    let source = backward(RANGE);
    for (old, new, site) in [
        ("cursor=prior;", "cursor=view.next;", "invariant seen"),
        ("cursor=prior;", "cursor=end;", "invariant seen"),
        ("following=cursor;", "following=prior;", "invariant seen"),
        (
            "view.next==following",
            "view.prev==following",
            "assert view.prev==following;",
        ),
        ("f.prev=pc;", "f.prev=pb;", "fold Back(f,nil,nil,pe);"),
    ] {
        let text = source.replace(old, new);
        let v = verify_source(
            &SourceFile::from_text("bad.nera", &text),
            Default::default(),
        );
        assert!(!v.is_checked());
        let ds = v.diagnostics().unwrap();
        assert!(
            ds.iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == text.find(site).unwrap()
                    && d.status() == ObligationStatus::Unknown
                    && match o.kind() {
                        K::LoopResourcesPreserved { .. } => site.starts_with("invariant"),
                        K::PredicateActionValid { .. } => site.starts_with("fold"),
                        K::CheckTrue { .. } => site.starts_with("assert"),
                        _ => false,
                    }
            }),
            "{new}"
        );
    }
}
