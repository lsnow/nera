use super::*;

#[test]
fn demanded_branches_open_the_child_only_at_the_strict_call() {
    for case in Case::propose() {
        for hit in [false, true] {
            let mut boundary = Boundary::premise(case);
            let mut slots = boundary.input.clone();
            assert!(boundary.descend(&mut slots, hit).is_none());
            assert_eq!(boundary.input, slots);
            assert_eq!(boundary.child_detached(), None);
            slots.insert(Root, Empty);
            if !case.has_suffix() {
                assert!(boundary.descend(&mut slots, hit).is_none());
                continue;
            }
            let mut stale = slots.clone();
            stale.insert(Rest, Empty);
            assert!(boundary.descend(&mut stale, hit).is_none());
            assert_eq!(boundary.child_detached(), None);
            assert_eq!(
                boundary.descend(&mut slots, hit),
                Some(if hit { Selected } else { Child })
            );
            assert_eq!(boundary.child_detached(), Some(hit));
            assert!(boundary.descend(&mut slots, hit).is_none());
        }
    }
}

#[test]
fn deferred_cuts_require_all_reservations_and_the_exact_opaque_endpoint() {
    // Every exposed name may be absent, empty, opaque or attached to any
    // name (even itself). No well-formedness assumption on the proposal.
    let nodes = [Root, Child, Rest, Selected];
    let mut accepted = Vec::new();
    for case in Case::propose() {
        let mut premise = Boundary::premise(case);
        assert!(!premise.recursive());
        if let Some(hit) = case.child_result() {
            let mut slots = premise.input.clone();
            slots.insert(Root, Empty);
            premise.descend(&mut slots, hit).unwrap();
        }
        assert_eq!(premise.input, case.input());
        assert!(premise.result.is_none() && premise.output.is_empty());
        assert!(premise.after.is_empty() && premise.writes.is_empty());
        for mut code in 0..7usize.pow(4) {
            let mut slots = Slots::new();
            for node in nodes {
                let digit = code % 7;
                code /= 7;
                let slot = match digit {
                    0 => continue,
                    1 => Empty,
                    2 => Opaque,
                    i => Attached(nodes[i - 3]),
                };
                slots.insert(node, slot);
            }
            for returned in nodes {
                if let Some((resolved, cut)) = premise.resolve(case, returned, &slots) {
                    assert_eq!(resolved.result, Some(returned));
                    assert_eq!(resolved.output, slots);
                    assert_eq!(cut.is_some(), case == Case::Here);
                    accepted.push((case, returned, slots.clone()));
                }
            }
        }
    }
    use Case::*;
    assert_eq!(
        accepted,
        [
            (Singleton, Root, Singleton.input()),
            (LastChild, Root, LastChild.input()),
            (
                Here,
                Child,
                Slots::from([
                    (Child, Attached(Root)),
                    (Root, Attached(Rest)),
                    (Rest, Opaque)
                ])
            ),
            (ThereMiss, Root, ThereMiss.input()),
            (
                ThereHit,
                Selected,
                Slots::from([
                    (Selected, Attached(Root)),
                    (Root, Attached(Child)),
                    (Child, Opaque)
                ])
            ),
        ]
    );
}

#[test]
fn constructor_products_and_legacy_equations_agree_on_every_exposed_cell_and_exit() {
    let access = VirMemoryAccess::new(crate::VirTypeId::new(3), crate::VirLayoutId::new(2));
    let layout = Layout {
        node: access,
        raw: access,
        key: None,
        forward: VirFieldId::new(7),
        backward: VirFieldId::new(2),
    };
    let resolved = |case| {
        let mut frame = Frame::new(case);
        assert!(frame.boundary.output.is_empty() && frame.boundary.writes.is_empty());
        let cut = (case == Case::Here).then_some(crate::predicate_logic::delivery::word::Cut {
            left: 1,
            middle: 1,
            right: 1,
        });
        let mut row = Questions::default();
        let id = VirValueId::new;
        row.link(Root, id(0), case.has_child()).unwrap();
        if case.has_child() {
            row.link(Child, id(1), case.has_suffix()).unwrap();
        }
        if let Some(answer) = case.take_here() {
            row.decide(id(2), VirBlockId::new(3), id(4), answer)
                .unwrap();
        }
        if let Some(hit) = case.child_result() {
            row.descend(id(5), hit).unwrap();
        }
        frame.boundary = Boundary::frontier(&row, cut).unwrap();
        frame
    };
    let mut cases: Vec<_> = [
        Case::Singleton,
        Case::LastChild,
        Case::Here,
        Case::ThereMiss,
        Case::ThereHit,
    ]
    .into_iter()
    .map(resolved)
    .collect();
    // Compare each cell with the old oracle *after* a complete transport.
    // A pending input deliberately has no output equation yet.
    let joined = |suffix| {
        let mut f = Frame::insertion(suffix);
        let mut slots = Slots::from([(Root, Attached(Child)), (Child, Empty)]);
        if suffix {
            slots.insert(Child, Attached(Rest));
            slots.insert(Rest, Opaque);
        }
        f.boundary = f.boundary.placement(Root, &slots).unwrap().0;
        f
    };
    cases.extend([joined(false), joined(true)]);
    let ptr = VirValueId::new(1);
    let token = VirValueId::new(3);
    for mut frame in cases {
        let prepare = || match frame.case {
            Some(c) => resolved(c),
            None => joined(frame.slots.contains_key(&Rest)),
        };
        let mut reference = prepare();
        for node in [Root, Child, Rest, Selected] {
            if !reference.slots.contains_key(&node) {
                continue;
            }
            for field in [layout.forward, layout.backward] {
                for value in [
                    Null,
                    Address(Root),
                    Address(Child),
                    Address(Rest),
                    Address(Selected),
                ] {
                    let mut old = prepare();
                    let mut new = prepare();
                    new.write(node, field, value).unwrap();
                    let actual = new.valid_write(&layout, node, field).then_some(());
                    assert_eq!(actual, old.legacy_write(&layout, node, field, value));
                    if actual.is_some() {
                        assert!(new.write(node, field, value).is_none());
                        reference.writes.insert((node, field), value);
                    }
                }
            }
        }
        let result = frame.boundary.result.unwrap();
        frame.writes = reference.writes.clone();
        for f in [&mut reference, &mut frame] {
            f.called = f.boundary.recursive();
            f.slots = f.boundary.output.clone();
            f.values.insert(ptr, Address(result));
            f.values.insert(token, Owner(result));
        }
        assert!(reference.legacy_finish(&[ptr, token]));
        assert_eq!(
            frame.complete(result).unwrap().is_some(),
            frame.case.is_none() || frame.case == Some(Case::Here)
        );
        assert!(frame.finish(&layout, &[ptr, token]));
        assert!(!frame.finish(&layout, &[ptr, token]));
    }
}
