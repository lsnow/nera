use super::*;

#[test]
fn demanded_inputs_reveal_only_the_read_edge_and_never_restore_a_detached_slot() {
    use walk::Choices;
    let mut frame = Frame::start(false);
    let mut choices = walk::supplied([vec![true, true]]);
    assert!(choices.start());
    assert_eq!(frame.slots, Slots::from([(Root, Opaque)]));
    assert!(frame.boundary.before.is_empty());
    assert!(frame.read_link(Root, false, &mut choices).is_none());
    assert!(frame.read_link(Child, true, &mut choices).is_none());
    assert!(frame.read_link(Root, true, &mut choices) == Some(Address(Child)));
    assert!(!frame.slots.contains_key(&Rest));
    assert_eq!(frame.slots.insert(Root, Empty), Some(Attached(Child)));
    for _ in 0..3 {
        assert!(frame.read_link(Root, true, &mut choices) == Some(Address(Child)));
        assert!(frame.read_link(Child, false, &mut choices) == Some(Address(Root)));
    }
    assert_eq!(frame.slots[&Root], Empty);
    assert!(frame.read_link(Child, true, &mut choices) == Some(Address(Rest)));
    assert!(choices.exhausted());
    assert!(frame.read_link(Rest, false, &mut choices) == Some(Address(Child)));
    assert!(frame.read_link(Rest, true, &mut choices).is_none());
    assert_eq!(frame.slots[&Rest], Opaque);
    assert!(!frame.boundary.recursive());
}

#[test]
fn bound_rows_follow_real_slots_not_a_fixed_three_operand_window() {
    for (a, b) in [
        (Child, Rest),
        (Rest, Child),
        (Selected, Rest),
        (Child, Selected),
    ] {
        // Synthetic alpha-renamings exercise substitution, not admission of new predicates.
        let mut boundary = Boundary::start(false);
        boundary.input = Slots::from([(Root, Attached(a)), (a, Attached(b)), (b, Opaque)]);
        assert_eq!(
            boundary.operands(10..20, None).unwrap(),
            BTreeMap::from([(Root, 10), (a, 11), (b, 12)])
        );
        assert!(boundary.operands(10..12, None).is_none());
        assert!(boundary.operands(10..13, Some(90)).is_none());
        boundary.input.insert(b, Empty);
        assert!(boundary.operands(10..20, None).is_none());
        assert!(boundary.operands(10..13, None).is_some());
        boundary.input.insert(b, Attached(a));
        assert!(boundary.operands(10..20, None).is_none());
        boundary.input.insert(a, Empty);
        assert!(boundary.operands(10..12, Some(90)).is_none());
        boundary.input.insert(b, Empty);
        assert!(boundary.operands(10..12, None).is_none());
        assert_eq!(boundary.operands(10..12, Some(90)).unwrap()[&b], 90);
    }
}

#[test]
fn strict_handoff_follows_the_binding_under_every_non_root_renaming() {
    use crate::predicate_logic::delivery::word::expose;
    let names = [Child, Rest, Selected];
    for child in names {
        for tail in names.into_iter().filter(|n| *n != child) {
            let separate = names
                .into_iter()
                .find(|n| *n != child && *n != tail)
                .unwrap();
            for hit in [false, true] {
                let mut b = Boundary::start(false);
                b.input = Slots::from([
                    (Root, Attached(child)),
                    (child, Attached(tail)),
                    (tail, Opaque),
                ]);
                expose(&mut b.before, &[Root, child, tail], true, true).unwrap();
                let mut slots = b.input.clone();
                slots.insert(Root, Empty);
                let mut forged = slots.clone();
                forged.insert(separate, Empty);
                let old = forged.clone();
                assert!(b.descend(&mut forged, hit).is_none());
                assert_eq!(forged, old);
                let (carrier, held) = if hit {
                    (separate, child)
                } else {
                    (child, tail)
                };
                assert_eq!(b.descend(&mut slots, hit), Some(carrier));
                assert_eq!(b.child_operand(), Some(carrier));
                assert_eq!(
                    slots,
                    Slots::from([(Root, Empty), (carrier, Attached(held)), (held, Opaque)])
                );
                assert!(b.resolve(carrier, &slots).is_none());
                // Only real reattachment of the retained parent can close the outer path.
                slots.insert(Root, Attached(child));
                if hit {
                    slots.insert(carrier, Attached(Root));
                }
                let returned = if hit { carrier } else { Root };
                assert!(b.resolve(returned, &slots).is_some());
            }
        }
    }
}

#[test]
fn strict_frame_reads_only_the_preserved_edge_and_never_reopens_the_tail() {
    for hit in [false, true] {
        let mut f = Frame::start(false);
        f.boundary = Boundary::premise(Case::ThereMiss);
        f.slots = f.boundary.input.clone();
        f.slots.insert(Root, Empty);
        for key in f.boundary.before.clone().keys() {
            let value = f.boundary.before.remove(key).unwrap();
            assert!(f.boundary.descend(&mut f.slots, hit).is_none());
            f.boundary.before.insert(*key, value);
        }
        f.boundary.descend(&mut f.slots, hit).unwrap();
        f.called = true;
        let slots = f.slots.clone();
        let mut answers = walk::supplied([]);
        for node in [Root, Child, Rest, Selected] {
            for forward in [false, true] {
                assert!(
                    f.read_link(node, forward, &mut answers)
                        == (node == Root && forward).then_some(Address(Child))
                );
            }
        }
        assert_eq!(f.slots, slots);
        assert_eq!(slots[&Root], Empty);
        assert_eq!(slots.contains_key(&Rest), !hit);
        assert_eq!(slots.contains_key(&Selected), hit);
    }
}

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
                if let Some((resolved, cut)) = premise.resolve(returned, &slots) {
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
        let mut frame = Frame::start(false);
        frame.case = Some(case);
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
        frame.slots = frame.boundary.input.clone();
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
        let mut f = Frame::start(true);
        f.boundary = Boundary::pending(suffix);
        f.slots = f.boundary.input.clone();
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
