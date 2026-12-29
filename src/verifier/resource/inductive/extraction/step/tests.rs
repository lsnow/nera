use super::*;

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
    let mut cases: Vec<_> = [
        Case::Singleton,
        Case::LastChild,
        Case::Here,
        Case::ThereMiss,
        Case::ThereHit,
    ]
    .into_iter()
    .map(Frame::new)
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
        let cut = f.boundary.placement(Root, &slots).unwrap();
        f.boundary = Boundary::insertion(suffix, cut).unwrap();
        f
    };
    cases.extend([joined(false), joined(true)]);
    let ptr = VirValueId::new(1);
    let token = VirValueId::new(3);
    for mut frame in cases {
        let prepare = || match frame.case {
            Some(c) => Frame::new(c),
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
                    let actual = new.write(&layout, node, field, value);
                    assert_eq!(actual, old.legacy_write(&layout, node, field, value));
                    if actual.is_some() {
                        assert!(new.write(&layout, node, field, value).is_none());
                        reference.writes.insert((node, field), value);
                    }
                }
            }
        }
        let result = frame.boundary.result;
        frame.writes = reference.writes.clone();
        for f in [&mut reference, &mut frame] {
            f.called = f.boundary.recursive();
            f.slots = f.boundary.output.clone();
            f.values.insert(ptr, Address(result));
            f.values.insert(token, Owner(result));
        }
        assert!(reference.legacy_finish(&[ptr, token]));
        assert_eq!(
            frame.complete(&layout, result).unwrap().is_some(),
            frame.case.is_none()
        );
        assert!(frame.finish(&[ptr, token]));
        assert!(!frame.finish(&[ptr, token]));
    }
}
