use super::*;

fn id(n: u32) -> VirValueId {
    VirValueId::new(n)
}
fn param(n: u32, ty: VirType) -> VirValue {
    VirValue { id: id(n), ty }
}

#[test]
fn block_coordinates_count_occurrences_not_distinct_pairs_or_first_matches() {
    // Include swaps, exact repeats, fan-in, fan-out, and unrelated conflicts.
    for n in 0..=4 {
        for mut code in 0..9u32.pow(n) {
            let pairs: Vec<_> = (0..n)
                .map(|_| {
                    let pair = (id(code % 3), id(code / 3 % 3));
                    code /= 9;
                    pair
                })
                .collect();
            let coords = Coordinates::new(pairs.iter().copied());
            let expected = |x| {
                let hits: Vec<_> = pairs.iter().filter(|(a, _)| *a == x).collect();
                match hits.as_slice() {
                    &[&(_, y)] if pairs.iter().filter(|(_, b)| *b == y).count() == 1 => Some(y),
                    _ => None,
                }
            };
            for x in 0..3 {
                assert_eq!(coords.unique(id(x)), expected(id(x)));
                for y in 0..3 {
                    let pair = PredicateBinding {
                        pointer: id(x),
                        permission: id(y),
                    };
                    assert_eq!(
                        coords.binding(pair),
                        expected(id(x)).zip(expected(id(y))).filter(|_| x != y).map(
                            |(pointer, permission)| PredicateBinding {
                                pointer,
                                permission
                            }
                        )
                    );
                }
            }
        }
    }
}

fn input() -> ResourceState {
    let mut state = ResourceState::new();
    let mut token = AbstractPermission::new(
        AbstractProvenance::Known(AbstractAllocationId::new(0)),
        AbstractByteRange::Exact(ByteRange::new(0, 8).unwrap()),
        AccessPermission::Write,
        FreeCapability::Yes,
    );
    state
        .define_value(id(0), AbstractValue::Permission(token))
        .unwrap();
    token.mark_consumed();
    state
        .define_value(id(1), AbstractValue::Permission(token))
        .unwrap();
    state
        .define_value(id(2), AbstractValue::Bool(AbstractBool::True))
        .unwrap();
    state
        .define_value(id(3), AbstractValue::U64(U64Interval::exact(42)))
        .unwrap();
    state
}

#[test]
fn block_coordinates_separate_live_spent_and_reserved_demands() {
    let state = input();
    let args = [id(0), id(2), id(2)];
    let params = [
        param(2, VirType::Permission),
        param(0, VirType::Bool),
        param(5, VirType::Bool),
    ];
    let edge = BlockArguments::new(&args, &params).unwrap();
    let projected = edge.project(&state).unwrap();
    assert_eq!(projected.value(id(2)), state.value(id(0)));
    assert_eq!(projected.value(id(0)), projected.value(id(5)));
    assert!(edge.coordinates.covers([id(1)].into_iter()).is_none());
    assert!(edge.coordinates.covers([id(2)].into_iter()).is_none());
    assert!(BlockArguments::new(&args[..2], &params).is_none());
    assert!(BlockArguments::new(&args, &[params[0], params[1], params[1]]).is_none());
    assert!(
        BlockArguments::new(&args, &[params[1], params[0], params[2]])
            .unwrap()
            .project(&state)
            .is_none()
    );
    let permissions = [
        param(4, VirType::Permission),
        param(5, VirType::Permission),
        param(6, VirType::Permission),
    ];
    for order in [[0, 0, 1], [0, 1, 1], [1, 0, 0], [1, 1, 0]] {
        assert!(
            BlockArguments::new(&order.map(id), &permissions)
                .unwrap()
                .project(&state)
                .is_none()
        );
    }
    assert!(
        BlockArguments::new(&[id(1)], &permissions[..1])
            .unwrap()
            .project(&state)
            .is_none()
    );
    let maybe = &mut input();
    let AbstractValue::Permission(p) = *maybe.value(id(0)).unwrap() else {
        panic!()
    };
    *maybe.value_mut(id(0)).unwrap() =
        AbstractValue::Permission(p.with_availability(PermissionAvailability::MaybeConsumed));
    assert!(
        BlockArguments::new(&[], &[])
            .unwrap()
            .project(maybe)
            .is_none()
    );
    assert!(edge.project(maybe).is_some());
}

#[test]
fn block_coordinates_only_scalar_anchors_can_extend_the_actual_projection() {
    let state = input();
    let args = [id(0), id(2)];
    let params = [param(4, VirType::Permission), param(5, VirType::Bool)];
    let edge = BlockArguments::new(&args, &params).unwrap();
    let mut pairs = vec![(id(0), id(4)), (id(2), id(5)), (id(3), id(3))];
    let mut post = state.project_cfg_case(&pairs).unwrap();
    assert!(edge.check(&state, &post, &pairs).is_some());
    pairs.swap(0, 1);
    assert!(edge.check(&state, &post, &pairs).is_none());
    pairs.swap(0, 1);
    *post.value_mut(id(4)).unwrap() = *state.value(id(1)).unwrap();
    assert!(edge.check(&state, &post, &pairs).is_none());
    for extra in [(0, 0), (1, 1), (2, 6)] {
        pairs[2] = (id(extra.0), id(extra.1));
        let post = state.project_cfg_case(&pairs).unwrap();
        assert!(edge.check(&state, &post, &pairs).is_none());
    }
    let mut post = state
        .project_cfg_case(&[(id(0), id(4)), (id(2), id(5)), (id(3), id(3))])
        .unwrap();
    post.define_value(id(6), *state.value(id(3)).unwrap())
        .unwrap();
    pairs[2] = (id(3), id(3));
    pairs.push(pairs[2]);
    assert!(edge.check(&state, &post, &pairs).is_none());
}

#[test]
fn block_coordinates_moves_preserve_pointer_and_follow_only_current_permission() {
    let start = PredicateBinding {
        pointer: id(1),
        permission: id(2),
    };
    let moved = start.moved(id(2), param(3, VirType::Permission)).unwrap();
    assert_eq!(moved.pointer, start.pointer);
    assert_eq!(moved.permission, id(3));
    assert!(moved.moved(id(2), param(4, VirType::Permission)).is_none());
    for result in [
        param(1, VirType::Permission),
        param(3, VirType::Permission),
        param(4, VirType::U64),
    ] {
        assert!(moved.moved(id(3), result).is_none());
    }
}
