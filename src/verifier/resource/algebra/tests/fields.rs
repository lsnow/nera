use super::*;

#[test]
fn shared_readers_may_overlap_but_no_writer_can_join_them() {
    let src = sample::TASKS.replace(
        "free(a);",
        "let left=&a.key; let right=&a.key; assert *left==42; assert *right==42; free(a);",
    );
    let (mut input, _) = active(&src);
    let loan = *input.loans.values().next().unwrap();
    assert!(
        input
            .loans
            .values()
            .all(|l| l == &loan && l.kind == VirLoanKind::Shared)
    );
    let read = Access {
        allocation: loan.allocation,
        range: loan.range,
        mode: Mode::Read,
        field: None,
    };
    assert_eq!(input.access(&read), Ok(()));
    assert_eq!(
        input.access(&Access {
            mode: Mode::Write,
            ..read
        }),
        Err(E::Borrowed(loan.allocation))
    );
    input.loans.values_mut().next().unwrap().kind = VirLoanKind::Mutable;
    assert_eq!(
        input.separated(&mut LogicBudget::default()),
        Err(E::Borrowed(loan.allocation))
    );
}

#[test]
fn exact_group_ranges_and_fact_dependencies_survive_only_compatible_edits() {
    let (mut input, site) = active(&sample::borrowed(sample::TASKS));
    let id = input.loans.values().next().unwrap().allocation;
    let stamp = Stamp {
        node: id,
        hook: 7,
        place: owner_sets::Place::Set(1),
        revision: 1,
    };
    let cell = |i, lo| (VirFieldId::new(i), ByteRange::new(lo, lo + 8).unwrap());
    let cells = vec![cell(0, 0), cell(4, 32)];
    let (field, range) = cells[0];
    let row = input.owners.get_mut(&id).unwrap();
    row.groups.insert(7, Group { stamp, cells });
    row.groups.insert(
        8,
        Group {
            stamp: Stamp { hook: 8, ..stamp },
            cells: vec![cell(1, 8), cell(3, 24)],
        },
    );
    input.facts.insert(
        (id, field),
        LinkFact {
            stamp,
            range,
            value: owner_sets::Address::Null,
        },
    );
    let write = Access {
        allocation: id,
        range,
        mode: Mode::Write,
        field: Some((stamp, field, site)),
    };
    assert_eq!(input.access(&write), Ok(()));
    for (lo, hi) in [(0, 40), (8, 16), (16, 24), (24, 32), (0, 7)] {
        assert_eq!(
            input.access(&Access {
                range: ByteRange::new(lo, hi).unwrap(),
                ..write
            }),
            Err(E::Range(id))
        );
    }
    assert_eq!(
        input.access(&Access {
            field: None,
            ..write
        }),
        Err(E::Range(id))
    );
    assert_eq!(
        input.access(&Access {
            field: Some((
                Stamp {
                    revision: 0,
                    ..stamp
                },
                field,
                site
            )),
            ..write
        }),
        Err(E::Generation)
    );
    let mut overlap = input.clone();
    overlap
        .owners
        .get_mut(&id)
        .unwrap()
        .groups
        .get_mut(&8)
        .unwrap()
        .cells[0]
        .1 = ByteRange::new(4, 12).unwrap();
    assert_eq!(
        overlap.separated(&mut LogicBudget::default()),
        Err(E::Range(id))
    );
    let mut delta = identity(&input, id);
    delta.accesses.push(write);
    let step = Step {
        at: Boundary::Local(0),
        input,
        delta,
    };
    // Even an equal-value write cannot carry the old fact through.
    assert_eq!(reject(&step, &step.delta, &step.input), E::Effect);
    let mut d = step.delta.clone();
    d.invalidated.insert((id, field));
    let mut next = step.input.clone();
    next.commit(
        &d,
        &step.input,
        &BTreeSet::new(),
        &mut LogicBudget::default(),
    )
    .unwrap();
    let mut changed = next.clone();
    changed.facts.get_mut(&(id, field)).unwrap().value = owner_sets::Address::Location(id, 0);
    d.invalidated.clear();
    d.accesses[0].mode = Mode::Read;
    d.accesses.push(d.accesses[0]);
    next.commit(
        &d,
        &step.input,
        &BTreeSet::new(),
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(reject(&step, &d, &changed), E::Frame(id));
    // Spend the last available unit after reading actual loan coordinates
    // and copying both groups. No membership, fact or loan is published.
    let mut full = LogicBudget::default();
    let mut candidate = step.input.clone();
    candidate
        .commit(&d, &step.input, &BTreeSet::new(), &mut full)
        .unwrap();
    let mut short = limited(MAX_SUBSTITUTION_NODES - full.remaining() - 1);
    let mut original = step.input.clone();
    assert_eq!(
        original.commit(&d, &step.input, &BTreeSet::new(), &mut short),
        Err(E::Budget)
    );
    assert_eq!(short.remaining(), 0);
    assert_eq!(original, step.input);
}
