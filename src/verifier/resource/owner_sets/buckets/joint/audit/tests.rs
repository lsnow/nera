use super::super::Operation::*;
use super::*;
use crate::{SourceFile, verification::verify_source};

// Corrupt the captured world, not the source or the policy tape. This also
// exercises the independent post-pass on cases the access checker rejects.
#[test]
fn neither_projection_can_supply_a_missing_owner_or_surrender_the_other_hook() {
    let v = verify_source(
        &SourceFile::from_text(
            "query.nera",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/tests/support/usage-query.nera"
            )),
        ),
        Default::default(),
    );
    let f = VirFieldId::new;
    let spec = Spec {
        index: Columns {
            key: f(1),
            value: f(3),
            link: f(2),
        },
        prev: f(0),
        next: f(4),
        buckets: 2,
        limit: 2,
        query: Range { min: 0, max: 0 },
        operations: vec![Put(0, 42), Put(5, 23), Query, Clear, Destroy],
    };
    let input = Input {
        columns: spec.index,
        capacity: Range { min: 2, max: 2 },
        query: spec.query,
        actions: vec![],
    };
    let program = program(
        Implementation::preview(&v).unwrap(),
        VirFunctionId::new(1),
        &input,
        Some([spec.prev, spec.next]),
    )
    .unwrap();
    let b = &mut LogicBudget::default();
    let (tape, answer, _) = policy::derive(&spec, b).unwrap();
    let (_, mut points) = program.verify(tape, answer, b).unwrap();
    let layout = Layout::new(program.memory, &spec, &points[0], b).unwrap();
    let state = |point: &Point| {
        let VirLocation::Instruction { block, ordinal, .. } = point.site else {
            panic!()
        };
        program
            .cfg
            .block(block)
            .unwrap()
            .instruction_conditional_states()[ordinal as usize]
            .cases()[0]
            .clone()
    };
    let first = &mut points[1];
    let one = state(first);
    let a = first.holders[&2].0;
    assert_eq!(layout.snapshot(first, &one, b).unwrap().order, [a]);
    first.retiring = Some(2);
    assert_eq!(layout.snapshot(first, &one, b), Err(F::Membership));
    first.retiring = None;
    let p = &mut points[2];
    let original = state(p);
    let later = p.holders[&3].0;
    let mut bad = original.clone();
    let link = layout.index;
    let nil = bad
        .allocation(a)
        .unwrap()
        .address_content(link.range, link.access)
        .unwrap();
    bad.allocation_mut(later)
        .unwrap()
        .record_address_content(link.range, link.access, nil);
    assert_eq!(layout.snapshot(p, &bad, b), Err(F::Membership));
    let mut bad = original.clone();
    let prev = layout.pair[0];
    bad.allocation_mut(a)
        .unwrap()
        .record_address_content(prev.range, prev.access, nil);
    assert_eq!(layout.snapshot(p, &bad, b), Err(F::Order));
    let ptr = original
        .allocation(a)
        .unwrap()
        .address_content(prev.range, prev.access)
        .unwrap();
    let mut bad = original.clone();
    bad.allocation_mut(later)
        .unwrap()
        .record_address_content(link.range, link.access, ptr);
    assert_eq!(layout.snapshot(p, &bad, b), Err(F::Membership));
    let spare = p.holders[&3].2.permission;
    p.holders.get_mut(&2).unwrap().2.permission = spare;
    assert_eq!(layout.snapshot(p, &original, b), Err(F::Authority));
    p.holders.remove(&2);
    assert_eq!(layout.snapshot(p, &original, b), Err(F::Authority));
}
