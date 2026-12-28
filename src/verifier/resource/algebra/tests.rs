use super::*;
use crate::{
    SourceFile, VirInstruction as I,
    predicate_logic::MAX_SUBSTITUTION_NODES,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verification::{VerificationPreview, verify_source},
};
mod fields;
#[path = "../../../../tests/support/multi_link.rs"]
mod sample;
mod transaction;

fn limited(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}
fn preview(lib: &str, source: &str, client: &str, app: &str) -> VerificationPreview {
    let db = SourceDatabase::new(
        [(lib, source), (client, app)]
            .into_iter()
            .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)))
            .collect(),
    )
    .unwrap();
    let session =
        CompilerSession::modules(db, Default::default(), format!("{client}::main")).unwrap();
    let v = session.verify(client).unwrap();
    assert!(v.is_checked());
    v
}
fn fixture(tree: bool, test: impl FnOnce(Step, ResourceFootprint, &ResourceState, &ResourceState)) {
    let (v, name) = if tree {
        (
            preview(
                "nursery",
                include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
                "garden",
                include_str!("../../../../spec/cases/modules/intrusive/garden.nera"),
            ),
            "nursery::graft",
        )
    } else {
        (
            preview(
                "splice",
                include_str!("../../../../spec/cases/modules/intrusive/splice.nera"),
                "exchange",
                include_str!("../../../../spec/cases/modules/intrusive/exchange.nera"),
            ),
            "splice::insert",
        )
    };
    let u = v.validated_unit().unwrap().runtime();
    let f = u.functions.iter().find(|f| f.name == name).unwrap().id;
    let step = calls(&v, f, &mut LogicBudget::default())
        .unwrap()
        .steps
        .pop()
        .unwrap();
    let Boundary::Application(VirLocation::Instruction {
        function,
        block,
        ordinal,
    }) = step.at
    else {
        panic!()
    };
    let cfg = v.verification().unwrap().functions()[&function].cfg();
    let states = cfg.block(block).unwrap().instruction_states().unwrap();
    let (before, after) = (&states[ordinal as usize - 1], &states[ordinal as usize]);
    let mut output = calls::capture(after, u.memory, &mut LogicBudget::default()).unwrap();
    output.buffers.clone_from(&step.delta.returned_buffers);
    test(step, output, before, after);
}

fn reject(step: &Step, delta: &ResourceDelta, post: &ResourceFootprint) -> E {
    let mut state = step.input.clone();
    let mut b = LogicBudget::default();
    let e = state
        .commit(delta, post, &BTreeSet::new(), &mut b)
        .unwrap_err();
    assert_eq!(state, step.input);
    assert!(b.remaining() < MAX_SUBSTITUTION_NODES);
    e
}
#[test]
fn equal_cardinality_or_a_leftover_payload_cannot_supply_a_missing_owner() {
    fixture(false, |step, post, _, _| {
        let mut d = step.delta.clone();
        let last = d.flows.pop().unwrap();
        assert_eq!(reject(&step, &d, &post), E::Source(last.source));
        d.flows.push(d.flows[0].clone());
        assert_eq!(reject(&step, &d, &post), E::Duplicate(d.flows[0].source));
        let fresh = Id::External(99);
        d.flows.last_mut().unwrap().source = fresh;
        assert_eq!(reject(&step, &d, &post), E::Source(fresh));
        let mut d = step.delta.clone();
        let [a, b, ..] = &mut d.flows[..] else {
            panic!()
        };
        std::mem::swap(&mut a.destination, &mut b.destination);
        assert_eq!(reject(&step, &d, &post), E::Destination(d.flows[0].source));
        let mut swapped = post.clone();
        let other = *d.frame.last().unwrap();
        swapped.owners.remove(&other);
        assert_eq!(reject(&step, &step.delta, &swapped), E::Frame(other));
        let mut d = step.delta.clone();
        d.flows.last_mut().unwrap().destination = None;
        assert_eq!(reject(&step, &d, &post), E::Release(last.source));
    });
}
#[test]
fn swapping_only_result_root_slots_or_reusing_a_parent_generation_is_not_a_permutation() {
    fixture(true, |step, post, _, _| {
        let mut d = step.delta.clone();
        let mut roots = d
            .flows
            .iter_mut()
            .filter_map(|f| f.destination.as_mut())
            .filter(|r| matches!(r.carrier, Carrier::Stored(..)));
        let (a, b) = (roots.next().unwrap(), roots.next().unwrap());
        std::mem::swap(&mut a.carrier, &mut b.carrier);
        assert!(matches!(reject(&step, &d, &post), E::Destination(_)));
        let mut d = step.delta.clone();
        let mut stale = post.clone();
        let changed = d
            .flows
            .iter_mut()
            .find(|f| {
                matches!(
                    f.destination.as_ref().unwrap().carrier,
                    Carrier::Attached { .. }
                ) && f.destination.as_ref().unwrap().carrier != step.input.owners[&f.source].carrier
            })
            .unwrap();
        let row = changed.destination.as_mut().unwrap();
        row.carrier = step.input.owners[&changed.source].carrier;
        // Even a matching corrupted endpoint cannot establish separation.
        stale.owners.insert(changed.source, row.clone());
        assert_eq!(reject(&step, &d, &stale), E::Generation);
    });
}
#[test]
fn last_destination_and_last_unit_fail_after_rebuilding_the_real_heap_and_generations() {
    fixture(true, |step, post, before, after| {
        assert!(after.next_predicate_scope > before.next_predicate_scope);
        assert_ne!(after.allocations(), before.allocations());
        let mut b = LogicBudget::default();
        let mut result = step.input.clone();
        result
            .commit(&step.delta, &post, &BTreeSet::new(), &mut b)
            .unwrap();
        assert_eq!(result, post);
        let cost = MAX_SUBSTITUTION_NODES - b.remaining();
        for short in [false, true] {
            let mut state = before.clone();
            let mut projection = step.input.clone();
            let mut b = limited(cost - usize::from(short));
            let mut d = step.delta.clone();
            if !short {
                d.flows.last_mut().unwrap().destination = None;
            }
            let err: E = state
                .try_replace(|_| {
                    let checked = after.transition_candidate();
                    projection.commit(&d, &post, &BTreeSet::new(), &mut b)?;
                    Ok(checked)
                })
                .unwrap_err();
            assert_eq!(
                err,
                if short {
                    E::Budget
                } else {
                    E::Release(d.flows.last().unwrap().source)
                }
            );
            assert_eq!(&state, before);
            assert_eq!(projection, step.input);
            assert!(b.remaining() < cost);
            if short {
                assert_eq!(b.remaining(), 0);
            }
        }
    });
}

fn identity(fp: &ResourceFootprint, id: Id) -> ResourceDelta {
    ResourceDelta {
        flows: vec![Flow {
            source: id,
            destination: Some(fp.owners[&id].clone()),
        }],
        frame: fp.owners.keys().filter(|k| **k != id).copied().collect(),
        accesses: vec![],
        returned_buffers: BTreeMap::new(),
        invalidated: BTreeSet::new(),
    }
}
fn active(text: &str) -> (ResourceFootprint, VirLocation) {
    let v = verify_source(
        &SourceFile::from_text("tasks.nera", text),
        Default::default(),
    );
    assert!(v.is_checked());
    let u = v.validated_unit().unwrap().runtime();
    let f = &u.functions[0];
    let block = &f.blocks[0];
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let states = cfg.block(block.id).unwrap().instruction_states().unwrap();
    let i = states
        .iter()
        .position(|s| {
            s.loans()
                .values()
                .filter(|l| l.activity() == LoanActivity::Active)
                .count()
                == 2
        })
        .unwrap();
    assert!(matches!(
        block.instructions[i].instruction,
        I::LoanBegin { .. } | I::LoanBeginChecked { .. }
    ));
    let site = VirLocation::Instruction {
        function: f.id,
        block: block.id,
        ordinal: i as u64,
    };
    (
        borrowed(&v, site, &mut LogicBudget::default()).unwrap(),
        site,
    )
}
#[test]
fn two_live_disjoint_real_loans_freeze_movement_but_not_disjoint_owner_access() {
    for src in [sample::TASKS.to_owned(), sample::reordered()] {
        let (input, _) = active(&sample::borrowed(&src));
        let mut ranges = input
            .loans
            .values()
            .map(|l| (l.range.start(), l.range.end()))
            .collect::<Vec<_>>();
        ranges.sort();
        assert_eq!(ranges, [(24, 32), (32, 40)]);
        let id = input.loans.values().next().unwrap().allocation;
        let mut delta = identity(&input, id);
        let write = |lo, hi| Access {
            allocation: id,
            range: ByteRange::new(lo, hi).unwrap(),
            mode: Mode::Write,
            field: None,
        };
        assert_eq!(input.access(&write(16, 24)), Ok(()));
        assert_eq!(input.access(&write(16, 25)), Err(E::Borrowed(id)));
        delta.flows[0].destination = None;
        let step = Step {
            at: Boundary::Local(0),
            input,
            delta,
        };
        assert_eq!(reject(&step, &step.delta, &step.input), E::Borrowed(id));
        let mut moved = step.delta.clone();
        let other = *moved.frame.first().unwrap();
        moved.flows[0].destination = Some(step.input.owners[&other].clone());
        assert_eq!(reject(&step, &moved, &step.input), E::Borrowed(id));
    }
}
