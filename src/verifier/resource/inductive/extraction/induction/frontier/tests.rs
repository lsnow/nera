//! Rebuild only the linear transport on the actual frozen instruction states.
//! Neither the new exit check nor the old oracle supplies an input slot.
use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

pub(in crate::verifier::resource::inductive::extraction::induction) fn preview()
-> crate::verification::VerificationPreview {
    let files = [
        (
            "relocate",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/spec/cases/modules/intrusive/relocate.nera"
            )),
        ),
        (
            "rehome",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/spec/cases/modules/intrusive/rehome.nera"
            )),
        ),
    ]
    .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let session = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap();
    let v = session.verify("rehome").unwrap();
    assert!(v.is_checked());
    v
}

#[test]
fn recovered_envelopes_follow_every_reservation_including_the_unexported_suffix() {
    use Node::*;
    let v = preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let id = runtime
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap()
        .id;
    let cfg = v.verification().unwrap().functions()[&id].cfg();
    let traces = &cfg.segment_traces;
    let exits = &cfg.extraction.as_ref().unwrap().exits;
    let expected: [&[Node]; 5] = [
        &[Root],
        &[Root, Child],
        &[Child, Root, Rest],
        &[Root, Child, Rest],
        &[Selected, Root, Child],
    ];
    assert_eq!(traces.len(), expected.len());
    for ((trace, (case, _)), path) in traces.iter().zip(exits).zip(expected) {
        assert_eq!(trace.transport, path);
        assert_eq!(trace.selection(), Some(*case));
        for len in 0..=3 {
            for mut n in 0..4usize.pow(len) {
                let mut candidate = trace.clone();
                candidate.transport = (0..len)
                    .map(|_| {
                        let role = [Root, Child, Rest, Selected][n % 4];
                        n /= 4;
                        role
                    })
                    .collect();
                assert_eq!(
                    candidate.selection() == Some(*case),
                    candidate.transport == path
                );
            }
        }
    }
}

#[test]
fn frozen_products_bind_each_carry_and_do_not_recover_a_spent_slot_from_links() {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let mut counts = [0; 3];
    for f in unit.runtime().functions {
        let cfg = v.verification().unwrap().functions()[&f.id].cfg();
        let entry = cfg.function_entry_state();
        let paths = match f.name.as_str() {
            "relocate::take" => paths(&unit, f, entry).unwrap().1,
            "relocate::insert" => {
                // Both physical inputs are live and disjoint before any
                // formal child is exposed. A matched provenance alone is
                // insufficient for the detached member's authority.
                let b = f.blocks.iter().find(|b| b.id == f.entry).unwrap();
                let abi = &unit.runtime().abis.function(f.id).unwrap().signature;
                let [first, second] = owners(abi).unwrap();
                let value = |i: usize| b.parameters[i].id;
                for parameter in [first, second] {
                    let [a, p] = parameter.map(value);
                    let AbstractValue::Permission(token) = *entry.value(p).unwrap() else {
                        panic!()
                    };
                    for fault in 0..4 {
                        let mut bad = entry.clone();
                        match fault {
                            0 => {
                                *bad.value_mut(p).unwrap() = AbstractValue::Permission(
                                    token.with_availability(PermissionAvailability::Consumed),
                                )
                            }
                            1 => {
                                *bad.value_mut(p).unwrap() =
                                    AbstractValue::Permission(AbstractPermission::new(
                                        token.provenance(),
                                        token.range(),
                                        token.access(),
                                        FreeCapability::No,
                                    ))
                            }
                            2 => {
                                *bad.value_mut(a).unwrap() =
                                    AbstractValue::Pointer(AbstractPointer::null())
                            }
                            _ => {
                                let [x, y] = if parameter == first { second } else { first };
                                *bad.value_mut(a).unwrap() = *entry.value(value(x)).unwrap();
                                *bad.value_mut(p).unwrap() = *entry.value(value(y)).unwrap();
                            }
                        }
                        assert!(insert::insertion_paths(&unit, f, &bad).is_none());
                    }
                }
                insert::insertion_paths(&unit, f, entry).unwrap().1
            }
            _ => continue,
        };
        let mut visits = BTreeMap::<_, usize>::new();
        for (world, mut path) in paths.into_iter().enumerate() {
            for block in std::mem::take(&mut path.blocks) {
                let ordinal = *visits.entry(block).and_modify(|i| *i += 1).or_default();
                let b = f.blocks.iter().find(|b| b.id == block).unwrap();
                let frozen = cfg.block(block).unwrap();
                path.state = frozen.entry_conditional_state().cases()[ordinal].clone();
                for (i, op) in b.instructions.iter().enumerate() {
                    let after = &frozen.instruction_conditional_states()[i].cases()[ordinal];
                    match &op.instruction {
                        op @ (I::PermissionAttach { .. } | I::PermissionDetach { .. }) => {
                            path.transport(op).unwrap()
                        }
                        I::Call {
                            arguments, results, ..
                        } => {
                            assert_eq!(frozen.entry_conditional_state().cases().len(), 2);
                            assert_eq!(ordinal, counts[2]);
                            counts[2] += 1;
                            path.descend(arguments, results).unwrap();
                        }
                        _ => path.state = after.clone(),
                    }
                    assert_eq!(&path.state, after);
                }
                let T::Return { values } = &b.terminator.terminator else {
                    continue;
                };
                let exit = &cfg.returns()[world];
                assert_eq!((exit.block(), exit.case_ordinal()), (block, ordinal));
                assert_eq!(exit.observation_state(), &path.state);
                let hidden = path.export(values).unwrap();
                assert_eq!(path.legacy_export(values), Some(hidden));
                counts[0] += 1;
                for (parent, token) in path.slots.clone() {
                    counts[1] += 1;
                    path.slots.remove(&parent);
                    assert!(path.export(values).is_none());
                    assert!(path.legacy_export(values).is_none());
                    // A matching address and provenance are insufficient.
                    path.slots.insert(
                        parent,
                        token.with_availability(PermissionAvailability::Consumed),
                    );
                    assert!(path.legacy_export(values).is_some());
                    assert!(path.export(values).is_none());
                    path.slots.insert(parent, token);
                }
                for (&(node, side), target) in &path.boundary.after {
                    let pointer = if target.is_some() {
                        AbstractPointer::null()
                    } else {
                        path.address(path.root)
                    };
                    let name = path.original(node);
                    let range = path.range(side);
                    let prior = path.state.clone();
                    path.state
                        .allocation_mut(name)
                        .unwrap()
                        .record_address_content(range, path.layout.raw, pointer);
                    assert!(path.export(values).is_none());
                    path.state = prior;
                }
            }
        }
    }
    assert_eq!(counts, [7, 10, 2]);
}
