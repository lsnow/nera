//! Rebuild only the linear transport on the actual frozen instruction states.
//! No expected exit supplies an input slot.
use super::*;
// Historical spellings for the unoccupied namespace in these fixtures.
const CHILD: AbstractAllocationId = AbstractAllocationId::External(u32::MAX);
const REST: AbstractAllocationId = AbstractAllocationId::External(u32::MAX - 1);
const SELECTED: AbstractAllocationId = AbstractAllocationId::External(u32::MAX - 2);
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
fn demanded_inputs_rederive_the_declared_step_and_base_before_exposing_any_permission() {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let mut checked = 0;
    for f in unit.runtime().functions {
        let cfg = v.verification().unwrap().functions()[&f.id].cfg();
        let entry = cfg.function_entry_state();
        let (paths, rows) = match f.name.as_str() {
            "relocate::take" => {
                let (proof, paths) = paths(&unit, f, entry).unwrap();
                let rows = proof
                    .exits
                    .iter()
                    .map(|&(c, _)| proof.plan.route(c).unwrap().1.questions.clone())
                    .collect::<Vec<_>>();
                (paths, rows)
            }
            "relocate::insert" => {
                let (proof, paths) = insert::insertion_paths(&unit, f, entry).unwrap();
                let rows = proof
                    .exits
                    .iter()
                    .map(|&(c, _)| proof.plan.route(c).unwrap().1.questions.clone())
                    .collect();
                (paths, rows)
            }
            _ => continue,
        };
        for (mut path, row) in paths.into_iter().zip(rows) {
            let token = path.expected_token(path.root).unwrap();
            let initial = path.state.clone();
            path.state = entry.clone();
            path.slots.clear();
            let reject = |path: &mut Path, b: &mut LogicBudget| {
                assert!(path.expose(&unit, &row, token, b).is_none());
                assert_eq!(path.state, *entry);
                assert!(path.slots.is_empty());
            };
            let slots = path.boundary.input.clone();
            let cells = path.boundary.before.clone();
            for &n in slots.keys() {
                path.boundary.input.remove(&n);
                reject(&mut path, &mut LogicBudget::default());
                path.boundary.input.clone_from(&slots);
            }
            for &k in cells.keys() {
                path.boundary.before.remove(&k);
                reject(&mut path, &mut LogicBudget::default());
                path.boundary.before.clone_from(&cells);
            }
            std::mem::swap(&mut path.layout.forward, &mut path.layout.backward);
            reject(&mut path, &mut LogicBudget::default());
            std::mem::swap(&mut path.layout.forward, &mut path.layout.backward);
            let mut budget = LogicBudget::default();
            path.expose(&unit, &row, token, &mut budget).unwrap();
            assert_eq!(path.state, initial);
            path.state = entry.clone();
            path.slots.clear();
            let mut short = LogicBudget::default();
            short.charge(budget.remaining() + 1).unwrap();
            reject(&mut path, &mut short);
            checked += 1;
        }
    }
    assert_eq!(checked, 7);
}

#[test]
fn returned_edge_labels_cannot_change_a_physical_premise_or_its_output() {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let entry = v.verification().unwrap().functions()[&f.id]
        .cfg()
        .function_entry_state();
    let (proof, original) = paths(&unit, f, entry).unwrap();
    for i in 0..original.len() {
        for j in 0..i {
            let mut plan = proof.plan.clone();
            plan.exchange_guards(i, j);
            // Even before the independent label check, relabeling must
            // not pick another constructor, IH result, or carrier.
            let opened = open_paths(&unit, f, entry, &plan, &mut LogicBudget::default()).unwrap();
            assert_eq!(opened.len(), original.len());
            for (a, b) in opened.iter().zip(&original) {
                assert_eq!(a.state, b.state);
                assert_eq!(a.slots, b.slots);
                assert_eq!(a.direct, b.direct);
                assert_eq!(a.boundary.result, b.boundary.result);
                assert_eq!(a.boundary.output, b.boundary.output);
                assert_eq!(a.boundary.after, b.boundary.after);
                assert_eq!(a.boundary.child_detached(), b.boundary.child_detached());
            }
            assert!(!plan.covers_cases(&proof.exits));
        }
    }
}

#[test]
fn returned_edge_transport_checks_the_whole_forest_before_consuming_either_operand() {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let entry = v.verification().unwrap().functions()[&f.id]
        .cfg()
        .function_entry_state();
    let mut path = paths(&unit, f, entry)
        .unwrap()
        .1
        .into_iter()
        .find(|p| p.direct.is_some())
        .unwrap();
    let parent = path
        .state
        .values
        .iter()
        .find_map(|(&k, _)| path.permission(k).map(|_| k))
        .unwrap();
    let pointer = VirValueId::new(u32::MAX);
    let child = VirValueId::new(u32::MAX - 1);
    let ptr = path.address(CHILD);
    path.state
        .define_value(pointer, AbstractValue::Pointer(ptr))
        .unwrap();
    let detach = I::PermissionDetach {
        result: VirValue {
            id: child,
            ty: VirType::Permission,
        },
        parent,
        pointer,
    };
    let initial = (path.state.clone(), path.slots.clone());
    let reject = |p: &mut Path, op: &I| {
        let before = (p.state.clone(), p.slots.clone());
        assert!(p.transport(op).is_none());
        assert_eq!((&p.state, &p.slots), (&before.0, &before.1));
    };
    for fault in 0..8 {
        let root = path.root;
        let token = path.slots[&root];
        match fault {
            0 => {
                *path.state.value_mut(pointer).unwrap() =
                    AbstractValue::Pointer(AbstractPointer::null())
            }
            1 => path
                .state
                .define_value(child, AbstractValue::Pointer(ptr))
                .unwrap(),
            2 => {
                path.slots.insert(
                    root,
                    token.with_availability(PermissionAvailability::Consumed),
                );
            }
            3 => {
                path.slots.insert(CHILD, token);
            }
            4 => {
                path.slots.insert(REST, token);
            }
            5 => {
                path.slots.insert(SELECTED, token);
            }
            6 => path
                .state
                .define_value(
                    VirValueId::new(u32::MAX - 2),
                    AbstractValue::Permission(token),
                )
                .unwrap(),
            _ => {
                path.slots.remove(&CHILD);
            }
        }
        reject(&mut path, &detach);
        path.state.clone_from(&initial.0);
        path.slots.clone_from(&initial.1);
    }
    path.transport(&detach).unwrap();
    reject(
        &mut path,
        &I::PermissionAttach {
            parent: child,
            child: parent,
        },
    );
    reject(
        &mut path,
        &I::PermissionAttach {
            parent,
            child: parent,
        },
    );
    path.transport(&I::PermissionAttach { parent, child })
        .unwrap();
    assert_eq!(path.slots, initial.1);
    assert!(path.permission(child).is_none());
    path.check_forest().unwrap();
}

#[test]
fn strict_frame_substitutes_the_step_only_once_and_rolls_back_late_failures() {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let (proof, paths) = paths(&unit, f, cfg.function_entry_state()).unwrap();
    let VirLocation::Instruction { block, ordinal, .. } = proof.descent else {
        panic!()
    };
    let b = f.blocks.iter().find(|b| b.id == block).unwrap();
    let i = ordinal as usize;
    let I::Call {
        arguments, results, ..
    } = &b.instructions[i].instruction
    else {
        panic!()
    };
    let states = cfg.block(block).unwrap().instruction_conditional_states();
    let mut calls = 0;
    for mut path in paths.into_iter().filter(|p| p.blocks.contains(&block)) {
        path.state = states[i - 1].cases()[calls].clone();
        path.slots.remove(&path.root).unwrap();
        let before = path.state.clone();
        let slots = path.slots.clone();
        let binding = path.direct.unwrap();
        for fault in 0..9 {
            path.slots.clone_from(&slots);
            path.state.clone_from(&before);
            path.direct = Some(binding);
            let mut out = results.clone();
            match fault {
                0 => path.direct = None,
                1 => path.direct.as_mut().unwrap().child = path.root,
                2 => path.direct.as_mut().unwrap().tail = path.root,
                3 => path.direct.as_mut().unwrap().parent = binding.child,
                4 => {
                    path.slots.remove(&binding.child);
                }
                5 => {
                    path.slots.insert(
                        binding.child,
                        slots[&binding.child].with_availability(PermissionAvailability::Consumed),
                    );
                }
                6 => {
                    path.slots
                        .insert(path.root, path.expected_token(binding.child).unwrap());
                }
                7 => out[1].id = arguments[1],
                _ => out[1].id = out[0].id,
            }
            let prior = (path.state.clone(), path.slots.clone(), path.direct);
            assert!(path.descend(arguments, &out).is_none(), "{calls}/{fault}");
            assert_eq!(
                (&path.state, &path.slots, path.direct),
                (&prior.0, &prior.1, prior.2)
            );
        }
        path.descend(arguments, results).unwrap();
        assert!(path.direct.is_none() && path.remainder().is_none());
        assert!(path.descend(arguments, results).is_none());
        assert_eq!(path.state, states[i].cases()[calls]);
        assert_eq!(
            path.state.allocation(path.root),
            before.allocation(path.root)
        );
        calls += 1;
    }
    assert_eq!(calls, 2);
}

// Drive the physical handoff at the actual call instruction, not at the
// parent return (where the carried reservation has already changed).
fn at_strict_call(
    mut visit: impl FnMut(
        &mut Path,
        Trace,
        &crate::VirAbiSignature,
        VirLocation,
        &[VirValueId],
        &[VirValue],
    ),
) {
    let v = preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let abi = &unit.runtime().abis.function(f.id).unwrap().signature;
    let (proof, paths) = paths(&unit, f, cfg.function_entry_state()).unwrap();
    let VirLocation::Instruction { block, ordinal, .. } = proof.descent else {
        panic!()
    };
    let b = f.blocks.iter().find(|b| b.id == block).unwrap();
    let i = ordinal as usize;
    let I::Call {
        arguments, results, ..
    } = &b.instructions[i].instruction
    else {
        panic!()
    };
    let states = cfg.block(block).unwrap().instruction_conditional_states();
    let mut seen = BTreeSet::new();
    for (index, mut path) in paths
        .into_iter()
        .filter(|p| p.blocks.contains(&block))
        .enumerate()
    {
        assert!(seen.insert(path.boundary.child_detached().unwrap()));
        let trace = path.trace(abi).unwrap();
        path.state = states[i - 1].cases()[index].clone();
        path.slots.remove(&path.root).unwrap();
        visit(&mut path, trace, abi, proof.descent, arguments, results);
    }
    assert_eq!(seen.len(), 2);
}

#[test]
fn strict_handoff_checks_unread_storage_and_rejects_name_capture_atomically() {
    at_strict_call(|path, _, _, _, args, out| {
        let hit = path.boundary.child_detached().unwrap();
        let base = path.state.clone();
        let key = ByteRange::new(16, 24).unwrap(); // relocate::List.key
        let reject = |p: &mut Path| {
            let old = (p.state.clone(), p.slots.clone(), p.direct);
            assert!(p.descend(args, out).is_none());
            assert_eq!((&p.state, &p.slots, p.direct), (&old.0, &old.1, old.2));
            p.state.clone_from(&base);
        };
        for n in [path.root, CHILD, REST] {
            path.state
                .allocation_mut(n)
                .unwrap()
                .forget_validity(key)
                .unwrap();
            reject(path);
            path.state
                .allocation_mut(n)
                .unwrap()
                .mark_uninitialized(key)
                .unwrap();
            reject(path);
        }
        if hit {
            let extra = VirValueId::new(u32::MAX);
            let addr = path.address(SELECTED);
            path.state
                .define_value(extra, AbstractValue::Pointer(addr))
                .unwrap();
            reject(path);
            let token = path.expected_token(REST).unwrap();
            let spent = AbstractPermission::new(
                addr.provenance(),
                token.range(),
                token.access(),
                token.free_capability(),
            )
            .with_availability(PermissionAvailability::Consumed);
            path.state
                .define_value(extra, AbstractValue::Permission(spent))
                .unwrap();
            reject(path);
            for name in [REST, SELECTED] {
                let ptr = path.address(name);
                path.state
                    .allocation_mut(path.root)
                    .unwrap()
                    .record_address_content(path.backward, path.layout.raw, ptr);
                reject(path);
            }
        }
        path.descend(args, out).unwrap();
    });
}

#[test]
fn strict_handoff_hides_only_the_old_suffix_and_forbids_fabricated_member_facts() {
    at_strict_call(|path, trace, abi, site, args, out| {
        let hit = path.boundary.child_detached().unwrap();
        let key = ByteRange::new(16, 24).unwrap();
        let access = path.layout.key.unwrap();
        let word = AbstractValue::U64(U64Interval::exact(42));
        let extra = VirValueId::new(u32::MAX);
        let old = AbstractValue::Pointer(path.address(REST));
        path.state.define_value(extra, old).unwrap();
        for node in [path.root, CHILD, REST] {
            let allocation = path.state.allocation_mut(node).unwrap();
            allocation.mark_initialized(key).unwrap();
            allocation.record_scalar_content(key, access, word);
            assert_eq!(allocation.scalar_content(key, access), Some(word));
        }
        let before = path.state.clone();
        path.descend(args, out).unwrap();
        let observe = |p: &Path| p.observe_cut(&mut trace.clone(), site, abi, &before, args, out);
        observe(path).unwrap();
        assert_eq!(
            path.state.allocation(path.root),
            before.allocation(path.root)
        );
        assert_eq!(
            path.state
                .allocation(CHILD)
                .unwrap()
                .scalar_content(key, access),
            Some(word)
        );
        if !hit {
            assert_eq!(path.state.allocations, before.allocations);
            assert_eq!(path.state.value(extra), Some(&old));
            return;
        }
        assert!(path.state.allocation(REST).is_none());
        assert_ne!(path.state.value(extra), Some(&old));
        assert_eq!(
            path.state
                .allocation(SELECTED)
                .unwrap()
                .scalar_content(key, access),
            None
        );
        let post = path.state.clone();
        for fault in 0..4 {
            path.state.clone_from(&post);
            let member = path.state.allocation_mut(SELECTED).unwrap();
            match fault {
                0 => member.record_scalar_content(key, access, word),
                1 => member.forget_validity(key).unwrap(),
                2 => member.mark_uninitialized(key).unwrap(),
                _ => *path.state.value_mut(extra).unwrap() = old,
            }
            assert!(observe(path).is_none());
        }
    });
}

#[test]
fn recovered_envelopes_follow_every_reservation_including_the_unexported_suffix() {
    use step::{ANSWER as Selected, ITEM as Child, Node::Root, SUFFIX as Rest};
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
                let returned = id(path.permission(values[1]).unwrap().provenance()).unwrap();
                let mut originals: BTreeSet<_> = path.state.allocations.keys().copied().collect();
                assert!(originals.remove(&returned));
                assert_eq!(hidden, originals);
                assert_eq!(hidden.len(), path.slots.len());
                if returned != path.root {
                    assert_eq!(id(path.slots[&returned].provenance()), Some(path.root));
                }
                counts[0] += 1;
                for (parent, token) in path.slots.clone() {
                    counts[1] += 1;
                    path.slots.remove(&parent);
                    assert!(path.export(values).is_none());
                    assert!(!path.slots.contains_key(&parent));
                    // A matching address and provenance are insufficient.
                    path.slots.insert(
                        parent,
                        token.with_availability(PermissionAvailability::Consumed),
                    );
                    assert_eq!(path.slots[&parent].provenance(), token.provenance());
                    assert!(path.export(values).is_none());
                    path.slots.insert(parent, token);
                }
                for (&(node, side), target) in &path.boundary.after {
                    let pointer = if target.is_some() {
                        AbstractPointer::null()
                    } else {
                        path.address(path.root)
                    };
                    let name = path.original(node).unwrap();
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
