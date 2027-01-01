use super::*;

#[test]
fn local_binders_avoid_actual_owners_aliases_links_and_consumed_tokens() {
    let v = super::super::frontier::tests::preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    for f in unit.runtime().functions {
        let inverse = match f.name.as_str() {
            "relocate::take" => false,
            "relocate::insert" => true,
            _ => continue,
        };
        let entry = v.verification().unwrap().functions()[&f.id]
            .cfg()
            .function_entry_state();
        let open = |state: &ResourceState| {
            if inverse {
                insert::insertion_paths(&unit, f, state).unwrap().1
            } else {
                paths(&unit, f, state).unwrap().1
            }
        };
        let path = open(entry).remove(0);
        let abi = &unit.runtime().abis.function(f.id).unwrap().signature;
        let block = f.blocks.iter().find(|b| b.id == f.entry).unwrap();
        // Rebind an actual input pair before the constructor opens. Each
        // old spelling is a legal root or independent owner, not reserved.
        for (index, binding) in abi.parameters().iter().enumerate() {
            if binding.interface().transfer != VirInterfaceTransfer::Move {
                continue;
            }
            let &[a, p] = binding.parameter_slots() else {
                panic!()
            };
            let role = [Node::Root, step::ITEM][index];
            let old = path.original(role).unwrap();
            for n in 0..3 {
                let name = AbstractAllocationId::External(u32::MAX - n);
                let mut state = entry.clone();
                let object = state.allocations.remove(&old).unwrap();
                assert!(state.allocations.insert(name, object).is_none());
                *state.value_mut(block.parameters[a as usize].id).unwrap() =
                    AbstractValue::Pointer(path.address(name));
                let token = path.expected_token(old).unwrap();
                *state.value_mut(block.parameters[p as usize].id).unwrap() =
                    AbstractValue::Permission(AbstractPermission::new(
                        AbstractProvenance::Known(name),
                        token.range(),
                        token.access(),
                        token.free_capability(),
                    ));
                for candidate in open(&state) {
                    assert_eq!(candidate.original(role), Some(name));
                    let width = candidate.spine.prefix().names().len()
                        + usize::from(inverse || !candidate.spine.prefix().closed());
                    assert_eq!(candidate.bindings.len(), width);
                    assert_eq!(
                        candidate.bindings.values().collect::<BTreeSet<_>>().len(),
                        width
                    );
                    candidate.trace(abi).unwrap();
                }
            }
        }
        let ext = |i: u32| AbstractAllocationId::External(u32::MAX - i);
        let mut state = entry.clone();
        let token = path.expected_token(path.root).unwrap();
        state.values.insert(
            VirValueId::new(900),
            AbstractValue::Pointer(path.address(ext(0))),
        );
        state.values.insert(
            VirValueId::new(901),
            AbstractValue::Permission(
                AbstractPermission::new(
                    AbstractProvenance::Known(ext(2)),
                    token.range(),
                    token.access(),
                    token.free_capability(),
                )
                .with_availability(PermissionAvailability::Consumed),
            ),
        );
        for (range, i) in [(path.forward, 4), (path.backward, 5)] {
            state
                .allocation_mut(path.root)
                .unwrap()
                .record_address_content(range, path.layout.raw, path.address(ext(i)));
        }
        let names: Vec<_> = local_names(&state, path.layout, path.forward, path.backward)
            .take(3)
            .collect();
        assert_eq!(names, [ext(1), ext(3), ext(6)]);
    }
}

#[test]
fn local_binders_check_every_actual_return_original_before_projection() {
    let v = super::super::frontier::tests::preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let mut rows = 0;
    for name in ["relocate::take", "relocate::insert"] {
        let f = runtime.functions.iter().find(|f| f.name == name).unwrap();
        let abi = &runtime.abis.function(f.id).unwrap().signature;
        let cfg = v.verification().unwrap().functions()[&f.id].cfg();
        let opened = cfg
            .block(f.entry)
            .unwrap()
            .entry_conditional_state()
            .cases();
        for (i, t) in cfg.segment_traces.iter().enumerate() {
            let exit = cfg.returns()[i].observation_state();
            t.envelope(abi).unwrap();
            t.frozen_originals(&opened[i], exit).unwrap();
            rows += 1;
            for j in 0..t.delivered.len() {
                let mut bad = t.clone();
                bad.delivered[j] = AbstractAllocationId::External(551);
                assert!(bad.envelope(abi).is_none());
                assert!(bad.frozen_originals(&opened[i], exit).is_none());
                for k in 0..j {
                    let mut reordered = t.clone();
                    reordered.delivered.swap(j, k);
                    reordered.frozen_originals(&opened[i], exit).unwrap();
                    assert!(reordered.envelope(abi).is_none());
                }
            }
            for role in t.originals.keys() {
                let mut bad = t.clone();
                bad.originals
                    .insert(*role, AbstractAllocationId::External(552));
                assert!(bad.frozen_originals(&opened[i], exit).is_none());
                // The hidden tail is locally alpha-convertible. The frozen
                // premise and the sibling continuation are not.
                assert_eq!(
                    bad.envelope(abi).is_some(),
                    *role == step::SUFFIX && t.outcome() == Some(true)
                );
            }
        }
    }
    assert_eq!(rows, 7);
}

#[test]
fn local_binders_reject_partial_and_capturing_recursive_result_renamings() {
    let v = super::super::frontier::tests::preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let f = runtime
        .functions
        .iter()
        .find(|f| f.name == "relocate::take")
        .unwrap();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let abi = &runtime.abis.function(f.id).unwrap().signature;
    let hit = cfg
        .segment_traces
        .iter()
        .find(|t| t.outcome() == Some(true))
        .unwrap();
    let miss = cfg
        .segment_traces
        .iter()
        .find(|t| t.outcome() == Some(false))
        .unwrap();
    assert_eq!(hit.strict_input(), miss.strict_input());
    for row in [hit, miss] {
        let mut bad = row.clone();
        bad.cut.as_mut().unwrap().owner_slots.swap(0, 1);
        assert!(bad.outcome().is_none());
        let mut bad = row.clone();
        bad.cut
            .clone_from(if row == hit { &miss.cut } else { &hit.cut });
        assert!(bad.envelope(abi).is_none());
    }
    for name in hit
        .originals
        .values()
        .copied()
        .chain([AbstractAllocationId::External(725)])
    {
        for mask in 0..16 {
            let mut changed = hit.clone();
            let cut = changed.cut.as_mut().unwrap();
            let [AbstractValue::Pointer(a), AbstractValue::Permission(p)] =
                cut.results.as_mut_slice()
            else {
                panic!()
            };
            let provenance = AbstractProvenance::Known(name);
            if mask & 1 != 0 {
                *a = AbstractPointer::new(provenance, a.offset_bytes(), a.alignment())
                    .with_memory_access(a.memory_access());
            }
            if mask & 2 != 0 {
                *p =
                    AbstractPermission::new(provenance, p.range(), p.access(), p.free_capability());
            }
            if mask & 4 != 0 {
                cut.exposed.allocation = name;
            }
            if mask & 8 != 0 {
                changed.delivered[0] = name;
            }
            let valid = mask == 0 || (mask == 15 && !hit.originals.values().any(|v| *v == name));
            assert_eq!(changed.selection().is_some(), valid, "{name:?} {mask}");
            assert_eq!(changed.envelope(abi).is_some(), valid);
        }
    }
}

#[test]
fn observed_prefix_requires_both_the_read_and_its_actual_input_on_every_physical_exit() {
    let v = super::super::frontier::tests::preview();
    let runtime = v.validated_unit().unwrap().runtime();
    let mut rows = 0;
    for (name, inverse) in [("relocate::take", false), ("relocate::insert", true)] {
        let f = runtime.functions.iter().find(|f| f.name == name).unwrap();
        let traces = &v.verification().unwrap().functions()[&f.id]
            .cfg()
            .segment_traces;
        for t in traces {
            rows += 1;
            let valid = |candidate: &Trace| {
                if inverse {
                    candidate.placement(t.occupied()).is_some()
                } else {
                    candidate.selection().is_some()
                }
            };
            assert!(valid(t));
            for other in traces {
                let mut changed = t.clone();
                changed.prefix = other.prefix.clone();
                assert_eq!(valid(&changed), t.prefix == other.prefix);
            }
            for &owner in t.prefix.names() {
                if t.prefix.read(owner).is_none() {
                    continue;
                }
                let mut missing = t.clone();
                missing
                    .accesses
                    .retain(|&((write, n, field), _)| write || n != owner || field != t.links[0]);
                assert!(!valid(&missing));
            }
            let mut bad = t.clone();
            bad.prefix = word::Prefix::new(Node::Root);
            assert!(!valid(&bad));
            bad.prefix.record(Node::Root, Some(step::ANSWER)).unwrap();
            assert!(!valid(&bad));
            if !inverse && t.occupied() {
                let mut inverted = t.clone();
                let index = |n| {
                    t.accesses
                        .iter()
                        .position(|a| a.0 == (false, n, t.links[0]))
                        .unwrap()
                };
                inverted.accesses.swap(index(Node::Root), index(step::ITEM));
                assert!(!valid(&inverted));
            }
        }
    }
    assert_eq!(rows, 7);
}
