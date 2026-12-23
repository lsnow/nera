use super::*;
use crate::VirInstruction as I;

#[test]
fn observed_links_and_recovered_tokens_require_separate_live_evidence() {
    let src = include_str!("../../../../../spec/cases/verify/intrusive-recover.nera");
    let out = crate::analyze(&crate::SourceFile::from_text("recover.nera", src));
    let unit = out.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = &unit.runtime().functions[0];
    let block = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut ids = vec![];
    for (i, op) in block.instructions.iter().enumerate() {
        let I::PermissionDetach {
            parent,
            pointer,
            result,
        } = op.instruction
        else {
            continue;
        };
        let (j, field, access) = block.instructions[..i]
            .iter()
            .enumerate()
            .find_map(|(j, op)| match op.instruction {
                I::Load {
                    result,
                    pointer: field,
                    permission,
                    access,
                } if result.id == pointer && parent == permission => Some((j, field, access)),
                _ => None,
            })
            .unwrap();
        let load = &states[j - 1];
        let input = &states[i - 1];
        let Some(AbstractValue::Pointer(cell)) = load.value(field).copied() else {
            panic!()
        };
        let record = input
            .predicates
            .inductive
            .values()
            .chain(input.predicates.sealed_inductive.values())
            .find(|r| {
                r.construction
                    .step()
                    .is_some_and(|h| h.binding.is_some_and(|b| b.permission == parent))
            })
            .unwrap();
        let module = record.definition.module;
        let head = record.construction.step().unwrap();
        let child = &input.predicates.sealed_inductive[&head.tail];
        let next = child.construction.step().unwrap();
        ids.push((
            record.id,
            child.id,
            head.allocation,
            next.allocation,
            next.permission,
        ));
        assert_eq!(next.attached_to, Some(record.id));
        assert_eq!(next.binding, None);
        assert_eq!(
            input.value(pointer),
            Some(&AbstractValue::Pointer(next.pointer))
        );
        let read = |state: &ResourceState, module, budget: &mut LogicBudget| {
            state.attached_link_read(&record.memory, module, parent, cell, access, budget)
        };
        let mut budget = LogicBudget::default();
        assert_eq!(read(load, module, &mut budget), Some(head.permission));
        assert_eq!(read(load, module + 1, &mut Default::default()), None);
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert_eq!(read(load, module, &mut short), None);
        assert_eq!(load.predicates, input.predicates);
        assert_eq!(load.value(parent), input.value(parent));
        let detach = |state: &ResourceState, budget: &mut LogicBudget| {
            state.detach_permission(parent, pointer, result, budget)
        };
        let original = input.clone();
        let mut budget = LogicBudget::default();
        let moved = detach(input, &mut budget).unwrap();
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert_eq!(detach(input, &mut short), Err(PredicateError::Budget));
        assert_eq!(*input, original);
        assert_eq!(moved.predicates, states[i].predicates);
        assert_eq!(moved.allocations(), input.allocations());
        assert_eq!(moved.value(parent), input.value(parent));
        let mut expected = child.clone();
        let token = expected.construction.step_mut().unwrap();
        token.attached_to = None;
        token.binding = Some(PredicateBinding {
            pointer,
            permission: result.id,
        });
        assert_eq!(moved.predicates.sealed_inductive[&child.id], expected);
        assert_eq!(read(&moved, module, &mut Default::default()), None);
        let mut duplicate = result;
        duplicate.id = VirValueId::new(990);
        assert!(
            moved
                .detach_permission(parent, pointer, duplicate, &mut Default::default())
                .is_err()
        );
        let restored = moved
            .attach_permission(parent, result.id, &mut Default::default())
            .unwrap();
        assert_eq!(restored.predicates, input.predicates);
        // Matched pointer bits alone cannot authorize a non-existent slot,
        // nor can a slot alone supply a missing Load or its frozen witness.
        for mutation in 0..6 {
            let mut bad = input.clone();
            let hidden = bad.predicates.sealed_inductive.get_mut(&child.id).unwrap();
            match mutation {
                0 => hidden.construction.step_mut().unwrap().attached_to = None,
                1 => hidden.construction.step_mut().unwrap().attached_to = Some(child.id),
                2 => hidden.stale = true,
                3 => bad
                    .define_value(duplicate.id, AbstractValue::Permission(next.permission))
                    .unwrap(),
                4 => bad
                    .allocation_mut(head.allocation)
                    .unwrap()
                    .clear_address_contents(),
                _ => hidden.arguments.swap(0, 1),
            }
            let frozen = bad.clone();
            assert_eq!(
                read(&bad, module, &mut Default::default()),
                None,
                "{mutation}"
            );
            if mutation < 4 {
                assert!(detach(&bad, &mut Default::default()).is_err());
            }
            assert_eq!(bad, frozen);
        }
        if let Some(holder) = input
            .predicates
            .inductive
            .keys()
            .find(|h| input.has_detached_head(**h))
        {
            assert_eq!(ids.len(), 5); // U -> V while X is independently held
            let mut bad = input.clone();
            bad.predicates
                .inductive
                .get_mut(holder)
                .unwrap()
                .opening
                .as_mut()
                .unwrap()
                .tail = cleanup::TailReceipt::Pending;
            assert!(detach(&bad, &mut Default::default()).is_err());
            assert_eq!(read(&bad, module, &mut Default::default()), None);
        }
    }
    let [ha, ax, xb, bq, uv, ux, xv] = ids[..] else {
        panic!()
    };
    assert_eq!((ha.1, ax.1, xb.1), (ax.0, xb.0, bq.0));
    assert_eq!((ux.1, ux.3), (xv.0, xv.2));
    assert_ne!(ax.1, ux.1); // new membership
    assert_ne!(uv.1, xv.1);
    assert_eq!((ax.3, ax.4), (ux.3, ux.4)); // same physical owners
    assert_eq!((uv.3, uv.4), (xv.3, xv.4));
}
