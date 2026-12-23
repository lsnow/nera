use super::*;
use decomposition::{DecompositionRequest, check_decomposition};

#[test]
fn extraction_reinsertion_retires_old_cuts_and_preserves_every_framed_slot() {
    let src = include_str!("../../../../../../../spec/cases/verify/intrusive-reinsert.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("move.nera", src));
    let unit = output.vir().unwrap().resolve().unwrap();
    let (initial, call, root, report) = input(&unit);
    assert!(report.is_memory_checked_core0());
    let [main, take, _] = unit.runtime().functions else {
        panic!()
    };
    let cfg = report.functions()[&main.id].cfg();
    let before = path(&initial, root);
    let (&other, untouched) = initial
        .predicates
        .inductive
        .iter()
        .find(|(h, _)| **h != root)
        .unwrap();
    let second = path(&initial, other);
    assert_eq!((before.len(), second.len()), (6, 3));
    let x = before[2];
    let owner = x.construction.step().unwrap();
    let transfer = |s: &ResourceState, budget: &mut LogicBudget| {
        transfer_segment_extraction(s, &unit, call, root, before[0].id, REMOVED, budget)
    };
    let mut budget = LogicBudget::default();
    let t = transfer(&initial, &mut budget).unwrap();
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert_eq!(transfer(&initial, &mut short).unwrap_err(), Error::Budget);
    assert_eq!(t.suspended.predicates.inductive.len(), 1);
    assert_eq!(
        t.suspended.inductive_predicate_instance(other),
        Some(untouched)
    );
    assert_eq!(path(&t.suspended, other), second);
    assert_eq!(t.members.len(), 5);
    for mutation in 0..5 {
        let mut bad = initial.clone();
        let child = bad
            .predicates
            .sealed_inductive
            .get_mut(&second[1].id)
            .unwrap();
        match mutation {
            0 => child.stale = true,
            1 => child.construction.step_mut().unwrap().attached_to = Some(x.id),
            2 => child.construction.step_mut().unwrap().tail = before.last().unwrap().id,
            3 => child.construction.step_mut().unwrap().allocation = owner.allocation,
            _ => {
                bad.predicates
                    .sealed_inductive
                    .insert(InductiveInstanceId(990), second[2].clone());
            }
        }
        let frozen = bad.clone();
        assert!(transfer(&bad, &mut Default::default()).is_err());
        assert_eq!(bad, frozen);
    }
    let VirLocation::Instruction { block, ordinal, .. } = t.sites.location else {
        panic!()
    };
    let b = main.blocks.iter().find(|b| b.id == block).unwrap();
    let analysis = &cfg.blocks()[&block];
    let states = analysis.instruction_states().unwrap();
    let i = ordinal as usize;
    let pending = if i == 0 {
        analysis.entry_state().unwrap()
    } else {
        &states[i - 1]
    };
    let unpacked = &states[i];
    assert_eq!(pending.pending_result(), Some(root));
    let eliminate =
        |s: &ResourceState| s.unpack_result(t.sites.location, &b.instructions[i].instruction);
    assert_eq!(eliminate(pending).as_ref(), Some(unpacked));
    for mutation in 0..4 {
        let mut bad = pending.clone();
        match mutation {
            0 => bad.next_predicate_scope += 1,
            1 => bad.predicates.inductive.get_mut(&other).unwrap().stale = true,
            2 => bad.predicates.sealed_inductive.clear(),
            _ => {
                bad.predicates
                    .inductive
                    .get_mut(&other)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap()
                    .binding = None
            }
        }
        assert!(eliminate(&bad).is_none());
    }
    let Some(Obligation::Detached(holder, receipt)) = unpacked.predicates.extraction else {
        panic!()
    };
    let mut lost = unpacked.clone();
    lost.predicates.inductive.remove(&holder);
    assert_eq!(lost.unaccounted_result(), Some(holder));
    let moved = unpacked
        .inductive_predicate_instance(holder)
        .unwrap()
        .construction
        .step()
        .unwrap();
    assert_eq!(moved.allocation, owner.allocation);
    assert_eq!(moved.permission, owner.permission);
    assert_ne!(x.id, receipt);
    let miss = b
        .instructions
        .iter()
        .position(|op| matches!(&op.instruction,I::Call{target,..} if target.symbol==take.name))
        .unwrap();
    let rebuilt = &states[miss - 1];
    assert!(rebuilt.predicates.extraction.is_none());
    assert!(!rebuilt.predicates.contains(&holder));
    let chain = path(rebuilt, other);
    let current = chain[1];
    let head = current.construction.step().unwrap();
    assert_eq!(head.allocation, owner.allocation);
    assert_eq!(head.permission, owner.permission);
    assert_eq!(head.attached_to, Some(chain[0].id));
    assert_eq!(head.binding, None);
    assert_eq!(chain.last(), second.last());
    assert_ne!(chain[0].id, second[0].id);
    assert_ne!(chain[2].id, second[1].id);
    assert_eq!(
        path(unpacked, root)
            .iter()
            .map(|r| r.id)
            .collect::<Vec<_>>(),
        path(rebuilt, root).iter().map(|r| r.id).collect::<Vec<_>>()
    );
    for h in [root, other] {
        for cut in [x.id, receipt, current.id, second[1].id] {
            let check = check_decomposition(
                rebuilt,
                DecompositionRequest {
                    holder: h,
                    instance: rebuilt.predicates.inductive[&h].id,
                    cut,
                    module: 0,
                },
                &mut Default::default(),
            );
            assert_eq!(check.is_ok(), h == other && cut == current.id);
        }
    }
    // While the miss on the original list is pending, the *new* owner
    // chain is a frame and must be completely untouched, including Base.
    assert_eq!(path(&states[miss], other), chain);
    for r in chain.iter().filter_map(|r| r.construction.step()) {
        assert_eq!(
            rebuilt.allocation(r.allocation),
            states[miss].allocation(r.allocation)
        );
    }
}
