use super::*;
use crate::VirInstruction as I;

#[test]
fn growing_a_window_requires_the_live_unchanged_prefix_and_exact_debt() {
    let src = include_str!("../../../../../spec/cases/verify/intrusive-window.nera");
    let output = crate::analyze(&crate::SourceFile::from_text("window.nera", src));
    let program = output.vir().unwrap().resolve().unwrap();
    let [main, edit, _] = program.runtime().functions else {
        panic!()
    };
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let cfg = report.functions()[&edit.id].cfg();
    let b = edit
        .blocks
        .iter()
        .find(|b| {
            b.instructions
                .iter()
                .any(|i| matches!(i.instruction, I::Write { .. }))
        })
        .unwrap();
    let I::LoanBeginChecked { effect, .. } = b.instructions[0].instruction else {
        panic!()
    };
    let block = cfg.block(b.id).unwrap();
    let input = block.entry_state().unwrap();
    let snapshots = block.instruction_states().unwrap();
    let memory = program.runtime().memory;
    let access = input
        .sealed_segment(&mut LogicBudget::default())
        .unwrap()
        .access;
    let replay = |s: &ResourceState, budget: &mut LogicBudget| {
        s.prepare_checked_child_borrow(memory, effect, access, budget)
    };
    let mut budget = LogicBudget::default();
    let (candidate, pointer) = replay(input, &mut budget).unwrap();
    assert_eq!(candidate.allocations(), snapshots[0].allocations());
    assert_eq!(candidate.values(), input.values());
    assert_eq!(candidate.predicates, input.predicates);
    assert_eq!(candidate.loans(), input.loans());
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(replay(input, &mut short).is_err());
    let AbstractProvenance::Known(id) = pointer.provenance() else {
        panic!()
    };
    let first = input
        .allocations()
        .iter()
        .find_map(|(&id, a)| (a.cursor.as_ref()?.depth == 0).then_some(id))
        .unwrap();
    let slot = *input.allocation(first).unwrap().cursor.as_deref().unwrap();
    let key = match *input
        .loan(slot.site)
        .unwrap()
        .authorities()
        .first()
        .unwrap()
    {
        AbstractLoanAuthority::Value(key) => key,
        _ => panic!(),
    };
    for mutation in 0..10 {
        let mut bad = input.clone();
        match mutation {
            0 => bad.allocation_mut(first).unwrap().clear_address_contents(),
            1 => {
                bad.allocation_mut(first)
                    .unwrap()
                    .cursor
                    .as_mut()
                    .unwrap()
                    .epoch += 1
            }
            2 => {
                bad.allocation_mut(first)
                    .unwrap()
                    .cursor
                    .as_mut()
                    .unwrap()
                    .depth += 1
            }
            3 => {
                bad.allocation_mut(first)
                    .unwrap()
                    .cursor
                    .as_mut()
                    .unwrap()
                    .instance += 1
            }
            4 => bad
                .loan_mut(slot.site)
                .unwrap()
                .set_activity(LoanActivity::Ended),
            5 => {
                bad.values.remove(&key);
            }
            6 => {
                bad.allocations.remove(&first);
                assert!(input.join(&bad).is_err());
            }
            7 => {
                bad.allocation_mut(first).unwrap().cursor = None;
                assert!(input.join(&bad).is_err());
            }
            8 => bad
                .loan_mut(slot.site)
                .unwrap()
                .add_authority(VirValueId::new(999)),
            _ => bad.predicates.inductive.values_mut().next().unwrap().stale = true,
        }
        let before = bad.clone();
        assert!(replay(&bad, &mut Default::default()).is_err(), "{mutation}");
        assert_eq!(bad, before);
    }
    // Inspect the actual transferred states, not a reconstructed list of addresses.
    let writes = b
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| matches!(op.instruction, I::Write { .. }).then_some(i))
        .collect::<Vec<_>>();
    assert_eq!(writes.len(), 8);
    let mid = &snapshots[writes[3]];
    let restored = &snapshots[writes[7]];
    for (state, complete) in [(mid, false), (restored, true)] {
        assert_eq!(state.predicates, input.predicates);
        let original = state.predicates.inductive.values().next().unwrap();
        assert_eq!(
            closed::check(state, original, &mut Default::default()),
            Err(InductiveCheckError::Resource(PredicateError::Borrowed))
        );
        assert_eq!(state.allocations().len(), 4);
        for (&allocation, a) in state.allocations() {
            let Some(slot) = a.cursor.as_deref() else {
                continue;
            };
            assert_eq!(a.ownership(), OwnershipState::Unowned);
            let loan = state.loan(slot.site).unwrap();
            assert_eq!(loan.provenance(), AbstractProvenance::Known(allocation));
            assert_eq!(loan.activity(), LoanActivity::Active);
            assert_eq!(loan.kind(), crate::VirLoanKind::Mutable);
            assert_eq!(loan.authorities().len(), 1);
            let snapshot = candidate.allocation(allocation).unwrap();
            assert_eq!(contents::restored(a, snapshot, true), complete);
        }
    }
    assert_eq!(
        mid.allocation(id).unwrap().cursor.as_ref().unwrap().depth,
        2
    );
    // The callee's temporary views did not replace any part of the caller's
    // seven-node permission chain. Only the root carrier is rebound.
    let b = &main.blocks[0];
    let i = b
        .instructions
        .iter()
        .position(|op| matches!(&op.instruction,I::Call{target,..} if target.symbol==edit.name))
        .unwrap();
    let states = report.functions()[&main.id]
        .cfg()
        .block(b.id)
        .unwrap()
        .instruction_states()
        .unwrap();
    let (before, after) = (&states[i - 1], &states[i]);
    assert_eq!(before.allocations(), after.allocations());
    assert_eq!(
        before.predicates.sealed_inductive,
        after.predicates.sealed_inductive
    );
    assert_eq!(
        before
            .predicates
            .sealed_inductive
            .values()
            .filter(|r| r
                .construction
                .step()
                .is_some_and(|h| h.attached_to.is_some()))
            .count(),
        6
    );
    assert_eq!(
        before.predicates.inductive.values().next().unwrap().id,
        after.predicates.inductive.values().next().unwrap().id
    );
}
