//! Real CFG drop snapshots, not synthetic holder IDs or a simulated release.
use super::*;
const OWN: &str = include_str!("../../../../../spec/cases/verify/predicate-split-group-drop.nera");
const LOAN: &str =
    include_str!("../../../../../spec/cases/verify/predicate-split-borrow-drop.nera");

fn split_drop(src: &str, borrowed: bool, first: usize) {
    let out = crate::analyze(&crate::SourceFile::from_text("split.nera", src));
    let unit = out.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0() && report.trust_report().entries().is_empty());
    let f = &unit.runtime().functions[0];
    let cfg = report.functions()[&f.id].cfg();
    let [block] = f.blocks.as_slice() else {
        panic!()
    };
    let states = cfg.blocks()[&block.id].instruction_states().unwrap();
    let drops = block
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, ins)| {
            matches!(ins.instruction, VirInstruction::ObjectDrop { .. }).then_some(i)
        })
        .collect::<Vec<_>>();
    let [one, two] = drops[..] else { panic!() };
    let (before, partial, after) = (&states[one - 1], &states[one], &states[two]);
    let [(holder, true)] = partial.predicate_cleanup_checks()[..] else {
        panic!()
    };
    let original = &before.predicate_instances()[&holder];
    let group = &partial.predicate_instances()[&holder];
    assert!(original.folded && !original.dropping);
    assert!(group.dropping && !group.folded && group.logic_scope.is_none());
    assert!(group.logical_facts.is_empty() && group.logical_witnesses.is_empty());
    assert_eq!(group.resources, original.resources);
    let [a, b] = group.resources.as_slice() else {
        panic!()
    };
    assert_ne!(a.allocation, b.allocation);
    assert_ne!(a.storage.unwrap().0, b.storage.unwrap().0);
    assert!(!after.predicate_instances().contains_key(&holder));
    assert!(after.predicate_cleanup_checks().is_empty());
    let mut early = partial.clone();
    assert!(!early.finish_dropped_predicate(holder));
    assert_eq!(&early, partial);
    let mut damaged = partial.clone();
    for (i, r) in group.resources.iter().enumerate() {
        assert!(!before.predicate_resource_retired(r));
        assert_eq!(partial.predicate_resource_retired(r), i == first);
        assert!(after.predicate_resource_retired(r));
        if borrowed {
            let PermissionAuthority::Loan(id) = r.permission.authority() else {
                panic!()
            };
            let loan = partial.loan(id).unwrap();
            assert_eq!(
                loan.activity(),
                if i == first {
                    LoanActivity::Ended
                } else {
                    LoanActivity::Active
                }
            );
            assert_eq!(loan.authorities().len(), usize::from(i != first));
            assert_eq!(after.loan(id).unwrap().activity(), LoanActivity::Ended);
            assert!(after.loan(id).unwrap().authorities().is_empty());
            assert_eq!(
                after.allocation(r.allocation).unwrap().liveness(),
                LivenessState::Live
            );
            if i == first {
                damaged
                    .loan_mut(id)
                    .unwrap()
                    .set_activity(LoanActivity::Active);
            }
        } else {
            assert_eq!(r.permission.authority(), PermissionAuthority::Owner);
            assert_eq!(
                partial.allocation(r.allocation).unwrap().liveness(),
                if i == first {
                    LivenessState::Dead
                } else {
                    LivenessState::Live
                }
            );
            assert_eq!(
                after.allocation(r.allocation).unwrap().liveness(),
                LivenessState::Dead
            );
            if i == first {
                damaged
                    .allocation_mut(r.allocation)
                    .unwrap()
                    .set_liveness(LivenessState::Live);
            }
        }
    }
    // A moved slot alone is not evidence of death or loan termination.
    assert_eq!(damaged.predicate_cleanup_checks(), [(holder, false)]);
    let snapshot = damaged.clone();
    assert!(!damaged.advance_dropped_predicate(holder));
    assert_eq!(damaged, snapshot);
    if borrowed {
        let (&owner, parent) = after.predicate_instances().first_key_value().unwrap();
        assert_eq!(after.predicate_instances().len(), 1);
        let suspended = &partial.predicate_instances()[&owner];
        assert_eq!(suspended.borrowed_by.len(), 2);
        assert_eq!(suspended.resources, parent.resources);
        assert!(parent.borrowed_by.is_empty() && parent.folded);
        assert_eq!(after.closed_predicate_checks(), [(owner, true)]);
        for (index, r) in group.resources.iter().enumerate() {
            assert_eq!(parent.resources[index].allocation, r.allocation);
            assert_eq!(
                r.permission.authority(),
                PermissionAuthority::Loan(suspended.borrowed_by[&index])
            );
        }
    } else {
        assert!(after.predicate_instances().is_empty());
    }
    let [exit] = cfg.returns() else { panic!() };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    for r in &group.resources {
        let allocation = exit.state().allocation(r.allocation).unwrap();
        assert_eq!(
            (allocation.liveness(), allocation.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    }
}

#[test]
fn split_owner_drop_preserves_the_remaining_member_in_both_orders() {
    split_drop(OWN, false, 1);
    let swapped = OWN.replace(
        "let left=Storage { item:a };\n    let right=Storage { item:b };",
        "let right=Storage { item:b };\n    let left=Storage { item:a };",
    );
    assert_ne!(swapped, OWN);
    split_drop(&swapped, false, 0);
}
#[test]
fn split_loan_drop_restores_the_original_lender_only_after_both_ends() {
    split_drop(LOAN, true, 1);
    let swapped = LOAN
        .replace("item:va", "item:tmp")
        .replace("item:vb", "item:va")
        .replace("item:tmp", "item:vb");
    split_drop(&swapped, true, 0);
}
