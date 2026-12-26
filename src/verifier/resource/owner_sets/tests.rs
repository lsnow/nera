use super::*;
use crate::{SourceFile, verification::verify_source};
use Place::{Independent, Set};
const FLAT: &str = include_str!("../../../../tests/support/owner-sets.nera");
const TREE: &str = include_str!("../../../../spec/cases/verify/intrusive-compose.nera");

// Preserve real allocation sites, current SSA values and all hidden metadata.
pub(super) fn fixture(
    text: &str,
    stop: impl Fn(&I) -> bool,
    run: impl FnOnce(
        Partition,
        &VirMemorySchema,
        &ResourceState,
        &ResourceState,
        VirLocation,
        &I,
        Vec<Claim>,
    ),
) {
    let v = verify_source(&SourceFile::from_text("set.nera", text), Default::default());
    assert!(v.is_checked());
    let u = v.validated_unit().unwrap().runtime();
    let f = &u.functions[0];
    let b = &f.blocks[0];
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let states = cfg.block(b.id).unwrap().instruction_states().unwrap();
    let mut partition = Partition::default();
    let mut owners = vec![];
    for (i, op) in b.instructions.iter().enumerate() {
        let site = VirLocation::Instruction {
            function: f.id,
            block: b.id,
            ordinal: i as u64,
        };
        let before = if i == 0 {
            cfg.function_entry_state()
        } else {
            &states[i - 1]
        };
        if stop(&op.instruction) {
            return run(
                partition,
                u.memory,
                before,
                &states[i],
                site,
                &op.instruction,
                owners,
            );
        }
        if let Some(Event::Acquired { binding, .. }) = partition
            .step(u.memory, site, &op.instruction, before, &states[i])
            .unwrap()
        {
            owners.push(Claim {
                binding,
                revision: 0,
            });
        }
    }
    panic!("fixture did not reach the requested operation");
}

#[test]
fn the_last_owner_and_commit_budget_are_checked_before_any_member_moves() {
    fixture(
        FLAT,
        |i| matches!(i, I::Store { .. }),
        |mut ledger, memory, state, _, site, _, owners| {
            let mut c = Change {
                before: site,
                from: Independent,
                to: Set(1),
                owners: owners.clone(),
            };
            ledger
                .change(state, memory, &c, &mut LogicBudget::default())
                .unwrap();
            c.from = Set(1);
            c.to = Set(2);
            c.owners = vec![owners[1], owners[3]];
            for x in &mut c.owners {
                x.revision = 1;
            }
            let original = ledger.clone();
            let last = owners[3].binding;
            let id = Id::vir_allocation_site(last.pointer);
            let Some(AbstractValue::Permission(real)) = state.value(last.permission).copied()
            else {
                panic!()
            };
            for fault in 0..12 {
                let mut s = state.clone();
                let mut budget = LogicBudget::default();
                let p = match s.value_mut(last.permission).unwrap() {
                    AbstractValue::Permission(p) => p,
                    _ => panic!(),
                };
                match fault {
                    0 => p.range = AbstractByteRange::Exact(ByteRange::new(0, 8).unwrap()),
                    1 => p.free = FreeCapability::No,
                    2 => p.access = AccessPermission::Read,
                    3 => p.authority = PermissionAuthority::Loan(VirLoanId::new(1)),
                    4 => p.availability = PermissionAvailability::Consumed,
                    5 => {
                        p.provenance = AbstractProvenance::Known(Id::vir_allocation_site(
                            owners[0].binding.pointer,
                        ))
                    }
                    6 => s
                        .define_value(VirValueId::new(999), AbstractValue::Permission(real))
                        .unwrap(),
                    7 => s
                        .define_loan(
                            VirLoanId::new(1),
                            AbstractLoan::new(
                                real.provenance(),
                                ByteRange::new(0, 8).unwrap(),
                                VirLoanKind::Shared,
                                VirBorrowRegionId::new(0),
                                None,
                                LoanActivity::Active,
                            ),
                        )
                        .unwrap(),
                    8 => s.allocation_mut(id).unwrap().mark_dead(),
                    9 => s
                        .allocation_mut(id)
                        .unwrap()
                        .forget_validity(ByteRange::new(0, 8).unwrap())
                        .unwrap(),
                    10 => s.mark_loan_precision_loss(LoanPrecisionLoss::LoanJoin),
                    _ => budget.charge(budget.remaining() - 3).unwrap(),
                }
                let error = ledger.change(&s, memory, &c, &mut budget).unwrap_err();
                match fault {
                    11 => assert_eq!(error, E::Budget),
                    10 => assert!(matches!(error, E::Owner(_, _, PredicateError::Borrowed))),
                    _ => assert!(
                        matches!(error,E::Owner(at,got,_) if at==site && got==id),
                        "{fault}: {error:?}"
                    ),
                }
                assert_eq!(ledger, original, "fault {fault}");
            }
            ledger
                .change(state, memory, &c, &mut LogicBudget::default())
                .unwrap();
            let mut rest = Change {
                before: site,
                from: Set(1),
                to: Independent,
                owners: vec![owners[0], owners[2]],
            };
            for x in &mut rest.owners {
                x.revision = 1;
            }
            ledger
                .change(state, memory, &rest, &mut LogicBudget::default())
                .unwrap();
        },
    );
}

#[test]
fn a_real_closed_child_is_not_an_independent_owner_even_with_its_original_binding() {
    fixture(
        TREE,
        |i| matches!(i, I::PermissionAttachAt { .. }),
        |mut ledger, memory, state, _, site, op, owners| {
            let I::PermissionAttachAt { child, .. } = op else {
                panic!()
            };
            let claim = owners
                .into_iter()
                .find(|c| c.binding.permission == *child)
                .unwrap();
            let c = Change {
                before: site,
                from: Independent,
                to: Set(1),
                owners: vec![claim],
            };
            let original = ledger.clone();
            assert_eq!(
                ledger.change(state, memory, &c, &mut LogicBudget::default()),
                Err(E::Owner(
                    site,
                    Id::vir_allocation_site(claim.binding.pointer),
                    PredicateError::MissingAuthority
                ))
            );
            assert_eq!(ledger, original);
        },
    );
}

#[test]
fn only_the_actual_free_consuming_the_current_permission_retires_the_duty() {
    fixture(
        FLAT,
        |i| matches!(i, I::Free { .. }),
        |mut ledger, memory, before, after, site, op, _| {
            let I::Free {
                pointer,
                permission,
            } = *op
            else {
                panic!()
            };
            let id = Id::vir_allocation_site(pointer);
            let original = ledger.clone();
            for fault in 0..4 {
                let mut bad = after.clone();
                match fault {
                    0 => bad
                        .allocation_mut(id)
                        .unwrap()
                        .set_liveness(LivenessState::Live),
                    1 => bad
                        .allocation_mut(id)
                        .unwrap()
                        .set_ownership(OwnershipState::Owned),
                    2 => *bad.value_mut(permission).unwrap() = *before.value(permission).unwrap(),
                    _ => bad
                        .define_value(VirValueId::new(999), *before.value(permission).unwrap())
                        .unwrap(),
                }
                assert_eq!(
                    ledger.step(memory, site, op, before, &bad),
                    Err(E::Release(site, id))
                );
                assert_eq!(original, ledger);
            }
            assert!(
                matches!(ledger.step(memory,site,op,before,after),Ok(Some(Event::Released{id:got,..})) if got==id)
            );
            assert_eq!(
                ledger.step(memory, site, op, before, after),
                Err(E::Binding(site, id))
            );
        },
    );
}
