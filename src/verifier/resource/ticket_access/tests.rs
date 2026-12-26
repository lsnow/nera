use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

#[test]
fn the_real_preload_loan_cannot_be_replaced_by_a_coordinate_or_a_closed_poststate() {
    let files = [
        (
            "pool",
            include_str!("../../../../spec/cases/modules/pool/pool.nera"),
        ),
        (
            "handles",
            include_str!("../../../../spec/cases/modules/graph/handles.nera"),
        ),
    ];
    let db = SourceDatabase::new(
        files
            .map(|(name, text)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
            })
            .to_vec(),
    )
    .unwrap();
    let v = CompilerSession::modules(db, Default::default(), "handles::main")
        .unwrap()
        .verify("handles")
        .unwrap();
    assert!(v.is_checked());
    let r = v.validated_unit().unwrap().runtime();
    let f = r.functions.iter().find(|f| f.name == "pool::get").unwrap();
    let cfg = v.verification().unwrap().functions()[&f.id].cfg();
    let mut checked = 0;
    for b in &f.blocks {
        for (i, op) in b.instructions.iter().enumerate() {
            let I::Load {
                pointer,
                permission,
                ..
            } = op.instruction
            else {
                continue;
            };
            let Some(I::IndexAddress { result, .. }) =
                i.checked_sub(1).map(|j| &b.instructions[j].instruction)
            else {
                continue;
            };
            assert_eq!(result.id, pointer);
            let states = cfg.block(b.id).unwrap().instruction_conditional_states();
            let s = &states[i - 1].cases()[0];
            let Some(AbstractValue::Pointer(ptr)) = s.value(pointer).copied() else {
                panic!()
            };
            let receiver = ptr.provenance();
            let AbstractProvenance::Known(id) = receiver else {
                panic!()
            };
            let Some(AbstractValue::Permission(p)) = s.value(permission) else {
                panic!()
            };
            let PermissionAuthority::Loan(loan) = p.authority() else {
                panic!()
            };
            let range =
                ByteRange::from_start_and_length(ptr.offset_bytes().exact_value().unwrap(), 8)
                    .unwrap();
            let read = Read {
                site: VirLocation::Instruction {
                    function: f.id,
                    block: b.id,
                    ordinal: i as u64,
                },
                slot: checked,
                range,
                pointer,
                permission,
                loan,
            };
            assert!(read.authorized_in(s, receiver));
            assert!(!read.authorized_in(&states[i].cases()[0], receiver));
            let copy = b.parameters[3].id;
            assert!(
                !Read {
                    permission: copy,
                    ..read
                }
                .authorized_in(s, receiver)
            );
            for fault in 0..12 {
                let mut bad = s.clone();
                let Some(AbstractValue::Permission(token)) = bad.value_mut(permission) else {
                    panic!()
                };
                match fault {
                    0 => token.availability = PermissionAvailability::Consumed,
                    1 => token.authority = PermissionAuthority::Owner,
                    2 => token.free = FreeCapability::Yes,
                    3 => token.range = AbstractByteRange::Unknown,
                    4 => bad
                        .loan_mut(loan)
                        .unwrap()
                        .set_activity(LoanActivity::Suspended),
                    5 => bad
                        .loan_mut(loan)
                        .unwrap()
                        .set_activity(LoanActivity::Ended),
                    6 => {
                        bad.loan_mut(loan).unwrap().add_authority(copy);
                    }
                    7 => bad.mark_loan_precision_loss(LoanPrecisionLoss::LoanJoin),
                    8 => bad.allocation_mut(id).unwrap().mark_dead(),
                    9 => bad
                        .allocation_mut(id)
                        .unwrap()
                        .forget_validity(range)
                        .unwrap(),
                    10 => {
                        *bad.value_mut(pointer).unwrap() = AbstractValue::Pointer(
                            ptr.with_domain(crate::VirPointerDomain::Unknown),
                        )
                    }
                    _ => bad
                        .allocation_mut(id)
                        .unwrap()
                        .mark_uninitialized(range)
                        .unwrap(),
                }
                assert!(!read.authorized_in(&bad, receiver), "fault {fault}");
            }
            checked += 1;
        }
    }
    assert_eq!(checked, 2);
}
