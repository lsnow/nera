//! N04: observe real loan ends and reject the specific conflicting operation.
use super::*;
use nera::{LoanActivity, ResourceFailure, VirInstruction, verifier::PredicateError};

const SOURCE: &str = include_str!("../../spec/cases/verify/node-lifetime.nera");

#[test]
fn n04_each_borrow_ends_before_relink_or_release() {
    frontend_checks::checked("node-lifetime.nera", SOURCE, 42);
    let output = frontend_checks::accepted("node-lifetime.nera", SOURCE);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let main = &resolved.runtime().functions[0];
    let block = &main.blocks[0];
    let cfg = report.functions()[&main.id].cfg();
    let states = cfg.blocks()[&block.id].instruction_states().unwrap();
    let mut owners = Vec::new();
    for (i, inst) in block.instructions.iter().enumerate() {
        let VirInstruction::LoanEnd { effect } = inst.instruction else {
            continue;
        };
        let id = effect.loan;
        let before = states[i - 1].loan(id).unwrap();
        assert_eq!(before.activity(), LoanActivity::Active);
        assert_eq!(states[i].loan(id).unwrap().activity(), LoanActivity::Ended);
        assert!(cfg.obligations().iter().any(|o| {
            o.obligation().kind() == K::LoanEndedExactlyOnce { loan: id }
                && o.obligation().is_proven()
        }));
        owners.push(before.provenance());
    }
    assert_eq!(owners.len(), 3);
    assert_eq!(owners[0], owners[1]); // pair and triple use the same head
    assert_ne!(owners[1], owners[2]); // the final loan is on the detached item
}

fn rejected_at_site(
    source: &str,
    site: usize,
    expected: impl Fn(nera::ResourceObligation) -> bool,
) {
    let output = frontend_checks::accepted("node-lifetime-negative.nera", source);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(|o| { o.finding().source_span().start() == site && expected(o.obligation()) }),
        "site {site}: {:?}",
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .filter(|o| !o.obligation().is_proven())
            .map(|o| (o.finding().source_span(), o.obligation().kind()))
            .collect::<Vec<_>>()
    );
}

#[test]
fn n04_opening_either_chain_before_the_final_use_is_borrowed() {
    for (view, observed) in [("pair", "first"), ("chain", "head")] {
        let use_view = format!("let {observed}=&raw mut *{view};\n    assert {observed} == a;");
        let open = "unfold Chain(left,end,end,b);";
        let original = format!("{use_view}\n    {open}");
        let site = SOURCE.find(&original).unwrap();
        let bad = SOURCE.replace(&original, &format!("{open}\n    {use_view}"));
        rejected_at_site(&bad, site, |o| {
            matches!(o.kind(), K::PredicateActionValid { .. })
                && o.status() == ObligationStatus::Unknown
                && o.failure() == Some(ResourceFailure::Predicate(PredicateError::Borrowed))
        });
    }
}

#[test]
fn n04_outstanding_loans_block_relink_and_release() {
    for (marker, operation) in [
        ("let first=&raw mut *pair;", "left.next=x;"),
        ("let head=&raw mut *chain;", "left.next=b;"),
        ("let head=&raw mut *chain;", "free(left);"),
        ("let saved=detached.value;", "free(item);"),
    ] {
        let site = SOURCE.find(marker).unwrap();
        let bad = SOURCE.replace(marker, &format!("{operation}\n    {marker}"));
        rejected_at_site(&bad, site, |o| {
            matches!(o.kind(), K::LoanCompatible { .. }) && o.status() == ObligationStatus::Refuted
        });
    }
}

#[test]
fn n04_sealed_owner_double_release_and_use_after_free_fail_at_the_access() {
    let sealed = "let chain=&mut *left;";
    let bad = SOURCE.replace(sealed, &format!("free(item); {sealed}"));
    rejected_at_site(&bad, SOURCE.find(sealed).unwrap(), |o| {
        matches!(o.kind(), K::PermissionAvailable { .. }) && o.status() == ObligationStatus::Refuted
    });
    let marker = "finish Chain(item,end,left,b);";
    for operation in ["free(item);", "let stale=item.value;"] {
        let bad = SOURCE.replace(marker, &format!("{operation}\n    {marker}"));
        let site = SOURCE.find(marker).unwrap()
            + if operation.starts_with("let") {
                "let stale=item".len()
            } else {
                0
            };
        rejected_at_site(&bad, site, |o| {
            matches!(
                o.kind(),
                K::AllocationLive { .. } | K::ObjectAllocationLive { .. }
            ) && o.status() == ObligationStatus::Refuted
        });
    }
}

#[test]
fn n04_aggregate_move_checks_each_owned_node_not_just_the_container() {
    use nera::{
        AbstractLoan, AbstractProvenance, ByteRange, VirBorrowRegionId, VirLoanId, VirLoanKind,
    };
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let main = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "app::main")
        .unwrap();
    let verified = &report.functions()[&main.id];
    let symbol = "forward::detach";
    let (before, _) = call_boundary(main, verified, symbol);
    let instruction = main.blocks[0].instructions.iter().find(|i| matches!(&i.instruction, VirInstruction::Call { target, .. } if target.symbol == symbol)).unwrap();
    let nodes: Vec<_> = before
        .allocations()
        .keys()
        .copied()
        .filter(|id| matches!(id, nera::AbstractAllocationId::SummaryInstance { .. }))
        .collect();
    assert_eq!(nodes.len(), 3);
    for id in nodes {
        let provenance = AbstractProvenance::Known(id);
        let bytes = ByteRange::new(0, 8).unwrap();
        let exact = nera::MemoryFootprint {
            provenance,
            access: nera::VirMemoryAccess::core_u64(),
            stride_bytes: 8,
            range: nera::AbstractByteRange::Exact(bytes),
            envelope: bytes,
        };
        for (activity, footprint, expected) in [
            (LoanActivity::Active, Some(exact), ObligationStatus::Refuted),
            (LoanActivity::Active, None, ObligationStatus::Unknown),
            (LoanActivity::Ended, Some(exact), ObligationStatus::Proven),
        ] {
            let mut state = before.clone();
            state
                .define_loan(
                    VirLoanId::new(0),
                    AbstractLoan::new(
                        provenance,
                        bytes,
                        VirLoanKind::Shared,
                        VirBorrowRegionId::new(0),
                        None,
                        activity,
                    )
                    .with_footprint(footprint),
                )
                .unwrap();
            let transfer =
                nera::transfer_instruction_with_memory(&state, instruction, &unit.as_unit().memory)
                    .unwrap();
            let checks: Vec<_> = transfer
                .obligations()
                .iter()
                .filter(|o| matches!(o.kind(), K::AggregateAbiPayloadValid { .. }))
                .collect();
            assert_eq!(checks.len(), 3);
            assert_eq!(
                checks
                    .iter()
                    .filter(|o| o.status() == expected
                        && o.failure() == Some(ResourceFailure::PayloadOwnership))
                    .count(),
                usize::from(activity == LoanActivity::Active),
                "{id:?} {activity:?}: {checks:?}"
            );
            assert_eq!(
                checks.iter().filter(|o| o.is_proven()).count(),
                if activity == LoanActivity::Active {
                    2
                } else {
                    3
                }
            );
        }
    }
}

#[test]
fn n04_client_cannot_free_the_contained_node_or_transfer_a_borrowed_owner() {
    let attach = "let chain=attach(pair,item);";
    let borrow = "let view=&mut *item;";
    let observe = "let seen=&raw mut *view;";
    let cases = [
        (
            APP.replace(attach, &format!("let other=make_item(7); let view=&mut *other; {attach} {observe} let extra=drop_item(other);")),
            None,
        ),
        (
            APP.replace(attach, &format!("{borrow} {observe} {attach}")),
            None,
        ),
        (
            APP.replace(attach, &format!("{borrow} {attach} {observe}")),
            Some("attach(pair,item)"),
        ),
        (
            APP.replace("let parts=", "free(item); let parts="),
            Some("free(item)"),
        ),
    ];
    for (app, conflict) in cases {
        let analysis = fixture::session(NODES, &app).analyze("app").unwrap();
        let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&resolved, Default::default()).unwrap();
        let Some(marker) = conflict else {
            assert!(
                report.is_memory_checked_core0(),
                "{:?}",
                report.diagnostics()
            );
            assert_eq!(
                nera::interpret(resolved.runtime()).unwrap().values(),
                [VirRuntimeValue::U64(42)]
            );
            continue;
        };
        assert!(!report.is_memory_checked_core0());
        let main = resolved
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "app::main")
            .unwrap();
        let site = app.find(marker).unwrap();
        assert!(
            report.functions()[&main.id]
                .cfg()
                .obligations()
                .iter()
                .any(|o| {
                    o.finding().source_span().start() == site
                        && o.obligation().status() == ObligationStatus::Refuted
                        && matches!(
                            (marker, o.obligation().kind()),
                            ("free(item)", K::PermissionAvailable { .. })
                                | (
                                    "attach(pair,item)",
                                    K::LoanCompatible {
                                        required: nera::AccessPermission::Write,
                                        ..
                                    }
                                )
                        )
                }),
            "{app}: {:?}",
            report.diagnostics()
        );
    }
}
