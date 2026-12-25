//! Closed-program owner roles, independent of payload values or the final sum.
use super::*;
use nera::verifier::summary::{Knowledge, ResourceName, SummaryAuthority, SummaryMovePath};
use std::collections::BTreeSet;

#[test]
fn persistent_list_transfers_each_original_owner_and_consumes_only_the_cursor() {
    // Closed-world link refinements do not become provider preconditions.
    // Without a client there is no evidence for even the first empty head.
    let issuer =
        nera::session::CompilerSession::new(db(&[("list", LIST)]), Default::default()).unwrap();
    let Err(nera::session::ProviderError::Unproved(errors)) = issuer.verify_provider("list") else {
        panic!("expected a missing link at the first push")
    };
    let at = LIST.find("assert h.first==null<Node>();").unwrap();
    assert!(errors.iter().any(|d| d.source_span().start()==at && matches!(d.check(), nera::verification::DiagnosticCheck::Resource(o) if matches!(o.kind(), ResourceObligationKind::CheckTrue{..}) && o.status()==ObligationStatus::Unknown)));
    let compiler = members(LIST, MEMBERS);
    let analysis = compiler.analyze("members").unwrap();
    let (preview, measurement) = measure(|| compiler.verify("members").unwrap());
    assert!(preview.is_checked(), "{:?}", preview.outcome());
    eprintln!(
        "source {:?} layers {:?} {measurement:?}",
        analysis.source_costs(),
        preview.verification_costs()
    );
    let vir = preview.validated_unit().unwrap();
    assert_eq!(run(vir), 42);
    let unit = vir.resolve().unwrap();
    let runtime = unit.runtime();
    let report = preview.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(report.functions().len(), 16);
    for (&id, f) in report.functions() {
        assert!(f.summary().audit_complete && f.summary().state == SummaryState::Closed);
        f.summary()
            .validate_structure(&unit, id, Default::default())
            .unwrap();
    }
    let main = &report.functions()[&runtime.entry];
    let calls = &main.summary().call_uses;
    assert_eq!(calls.len(), 19);
    let mut heap = BTreeSet::new();
    for c in calls {
        let callee = runtime
            .functions
            .iter()
            .find(|f| f.name == c.symbol)
            .unwrap();
        let s = report.functions()[&callee.id].summary();
        assert_eq!(c.outcome, CallSummaryOutcome::Applied);
        assert_eq!(c.observation.dependency.as_ref(), Some(&s.binding));
        let [world] = c.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(world.entry_links, s.link_requirements);
        for r in &world.resources {
            if matches!(r.formal, ResourceName::Fresh(_)) {
                assert!(heap.insert(r.allocation));
            }
        }
        if c.symbol == "list::push_empty" {
            assert!(!world.entry_links.is_empty());
        }
        if c.symbol == "list::push_two" {
            assert_eq!(world.entry_links.len(), 11);
        }
    }
    assert_eq!(
        calls
            .iter()
            .filter(|c| c.symbol == "list::push_two")
            .count(),
        3
    );
    assert_eq!(heap.len(), 8);
    let exit = main.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    for id in heap {
        let a = exit.allocation(id).unwrap();
        assert_eq!(
            (a.liveness(), a.ownership()),
            (LivenessState::Dead, OwnershipState::Unowned)
        );
    }
    // Offsets name actual aggregate owner slots, not raw links. The list
    // header always moves back to slot 0. The detached owner is last.
    for (name, order) in [
        ("remove_front", [0, 16, 24, 8]),
        ("remove_middle", [0, 8, 24, 16]),
        ("remove_back", [0, 8, 16, 24]),
        ("push_two", [0, 8, 16, 0]),
        ("peek_tail", [0, 8, 16, 0]),
    ] {
        let id = runtime
            .functions
            .iter()
            .find(|f| f.name == format!("list::{name}"))
            .unwrap()
            .id;
        let s = report.functions()[&id].summary();
        let abi = &runtime.abis.function(id).unwrap().signature;
        let input = |b: &VirAbiBinding, payload_offsets| ResourceName::Input {
            parameter: b.parameter_slots()[0] as usize,
            payload_offsets,
        };
        let result = input(&abi.results()[0], vec![]);
        let second = input(&abi.parameters()[1], vec![]);
        let removing = name.starts_with("remove_");
        if removing {
            assert_eq!(s.link_requirements.len(), 14);
        }
        let Knowledge::Known(alts) = &s.normal_returns else {
            panic!()
        };
        assert!(!alts.is_empty());
        for w in alts.iter().flat_map(|a| &a.worlds) {
            let output = w.resources.iter().find(|r| r.name == result).unwrap();
            assert_eq!(output.payloads.len(), 4);
            for (i, origin) in order.into_iter().enumerate() {
                let expected = if !removing && i == 3 {
                    second.clone()
                } else {
                    input(&abi.parameters()[0], vec![origin])
                };
                let slot = output
                    .payloads
                    .iter()
                    .find(|p| p.offset == 8 * i as u64)
                    .unwrap();
                let SummaryMovePath::Available {
                    pointer,
                    permission,
                } = &slot.state
                else {
                    panic!()
                };
                assert_eq!(
                    pointer.resource,
                    Knowledge::Known(expected),
                    "{name} slot {i}"
                );
                assert_eq!(pointer.offset.exact_value(), Some(0));
                assert_eq!(permission.resource, pointer.resource);
                assert_eq!(permission.authority, SummaryAuthority::Owner);
                assert_eq!(permission.availability, PermissionAvailability::Available);
                assert_eq!(permission.free, FreeCapability::Yes);
                assert_eq!(permission.access, AccessPermission::Write);
            }
            let moved = w.resources.iter().find(|r| r.name == second).unwrap();
            assert_eq!(
                moved.liveness,
                if removing {
                    LivenessState::Dead
                } else {
                    LivenessState::Live
                }
            );
            if removing {
                assert_eq!(moved.ownership, OwnershipState::Unowned);
            }
        }
    }
}

#[test]
fn an_ended_external_loan_allows_transfer_between_two_live_lists() {
    let app = MEMBERS.replace(
        "let acb=push_two(removed.list,second);",
        r#"let view=&mut *second; let seen=&raw mut *view; assert seen==pb;
    let foreign=create(); let x=single(10); let y=single(12);
    let f1=push_empty(foreign,x); let f2=push_one(f1,y);
    let xyb=push_two(f2,second);
    let foreign_cursor=back(xyb);
    let returned=remove_back(foreign_cursor.list,foreign_cursor.member);
    let same=returned.node; assert &raw mut *same==pb;
    let other=destroy(returned.list);
    let acb=push_two(removed.list,same);"#,
    );
    let v = members(LIST, &app).verify("members").unwrap();
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    let r = v.verification().unwrap();
    let main = &r.functions()[&v.validated_unit().unwrap().as_unit().runtime.entry];
    let back = main
        .summary()
        .call_uses
        .iter()
        .filter(|c| c.symbol == "list::remove_back")
        .collect::<Vec<_>>();
    assert_eq!(back.len(), 2);
    let header = |i: usize| {
        back[i].observation.worlds[0].resources.iter().find(|r|matches!(&r.formal,ResourceName::Input{payload_offsets,..} if payload_offsets==&[0])).unwrap().allocation
    };
    assert_ne!(header(0), header(1));
    assert!(
        main.summary()
            .call_uses
            .iter()
            .all(|c| c.outcome == CallSummaryOutcome::Applied)
    );
}

#[test]
fn short_budget_cannot_publish_a_partial_chain_of_successful_calls() {
    let compiler = members(LIST, MEMBERS);
    let a = compiler.analyze("members").unwrap();
    let unit = a.frontend().vir().unwrap().resolve().unwrap();
    let mut config = CfgAnalysisConfig::default();
    config.summary_limits.max_iterations = 7;
    let r = verify_program(&unit, config).unwrap();
    assert!(!r.is_memory_checked_core0());
    assert!(
        r.functions()
            .values()
            .all(|f| f.summary().link_requirements.is_empty())
    );
    assert!(
        r.functions()[&unit.runtime().entry]
            .summary()
            .call_uses
            .iter()
            .any(|c| c.symbol == "list::remove_back" && c.outcome == CallSummaryOutcome::NotClosed)
    );
}
