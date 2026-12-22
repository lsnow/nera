use super::*;
use nera::verifier::summary::{Knowledge, SummaryValue};
use successor::SOURCE;

#[test]
fn consuming_result_is_the_pre_free_link_in_every_world() {
    let renamed = SOURCE
        .replace("prev", "prior")
        .replace("next", "link")
        .replace("Node", "Cell")
        .replace("Segment", "Path")
        .replace(
            "value:u64, prior:ptr<Cell>, link:ptr<Cell>",
            "link:ptr<Cell>, prior:ptr<Cell>, value:u64",
        );
    for src in [SOURCE, &renamed, &successor::endpoint()] {
        let v = preview(src);
        assert!(v.is_checked(), "{:?}", v.outcome());
        assert_eq!(run(v.validated_unit().unwrap()), 42);
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().state == SummaryState::Closed && f.summary().audit_complete)
        );
        let leaf = report
            .functions()
            .values()
            .find(|f| f.summary().inductive.is_some())
            .unwrap();
        let profile = leaf.summary().inductive.as_ref().unwrap();
        assert!(profile.consumes_head && profile.returns_successor && profile.returns.is_empty());
        let Knowledge::Known(alts) = &leaf.summary().normal_returns else {
            panic!()
        };
        let mut indices = vec![];
        for world in alts.iter().flat_map(|a| &a.worlds) {
            indices.push(world.return_evidence);
            assert_eq!(world.values.len(), 1);
            assert!(
                matches!(&world.values[0].value,SummaryValue::Pointer(p) if p.resource==Knowledge::Unknown)
            );
            assert_eq!(world.resources.len(), 1);
            assert_eq!(world.resources[0].liveness, LivenessState::Dead);
        }
        indices.sort();
        assert_eq!(indices, [0, 1]);
    }
}

#[test]
fn real_call_operands_use_the_previous_result_but_move_a_different_permission() {
    let vir = successor::threaded();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    assert_eq!(run(&vir), 42);
    let main = &report.functions()[&unit.runtime().functions[0].id];
    let calls = &main.summary().call_uses;
    assert_eq!(calls.len(), 3);
    let mut owners = std::collections::BTreeSet::new();
    for (i, call) in calls.iter().enumerate() {
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        let obs = &call.observation;
        assert_eq!(obs.worlds.len(), 2);
        let root = obs.worlds[0].resources[0].allocation;
        assert!(owners.insert(root));
        for world in &obs.worlds {
            assert_eq!(world.resources.len(), 1);
            assert_eq!(world.resources[0].allocation, root);
            let [AbstractValue::Pointer(result)] = world.results.as_slice() else {
                panic!()
            };
            if let Some(next) = calls.get(i + 1) {
                let (id, pointer) = next.observation.arguments[0];
                assert_eq!(pointer, Some(AbstractValue::Pointer(*result)));
                assert_ne!(id, obs.arguments[0].0);
                assert_ne!(next.observation.arguments[1].0, obs.arguments[1].0);
                assert_eq!(
                    result.provenance(),
                    AbstractProvenance::Known(next.observation.worlds[0].resources[0].allocation)
                );
            } else {
                assert_eq!(result.provenance(), AbstractProvenance::Null);
            }
        }
    }
    let exit = main.cfg().returns()[0].state();
    assert_eq!(exit.predicate_instance_count(), 0);
    assert!(
        exit.allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
}

#[test]
fn a_returned_address_cannot_be_paired_with_the_previous_spent_permission() {
    let mut raw = successor::threaded().as_unit().clone();
    let mut calls = raw.runtime.functions[0].blocks[0]
        .instructions
        .iter_mut()
        .filter_map(|op| {
            if let VirInstruction::Call { arguments, .. } = &mut op.instruction {
                Some((arguments, op.source_span))
            } else {
                None
            }
        });
    let old = calls.next().unwrap().0[1];
    let (args, span) = calls.next().unwrap();
    args[1] = old;
    let vir = raw.into_validated().unwrap();
    let unit = vir.resolve().unwrap();
    let report = verify_program(&unit, Default::default()).unwrap();
    let main = &report.functions()[&unit.runtime().functions[0].id];
    assert_eq!(
        main.summary().call_uses[1].outcome,
        CallSummaryOutcome::Preconditions
    );
    assert!(main.cfg().obligations().iter().any(|o| {
        let check = o.obligation();
        check.source_span() == span
            && check.status() == Refuted
            && matches!(
                check.kind(),
                K::PredicateInterfaceValid { ensures: false, .. }
            )
    }));
}

#[test]
fn wrong_link_fails_at_the_producer_and_raw_result_never_becomes_an_owner() {
    for (old, new, site) in [
        ("saved=root.next;", "saved=root.prev;", "return saved;"),
        ("return saved;", "return address;", "return address;"),
        ("return saved;", "return last;", "return last;"),
        ("return saved;", "return end;", "return end;"),
        ("return end;", "return before;", "return before;"),
    ] {
        let src = SOURCE.replacen(old, new, 1);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let at = src.find(site).unwrap();
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:true,..}))),"{site}");
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "advance" && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
    let src = SOURCE.replace("assert x==b;", "free(x);");
    let v = preview(&src);
    assert!(v.verification().is_none());
    assert!(v.frontend_issues().iter().any(|i| i.diagnostic().message()
        == "`free` requires an owner pointer at allocation base"
        && i.diagnostic().primary_span().unwrap().start() == src.find("free(x);").unwrap()));
}
