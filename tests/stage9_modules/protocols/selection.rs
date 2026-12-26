use super::*;
use nera::verifier::summary::transition::observe;
fn remaining(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}
fn full(text: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("relocate", text), ("rehome", REHOME)]),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
}

#[test]
fn changing_a_private_key_reuses_the_protocol_but_not_the_selected_member_or_binding() {
    let old = provider("relocate", LIST);
    let changed = LIST.replace("first.key=11;", "first.key=42;");
    let new = provider("relocate", &changed);
    let only = caller("rehome", REHOME, "main");
    let caller = only.verify_caller("rehome", &[old.root()]).unwrap();
    let original = caller
        .replay_protocols(&mut LogicBudget::default())
        .unwrap();
    assert_eq!(
        caller.check_reuse(&only, &[new.root()]),
        Ok(ReuseKind::Exact)
    );
    assert!(!old.issued(new.root()));
    assert!(
        matches!(full(&changed).link_application(&caller,&[],&[&old]),Err(LinkError::Input(path)) if path=="relocate")
    );
    let mut evidence = vec![];
    for (implementation, signed, expected) in [(LIST, &old, 42), (&changed, &new, 2)] {
        let session = full(implementation);
        let linked = session.link_application(&caller, &[], &[signed]).unwrap();
        let report = linked
            .replay_protocols(&session, &mut LogicBudget::default())
            .unwrap();
        assert_eq!(report.caller, original);
        assert_eq!(report.sites, 13);
        assert_eq!(report.unreachable + report.observations, 13);
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert_eq!(t.outcomes.len(), 5);
        evidence.push(
            t.applications
                .iter()
                .map(|a| a.instance.return_evidence)
                .collect::<Vec<_>>(),
        );
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(expected)]
        );
    }
    assert_eq!(evidence, [vec![4, 3, 2], vec![2, 2]]);
}

#[test]
fn budget_and_detached_reports_never_supply_a_proof_or_repair_a_link() {
    let old = provider("relocate", LIST);
    let only = caller("rehome", REHOME, "main");
    let caller = only.verify_caller("rehome", &[old.root()]).unwrap();
    let r = caller
        .replay_protocols(&mut LogicBudget::default())
        .unwrap();
    for amount in [0, r.logic_steps - 1] {
        let (bad, cost) = measure(|| caller.replay_protocols(&mut remaining(amount)));
        assert_eq!(bad, Err(Failure::Budget));
        assert_eq!(cost.programs, 0);
    }
    let mut copy = r.clone();
    for op in copy.operations.values_mut() {
        op.branches.truncate(1);
        op.inputs.clear();
    }
    assert_ne!(copy, r);
    assert_eq!(
        caller.replay_protocols(&mut remaining(r.logic_steps)),
        Ok(r.clone())
    );
    let session = full(LIST);
    let linked = session.link_application(&caller, &[], &[&old]).unwrap();
    let (checked, cost) =
        measure(|| linked.replay_protocols(&session, &mut LogicBudget::default()));
    let checked = checked.unwrap();
    assert_eq!(cost.programs, 4);
    assert_eq!(checked.caller, r);
    let (short, cost) =
        measure(|| linked.replay_protocols(&session, &mut remaining(checked.logic_steps - 1)));
    assert_eq!(short, Err(Failure::Budget));
    assert_eq!(cost.programs, 4);
    assert_eq!(
        linked.replay_protocols(&session, &mut remaining(checked.logic_steps)),
        Ok(checked)
    );
    assert!(
        matches!(linked.replay_protocols(&only,&mut LogicBudget::default()),Err(Failure::Link(e)) if matches!(*e,LinkError::MissingSource(_)))
    );
    assert!(linked.preview().is_checked());
}
