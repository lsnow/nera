use super::*;
use crate::{source::SourceInput, verifier::summary::audit::CallBoundary};

use crate::verifier::summary::transition::segment_choices as choices;

#[test]
fn segment_choices_reject_cross_case_records_and_charge_both_direct_inputs() {
    check_rows(choices::pair(11, 42), false, 2);
}

#[test]
fn selector_cells_charge_every_outcome_even_for_identical_misses() {
    check_rows(choices::interval(42), true, 2);
    check_rows(choices::three(0, u64::MAX), true, 3);
}

#[test]
fn selector_cells_raw_overflow_cannot_reuse_five_normalized_successors() {
    let (lib, app) = choices::interval(42);
    let files = [("relocate", lib), ("rehome", app)]
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), &s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        crate::session::SessionRequest {
            analysis: crate::CfgAnalysisConfig {
                max_guarded_cases_per_block: 5,
                ..Default::default()
            },
            ..Default::default()
        },
        "rehome::main",
    )
    .unwrap();
    let p = full
        .link_subset(["relocate"].into_iter(), None)
        .unwrap()
        .verify_provider("relocate")
        .unwrap();
    let a = full
        .link_subset(["rehome"].into_iter(), Some("rehome::main"))
        .unwrap()
        .verify_caller("rehome", &[p.root()])
        .unwrap();
    let v = full.verify("rehome").unwrap();
    assert!(v.is_checked());
    let id = v.validated_unit().unwrap().runtime().entry;
    let main = &v.verification().unwrap().functions()[&id];
    let obs = &main
        .summary()
        .call_uses
        .iter()
        .find(|c| c.symbol == "relocate::take")
        .unwrap()
        .observation;
    let VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. }) =
        obs.finding.unwrap().site()
    else {
        panic!()
    };
    let cfg = main.cfg().block(block).unwrap();
    let index = ordinal as usize;
    assert_eq!(cfg.direct_result_overflow(index), Some((2, 6, 5)));
    assert_eq!(cfg.indirect_result_overflow(index), None);
    assert_eq!(cfg.instruction_conditional_states()[index].cases().len(), 5);
    for (i, input) in cfg.instruction_conditional_states()[index - 1]
        .cases()
        .iter()
        .enumerate()
    {
        assert!(cfg.direct_transfer(index, i, input).is_none());
    }
    assert!(matches!(
        full.link_application(&a, &[], &[&p]),
        Err(crate::session::LinkError::Protocol(reason)) if matches!(*reason,F::Route { .. })
    ));
}

fn check_rows((lib, client): (String, String), split: bool, insert_inputs: usize) {
    let files = [("relocate", lib), ("rehome", client)]
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), &s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap();
    let p = full
        .link_subset(["relocate"].into_iter(), None)
        .unwrap()
        .verify_provider("relocate")
        .unwrap();
    let a = full
        .link_subset(["rehome"].into_iter(), Some("rehome::main"))
        .unwrap()
        .verify_caller("rehome", &[p.root()])
        .unwrap();
    let link = full.link_application(&a, &[], &[&p]).unwrap();
    let cap = |n| {
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - n).unwrap();
        b
    };
    let actual = link.checked_protocols().unwrap();
    let check = |n| link.check_routes(actual.caller.clone(), &mut cap(n), n, true);
    assert_eq!(check(actual.logic_steps).unwrap(), *actual);
    assert_eq!(check(actual.logic_steps - 1), Err(F::Budget));
    let unit = link.validated_unit().resolve().unwrap();
    let runtime = unit.runtime();
    let functions = link.preview.verification().unwrap().functions();
    let caller = &functions[&runtime.entry];
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == runtime.entry)
        .unwrap();
    for name in ["take", "insert"] {
        let symbol = format!("relocate::{name}");
        let mut calls = caller
            .summary()
            .call_uses
            .iter()
            .filter(|c| c.symbol == symbol);
        let first = calls.next().unwrap();
        let second = calls.next().unwrap();
        let o = &second.observation;
        let VerifierFindingSite::Runtime(site @ VirLocation::Instruction { block, ordinal, .. }) =
            o.finding.unwrap().site()
        else {
            panic!()
        };
        assert_eq!(first.observation.instance_site, o.instance_site);
        assert_eq!(o.case_ordinal, 1);
        let index = ordinal as usize;
        let code = f.blocks.iter().find(|b| b.id == block).unwrap();
        let crate::VirInstruction::Call {
            target,
            arguments,
            results,
        } = &code.instructions[index].instruction
        else {
            panic!()
        };
        let cfg = caller.cfg().block(block).unwrap();
        let cases = cfg.instruction_conditional_states()[index - 1].cases();
        assert_eq!(cases.len(), if name == "take" { 2 } else { insert_inputs });
        assert!(cfg.direct_transfer(index, 1, &cases[0]).is_none());
        assert!(cfg.indirect_transfer(index, 1).is_none());
        let key = actual
            .caller
            .operations
            .keys()
            .find(|k| matches!(k,Key::Named{name:n,..} if n==name))
            .unwrap();
        let route = Route {
            key,
            site,
            case: 1,
            instance: o.instance_site,
            before: &cases[1],
            target,
            arguments,
            results,
        };
        let callee = functions[&runtime.call_target_id(target).unwrap()].summary();
        let run = |c: &crate::verifier::summary::CallSummaryUse, n| {
            route.direct(caller, c, callee, &mut cap(n))
        };
        let cost = run(second, 4096).unwrap();
        assert_eq!(run(second, cost), Ok(cost));
        assert_eq!(run(second, cost - 1), Err(F::Budget));
        if split && name == "take" {
            assert_eq!(o.worlds.len(), 5);
            // The two deeper hits in the three-key source have the same
            // formal exit. Swapping only their results must still fail.
            if o.worlds[2].return_evidence == 4 {
                assert_eq!(o.worlds[4].return_evidence, 4);
                assert_ne!(o.worlds[2].results, o.worlds[4].results);
                let mut swapped = second.clone();
                swapped.observation.worlds.swap(2, 4);
                assert!(run(&swapped, 4096).is_err());
            }
            for i in 0..5 {
                let mut bad = second.clone();
                bad.observation.worlds.remove(i);
                assert!(run(&bad, 4096).is_err());
                let mut wrong = second.clone();
                let j = if i == 4 { 3 } else { i + 1 };
                assert_ne!(o.worlds[i], o.worlds[j]);
                wrong.observation.worlds.swap(i, j);
                assert!(run(&wrong, 4096).is_err());
            }
        }
        for fault in 0..6 {
            let mut bad = second.clone();
            let worlds = &mut bad.observation.worlds;
            match fault {
                0 => worlds.clear(),
                1 => worlds.push(o.worlds[0].clone()),
                2 => worlds[0].return_evidence ^= 1,
                3 => worlds[0].resources.reverse(),
                4 => worlds[0].results.clear(),
                _ => worlds.clone_from(&first.observation.worlds),
            }
            assert!(run(&bad, 4096).is_err(), "{name} {fault}");
        }
    }
}

#[test]
fn products_reject_missing_guards_old_bindings_and_incomplete_frames() {
    let files = [
        ("gate", include_str!("../../../../tests/support/gate.nera")),
        (
            "app",
            include_str!("../../../../tests/support/gate-app.nera"),
        ),
    ]
    .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let p = full
        .link_subset(["gate"].into_iter(), None)
        .unwrap()
        .verify_provider("gate")
        .unwrap();
    let a = full
        .link_subset(["app"].into_iter(), Some("app::main"))
        .unwrap()
        .verify_caller("app", &[p.root()])
        .unwrap();
    let link = full.link_application(&a, &[], &[&p]).unwrap();
    let caller = a.protocols().unwrap();
    let cost = link.checked_protocols().unwrap().logic_steps;
    let project = |n| {
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - n).unwrap();
        protocol::relation::project_relations(
            link.validated_unit().as_unit(),
            p.root().summary(),
            link.preview().verification().unwrap().functions(),
            &mut b,
        )
    };
    assert_eq!(project(p.protocol_steps() - 1), Err(F::Budget));
    assert_eq!(project(p.protocol_steps()).unwrap(), *p.root().relations());
    let replay = |r, n| {
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - n).unwrap();
        products::check(&link, r, &mut b, n)
    };
    assert_eq!(replay(caller.clone(), cost - 1), Err(F::Budget));
    assert_eq!(
        replay(caller.clone(), cost).unwrap(),
        *link.checked_protocols().unwrap()
    );
    for i in 0..10 {
        let mut r = caller.clone();
        let declaration = r.relations.get_mut(&r.applications[4].target).unwrap();
        match i {
            0 => {
                declaration.outcomes.remove(0);
            }
            1 => declaration.outcomes[1].guard = Some((1, false)),
            2 => declaration.outcomes[0].ensures[0].arguments.swap(1, 2),
            3 => declaration.effects.may_write.clear(),
            4 => r.applications[7].frame.clear(),
            5 => r.applications[7].consumed[1].0 = 4,
            6 => r.applications[10].variables[2].0 = 4,
            7 => r.applications[6].outcome = 1,
            8 => {
                r.applications.remove(7);
                r.calls -= 1;
            }
            _ => r.applications.swap(4, 6),
        }
        assert!(replay(r, 4096).is_err(), "{i}");
    }
}

#[test]
fn guarded_applications_bind_target_instance_arguments_and_every_private_world() {
    let src = include_str!("../../../../tests/support/pool-loop.nera")
        .replace("fn main()->u64 { return process(5,2,8,9,1); }", "")
        .replace("fn process(", "pub fn process(");
    let files=[("jobs",format!("module jobs;\n{src}")),("app","module app; use jobs::process; fn main()->u64 {let x=process(5,2,8,9,1);assert x==42;return x;}".to_owned())].map(|(n,s)|SourceInput::new(n,SourceFile::from_text(format!("{n}.nera"),s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let p = full
        .link_subset(["jobs"].into_iter(), None)
        .unwrap()
        .verify_provider_protocol(
            "jobs",
            "process",
            &protocol::Demand::Pool,
            &mut LogicBudget::default(),
        )
        .unwrap();
    let app = full
        .link_subset(["app"].into_iter(), Some("app::main"))
        .unwrap()
        .verify_caller("app", &[p.root()])
        .unwrap();
    let link = full.link_application(&app, &[], &[&p]).unwrap();
    let unit = link.validated_unit().resolve().unwrap();
    let boundary = CallBoundary::new(&unit).unwrap();
    let runtime = unit.runtime();
    let functions = link.preview.verification().unwrap().functions();
    let caller = &functions[&runtime.entry];
    let call = &caller.summary().call_uses[0];
    let o = &call.observation;
    let VerifierFindingSite::Runtime(site @ VirLocation::Instruction { block, ordinal, .. }) =
        o.finding.unwrap().site()
    else {
        panic!()
    };
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == runtime.entry)
        .unwrap();
    let code = f.blocks.iter().find(|b| b.id == block).unwrap();
    let crate::VirInstruction::Call {
        target,
        arguments,
        results,
    } = &code.instructions[ordinal as usize].instruction
    else {
        panic!()
    };
    let states = caller
        .cfg()
        .block(block)
        .unwrap()
        .instruction_conditional_states();
    let before = &states[ordinal as usize - 1].cases()[0];
    let callee = functions[&runtime.call_target_id(target).unwrap()].summary();
    let key = &app.calls()[0].target;
    let signature = &p.root().summary().module().functions[0];
    let relation = &p.root().computations()[key];
    let make = || Route {
        key,
        site,
        case: 0,
        instance: o.instance_site,
        before,
        target,
        arguments,
        results,
    };
    let missing = make().failure(None);
    let mut pending = route::Pending::default();
    pending.insert(make()).unwrap();
    assert_eq!(pending.finish(), Err(missing));
    let mut pending = route::Pending::default();
    pending.insert(make()).unwrap();
    let mut changed = call.clone();
    changed.observation.case_ordinal = 1;
    assert!(pending.take(&changed).is_err());
    let route = pending.take(call).unwrap();
    assert!(pending.take(call).is_err());
    pending.finish().unwrap();
    route.check(call, key, callee, &boundary).unwrap();
    for how in 0..4 {
        let mut bad = call.clone();
        match how {
            0 => bad.symbol = "jobs::drain".into(),
            1 => bad.observation.instance_site += 1,
            2 => bad.observation.arguments.swap(1, 2),
            _ => bad.observation.dependency = None,
        }
        assert_eq!(
            route.check(&bad, key, callee, &boundary),
            Err(route.failure(None))
        );
    }
    let last = o.worlds.len() - 1;
    assert!(last > 0);
    for how in 0..3 {
        let mut bad = call.clone();
        let worlds = &mut bad.observation.worlds;
        match how {
            0 => {
                worlds.pop();
            }
            1 => worlds[last].return_evidence += 1,
            _ => worlds[last].results.clear(),
        }
        assert_eq!(
            route.scalar(
                &link,
                &bad,
                callee,
                signature,
                relation,
                &mut LogicBudget::default()
            ),
            Err(route.failure(Some(last)))
        );
    }
    let actual = link.checked_protocols().unwrap();
    let mut b = LogicBudget::default();
    b.charge(b.remaining() - actual.logic_steps + 1).unwrap();
    assert_eq!(
        link.check_routes(actual.caller.clone(), &mut b, actual.logic_steps - 1, true),
        Err(F::Budget)
    );
}
