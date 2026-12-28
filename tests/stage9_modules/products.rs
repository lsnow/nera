//! No application, representation or proof-only implementation crosses the
//! wrong database boundary. Only the last, linked unit may be executed.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES, protocol::Position::*},
    session::{
        ProviderError,
        protocol::{Failure, relation::Sort},
    },
    verifier::proof::linear::{Action, Rule},
};
#[path = "../support/gate.rs"]
mod gate;
use gate::{CLIENT, LIB, alternate, split};
fn issue(src: &str) -> std::result::Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("gate", src)]), Default::default())
        .unwrap()
        .verify_provider("gate")
}
fn full(lib: &str, c: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("gate", lib), ("app", c)]),
        Default::default(),
        "app::main",
    )
    .unwrap()
}
fn cap(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}

#[test]
fn public_substitution_tracks_storage_seal_issuance_and_current_delivery() {
    let p = issue(LIB).unwrap();
    assert_eq!(p.verified_function_count(), 6);
    let view = p.root();
    assert_eq!(view.relations().len(), 6);
    assert!(view.computations().is_empty());
    assert_eq!(p.protocol_steps(), 86);
    let cost = |src| {
        nera::verification::costs::SourceCost::parse(
            &SourceFile::from_text("module.nera", src),
            true,
        )
        .unwrap()
    };
    let written = cost(LIB);
    assert_eq!(
        (written.requires, written.ensures, written.predicates),
        (5, 6, 2)
    );
    assert_eq!(cost(CLIENT).annotation_lines, 0);
    for hidden in [
        "busy",
        "VirFieldId",
        "offset_bytes",
        "PredicateBinding",
        "SummaryInstance",
        "cell.busy",
    ] {
        assert!(!format!("{view:?}").contains(hidden), "{hidden}")
    }
    let a = app(CLIENT).verify_caller("app", &[view]).unwrap();
    assert_eq!(a.verified_function_count(), 1);
    assert!(a.verification_cost().is_none() && a.relay().is_none());
    let report = a.protocols().unwrap();
    assert!(report.operations.is_empty());
    assert_eq!(report.relations, *view.relations());
    let steps = &report.applications;
    assert_eq!(steps.len(), 13);
    let op = &report.relations[&steps[4].target];
    assert!(matches!(&op.parameters[..], [Sort::Storage(_), Sort::Name]));
    assert_eq!(op.outcomes.len(), 2);
    for (i, branch) in op.outcomes.iter().enumerate() {
        assert_eq!(branch.guard, Some((1, i == 1)));
        assert_eq!(branch.exists, [Sort::Name]);
        assert_eq!(branch.ensures[0].position, Parameter(0));
        assert_eq!(branch.ensures[1].position, Result);
        assert!(branch.ensures.iter().all(|a| a.arguments == [0, 1, 2]));
    }
    assert_eq!(steps[4].variables, [(0, 0), (2, 0), (4, 0)]);
    assert_eq!(steps[5].variables, steps[4].variables);
    assert_eq!(steps[6].variables, [(1, 0), (3, 0), (6, 0)]);
    assert_eq!((steps[4].outcome, steps[6].outcome), (1, 0));
    assert_eq!(steps[7].consumed, [(4, Parameter(0)), (5, Result)]);
    assert_eq!(steps[7].frame, [(6, Parameter(0)), (6, Result)]);
    assert_eq!(steps[8].variables, [(0, 0), (2, 0), (8, 0)]);
    assert_eq!(steps[10].consumed, [(8, Parameter(0)), (8, Result)]);
    let s = full(LIB, CLIENT);
    let l = s.link_application(&a, &[], &[&p]).unwrap();
    let checked = l.checked_protocols().unwrap();
    assert_eq!(
        (checked.sites, checked.observations, checked.unreachable),
        (13, 13, 0)
    );
    assert_eq!(&checked.caller, report);
    let v = l.preview();
    assert_eq!(v.counts().unwrap().total(), 377);
    let r = v.verification().unwrap();
    assert!(r.trust_report().entries().is_empty());
    assert!(
        r.functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed && f.summary().audit_complete)
    );
    let local = r.local_protocol().unwrap();
    assert_eq!(local.implementation_exits().len(), 7);
    let proof = local.judgment().steps();
    assert_eq!(proof.len(), 14);
    assert!(matches!(
        proof[0].objective.action,
        Action::PackReturned {
            owner: AbstractAllocationId::SummaryInstance { call_site: 0, .. },
            ..
        }
    ));
    assert!(
        matches!(proof[5].rule,Rule::Remove{take,..} if take.ticket.instance==0 && take.ticket.issued==2 && take.bound==3)
    );
    assert_eq!(
        proof
            .iter()
            .filter(|s| matches!(s.rule, Rule::Release(_)))
            .count(),
        2
    );
    let exec = interpret(l.validated_unit().resolve().unwrap().runtime()).unwrap();
    assert_eq!(exec.values(), [VirRuntimeValue::U64(42)]);
    assert_eq!(exec.steps(), 116);
    l.replay(&s).unwrap();
}

#[test]
fn private_layout_and_branch_change_need_reissue_not_a_new_caller() {
    let c = split();
    let alt = alternate();
    let old = issue(LIB).unwrap();
    let new = issue(&alt).unwrap();
    assert_eq!(old.root(), new.root());
    assert!(!old.issued(new.root()));
    let local = app(&c);
    let a = local.verify_caller("app", &[old.root()]).unwrap();
    assert_eq!(a.check_reuse(&local, &[new.root()]), Ok(ReuseKind::Exact));
    assert!(
        matches!(full(&alt,&c).link_application(&a,&[],&[&old]),Err(LinkError::Input(m)) if m=="gate")
    );
    for (src, p, arm) in [(LIB, &old, 0), (alt.as_str(), &new, 1)] {
        let s = full(src, &c);
        let link = s.link_application(&a, &[], &[p]).unwrap();
        let r = link.checked_protocols().unwrap();
        assert_eq!((r.sites, r.observations, r.unreachable), (18, 13, 5));
        let q = link
            .preview()
            .verification()
            .unwrap()
            .local_protocol()
            .unwrap();
        assert_eq!(q.edges().len(), 1);
        assert_eq!(q.edges()[0].from.arm, arm);
        assert_eq!(q.edges()[0].moves.len(), 1);
        assert_eq!(q.unreachable_arms()[0].arm, 1 - arm);
        assert_eq!(
            r.caller
                .applications
                .iter()
                .filter(|x| x.arm == Some(1))
                .count(),
            5
        );
        link.replay(&s).unwrap();
    }
    // The selected implementation never takes this arm, but the caller
    // proof may not depend on the private scalar return.
    let bad = c.replacen(
        "} else {\n    let w=issue(&mut *left,false);",
        "} else {\n    let w=issue(&mut *right,false);",
        1,
    );
    assert_ne!(bad, c);
    assert!(app(&bad).verify_caller("app", &[old.root()]).is_err());
}

#[test]
fn a_matching_detached_signature_does_not_authorize_the_product() {
    let p = issue(LIB).unwrap();
    let local = app(CLIENT);
    let a = local.verify_caller("app", &[p.root()]).unwrap();
    let start = LIB.find("pub protocol").unwrap();
    let end = LIB.find("pub fn make").unwrap();
    for src in [
        format!("{}{}", &LIB[..start], &LIB[end..]),
        LIB.replace("Gate(", "Different("),
        LIB.replace("Claim", "Different"),
    ] {
        let q = issue(&src).unwrap();
        assert_eq!(p.root().summary(), q.root().summary());
        assert_ne!(p.root().relations(), q.root().relations());
        assert!(a.check_reuse(&local, &[q.root()]).is_err());
        assert!(matches!(
            full(&src, CLIENT).link_application(&a, &[], &[&q]),
            Err(LinkError::Import { .. })
        ));
        if q.root().relations().is_empty() {
            assert!(local.verify_caller("app", &[q.root()]).is_err());
        }
    }
    assert!(local.verify_caller("app", &[]).is_err());
    assert!(full(LIB, CLIENT).link_application(&a, &[], &[]).is_err());
}

#[test]
fn no_private_opening_copy_stale_issuance_or_instance_substitution() {
    let p = issue(LIB).unwrap();
    for (from, to) in [
        ("left,u", "right,u"),
        ("right,v", "right,w"),
        ("left,w", "left,u"),
        ("left,u", "left,t"),
        ("transfer(t)", "transfer(7)"),
        ("let u=transfer(t);", "let copy=t; let u=transfer(t);"),
        ("let v=issue", "let again=transfer(t); let v=issue"),
        ("let w=issue", "let w2=issue(&mut *left,false); let w=issue"),
        ("let z=redeem(&mut *left,w);", ""),
        ("create(b)", "create(a)"),
        ("free(y);", ""),
        ("free(y);", "free(x);"),
        ("let x=close(left);", "let x=left;"),
        ("let t=issue", "left.busy=0; let t=issue"),
        ("let t=issue", "unfold Idle(left); let t=issue"),
        ("use gate::make;", "use gate::Idle; use gate::make;"),
        ("use gate::make;", "use gate::make; use gate::make;"),
        ("gate::make", "other::make"),
        ("true)", "1)"),
    ] {
        let c = CLIENT.replacen(from, to, 1);
        assert_ne!(c, CLIENT);
        assert!(
            app(&c).verify_caller("app", &[p.root()]).is_err(),
            "{from} → {to}"
        );
    }
    let c = CLIENT.replace("left,u", "right,u");
    let err = app(&c)
        .verify_caller_detailed("app", &[p.root()])
        .unwrap_err();
    let span = err.diagnostic.primary.unwrap();
    assert!(c[span.start()..span.end()].contains("right,u"));
    assert!(!full(LIB, &c).verify("app").unwrap().is_checked());
}

#[test]
fn every_exit_and_a_usable_introduction_and_elimination_are_required() {
    for (from, to) in [
        ("x.busy=0", "x.busy=1"),
        ("else { m.busy=1;", "else { m.busy=0;"),
        ("return t;", "return 7;"),
        ("m.busy=0;", "m.busy=1;"),
        ("pub opaque struct", "pub struct"),
        ("pub fn issue", "fn issue"),
        (
            "fn transfer { requires Claim(t); ensures Claim(result); }",
            "",
        ),
        (
            "pub fn create(x:Own<Entity>)->Own<Entity> {",
            "pub fn create(x:Own<Entity>)->Own<Entity> requires false; {",
        ),
        ("pub protocol", "protocol"),
    ] {
        let broken = LIB.replacen(from, to, 1);
        assert_ne!(broken, LIB);
        assert!(issue(&broken).is_err(), "{from}");
    }
    for name in ["make", "create", "close", "redeem"] {
        let broken = LIB
            .lines()
            .filter(|l| !l.contains(&format!("fn {name}")))
            .collect::<Vec<_>>()
            .join("\n");
        assert!(issue(&broken).is_err(), "{name}");
    }
}

#[test]
fn different_symbols_and_argument_order_follow_the_same_products() {
    let mut src = LIB
        .replace("m:&mut Entity,t:u64", "t:u64,m:&mut Entity")
        .replace("Active(m) * Claim(t)", "Claim(t) * Active(m)");
    let mut c = CLIENT.to_owned();
    for (who, t) in [("left", "u"), ("left", "w"), ("right", "v")] {
        c = c.replace(
            &format!("redeem(&mut *{who},{t})"),
            &format!("redeem({t},&mut *{who})"),
        );
    }
    for (from, to) in [
        ("Gate", "Registry"),
        ("Active", "Out"),
        ("Idle", "Ready"),
        ("Claim", "Badge"),
        ("make", "supply"),
        ("close", "unwrap_cell"),
        ("issue", "grant"),
        ("transfer", "send"),
        ("redeem", "settle"),
        ("create", "enter"),
    ] {
        src = src.replace(from, to);
        c = c.replace(from, to);
    }
    let p = issue(&src).unwrap();
    let a = app(&c).verify_caller("app", &[p.root()]).unwrap();
    let steps = &a.protocols().unwrap().applications;
    assert_eq!(steps[7].consumed, [(5, Result), (4, Parameter(0))]);
    let link = full(&src, &c).link_application(&a, &[], &[&p]).unwrap();
    assert_eq!(link.checked_protocols().unwrap().observations, 13);
}

#[test]
fn caller_and_link_budget_fail_closed_at_publication() {
    let p = issue(LIB).unwrap();
    let a = app(CLIENT).verify_caller("app", &[p.root()]).unwrap();
    let s = full(LIB, CLIENT);
    let l = s.link_application(&a, &[], &[&p]).unwrap();
    let cost = a.protocols().unwrap().logic_steps;
    assert_eq!(cost, 338);
    assert_eq!(a.replay_protocols(&mut cap(cost - 1)), Err(Failure::Budget));
    assert_eq!(
        a.replay_protocols(&mut cap(cost)).unwrap(),
        *a.protocols().unwrap()
    );
    let linked = l.checked_protocols().unwrap().logic_steps;
    assert_eq!(linked, 417);
    let total = 1 + cost + linked;
    assert_eq!(
        l.replay_protocols(&s, &mut cap(total - 1)),
        Err(Failure::Budget)
    );
    assert_eq!(
        l.replay_protocols(&s, &mut cap(total)).unwrap().logic_steps,
        total
    );
}
