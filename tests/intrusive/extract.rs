use super::extraction::{SOURCE, at, foreign, reinsert};
use super::*;
use VirInstruction as I;
use nera::predicate_logic::{LogicBudget, inductive::InductiveDefinition};
use nera::verifier::inductive::extraction::{
    ExtractionFailure as Error, replay_extraction_boundary, replay_segment_extraction,
};

// Import only the mathematical constructor syntax. There is no cross-unit
// owner, module authorization, allocation ID, contract or summary reuse.
fn definition(source: &str) -> InductiveDefinition<VirMemoryAccess> {
    let out = analyze(&SourceFile::from_text("definition.nera", source));
    let d = &out.vir().unwrap().as_unit().specs.predicates()[0];
    let Some(PredicateBody::Inductive(body)) = &d.representation else {
        panic!()
    };
    body.as_ref().clone()
}
fn lower(src: &str) -> ValidatedVirUnit {
    let out = analyze(&SourceFile::from_text("extract.nera", src));
    out.vir()
        .unwrap_or_else(|| panic!("{:?}", out.issues()))
        .clone()
}

#[test]
fn only_the_actual_child_funds_recursion_and_both_outcomes_cross_the_abi() {
    let d = definition(segment_drain::SOURCE);
    let mut baseline = None;
    for (src, n, result, visits) in [
        (SOURCE.to_string(), 5, 42, 2),
        (at(1, None), 1, 0, 1),
        (at(2, Some(1)), 2, 0, 1),
        (at(3, Some(1)), 3, 42, 1),
        (at(6, Some(0)), 6, 0, 5),
        (at(6, Some(1)), 6, 42, 1),
        (at(6, Some(3)), 6, 42, 3),
        (at(6, Some(4)), 6, 42, 4),
        (at(6, Some(5)), 6, 0, 5),
        (at(6, None), 6, 0, 5),
        (foreign(), 5, 42, 4),
        (reinsert(), 5, 42, 2),
    ] {
        let vir = lower(&src);
        let unit = vir.resolve().unwrap();
        let proof = replay_extraction_boundary(&unit, &d, &mut LogicBudget::default())
            .unwrap_or_else(|err| panic!("{src}: {err:?}"));
        assert_eq!(proof.input_steps, n);
        let take = &unit.runtime().functions[1];
        assert_eq!(take.signature.parameters.len(), 3);
        assert_eq!(take.signature.parameters[1], VirType::Permission);
        assert_eq!(take.signature.results, take.signature.parameters[..2]);
        assert_eq!(proof.body.descent.function(), take.id);
        let exits = [
            proof.body.singleton,
            proof.body.last_child,
            proof.body.local_hit,
            proof.body.deeper_miss,
            proof.body.deeper_hit,
        ];
        assert_eq!(
            exits
                .into_iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            5
        );
        // The client changes, not the induction cut or any exit of the body.
        if let Some(previous) = &baseline {
            assert_eq!(&proof.body, previous);
        } else {
            baseline = Some(proof.body);
        }
        let execution = interpret(unit.runtime()).unwrap();
        assert_eq!(execution.values(), [VirRuntimeValue::U64(result)]);
        let mut calls = 1;
        let mut writes = 0;
        let mut slots = 0;
        for e in execution.trace() {
            let VirTracePoint::Instruction(i) = e.point else {
                continue;
            };
            let f = &unit.runtime().functions[e.function.get() as usize];
            let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
            match b.instructions[i as usize].instruction {
                I::PermissionAttach { .. } => slots += 1,
                I::PermissionDetach { .. } => slots -= 1,
                I::Call { .. } if f.id == take.id => calls += 1,
                I::Write { .. } if f.id == take.id => writes += 1,
                I::Allocate { .. } | I::Free { .. } if f.id == take.id => panic!(),
                _ => (),
            }
            assert!(slots >= 0);
        }
        assert_eq!(slots, 0);
        assert_eq!(calls, visits);
        assert_eq!(
            writes,
            if result == 0 || src == foreign() {
                0
            } else {
                4
            }
        );
    }
}

#[test]
fn induction_is_not_unrolling_or_an_unbounded_call_stack() {
    let d = definition(segment_drain::SOURCE);
    let vir = lower(&at(23, Some(21)));
    let unit = vir.resolve().unwrap();
    let take = &unit.runtime().functions[1];
    let proof = replay_segment_extraction(&unit, take.id, &d, &mut Default::default()).unwrap();
    assert_eq!(proof.descent.function(), take.id);
    // The concrete client's ledger scan and runtime recursion have their
    // own limits. Neither supplies a bound to the structural body check.
    assert_eq!(
        replay_extraction_boundary(&unit, &d, &mut Default::default()),
        Err(Error::Budget)
    );
    assert_eq!(run(&vir), 42);
    let err = interpret_with_config(
        unit.runtime(),
        VirInterpreterConfig {
            max_call_depth: 3,
            ..Default::default()
        },
    )
    .unwrap_err();
    assert_eq!(err.kind(), &VirExecutionErrorKind::CallDepthExceeded);
    let call = vir.as_unit().source_map.source_span(proof.descent).unwrap();
    assert_eq!(err.source_span(), call.span);
}

#[test]
fn runtime_transport_never_bypasses_the_contract_or_module_gate() {
    for (src,site,message) in [
        (SOURCE.replace("fn main()", "pub fn main()"),"let item=detach_owner", "must be followed"),
        (SOURCE.replace("prior:ptr<Node>)->u64 {", "prior:ptr<Node>)->u64 ensures result<=100; {"),"let item=detach_owner","must be followed"),
        ("struct Cell {v:u64,} fn main()->u64{let a=alloc<Cell>(1); let x=&raw mut *a; let child=detach_owner(a,x); free(child); free(a); return 42;}".into(),"fn main()","owner detach requires"),
    ] {
        let v=preview(&src);
        assert!(v.verification().is_none());
        assert!(v.frontend_issues().iter().any(|i|i.diagnostic().message().contains(message) && i.diagnostic().primary_span().unwrap().start()==src.find(site).unwrap()));
    }
    let db = fixture::db(&[("private", SOURCE)]);
    let cs = CompilerSession::modules(db, Default::default(), "private::main").unwrap();
    let v = cs.verify("private").unwrap();
    assert!(v.verification().is_none());
    assert!(
        v.frontend_issues()
            .iter()
            .any(|i| i.diagnostic().message().contains("owner detach requires")),
        "{:?}",
        v.frontend_issues()
    );
}

#[test]
fn shape_is_typed_and_replay_does_not_publish_an_unproved_summary() {
    let rename = |s: &str| {
        s.replace(
            "value:u64, prev:ptr<Node>, next:ptr<Node>",
            "next:ptr<Node>, value:u64, prev:ptr<Node>",
        )
        .replace("next", "forward")
        .replace("prev", "backward")
        .replace("Node", "Entry")
        .replace("take(", "choose(")
    };
    let src = rename(SOURCE);
    let vir = lower(&src);
    let unit = vir.resolve().unwrap();
    let d = definition(&rename(segment_drain::SOURCE));
    replay_extraction_boundary(&unit, &d, &mut Default::default()).unwrap();
    let wrong = definition(segment_drain::SOURCE);
    assert!(replay_extraction_boundary(&unit, &wrong, &mut Default::default()).is_err());
    assert_eq!(run(&vir), 42);
    let v = preview(SOURCE);
    assert!(!v.is_checked());
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().state != SummaryState::Closed)
    );
    let main = &report.functions()[&unit.runtime().entry];
    assert_eq!(
        main.summary().call_uses[0].outcome,
        CallSummaryOutcome::NotClosed
    );
    for site in [
        "attach_owner(right,tail);",
        "let item=detach_owner(root,middle);",
    ] {
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==SOURCE.find(site).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))));
    }
}

fn rejected(src: &str, site: &str, body: bool) {
    let d = definition(segment_drain::SOURCE);
    let vir = lower(src);
    let unit = vir.resolve().unwrap();
    let error = replay_extraction_boundary(&unit, &d, &mut Default::default()).unwrap_err();
    let local = replay_segment_extraction(
        &unit,
        unit.runtime().functions[1].id,
        &d,
        &mut Default::default(),
    );
    if body {
        assert_eq!(local.unwrap_err(), error);
    } else {
        assert!(local.is_ok());
    }
    let (Error::Instruction(loc) | Error::Edge(loc)) = error else {
        panic!("{site}: {error:?}")
    };
    let span = vir.as_unit().source_map.source_span(loc).unwrap().span;
    let base = if body {
        src.find("fn take(").unwrap()
    } else {
        0
    };
    assert_eq!(
        span.start(),
        base + src[base..].find(site).unwrap(),
        "{site} => {}",
        &src[span.start()..span.end()]
    );
}

#[test]
fn no_forwarding_or_postcondition_can_hide_a_wrong_local_or_recursive_edge() {
    for (old, new, site) in [
        (
            "detach_owner(root,middle)",
            "detach_owner(root,target)",
            "let item=detach_owner",
        ),
        (
            "detach_owner(item,right)",
            "detach_owner(item,target)",
            "let next=detach_owner(item",
        ),
        ("root.next=right;", "root.next=middle;", "root.next=middle;"),
        ("next.prev=a;", "next.prev=middle;", "next.prev=middle;"),
        ("item.prev=end;", "item.prev=a;", "item.prev=a;"),
        ("item.next=end;", "item.next=right;", "item.next=right;"),
        ("next.prev=a;", "", "return item;"),
        ("attach_owner(root,next);", "", "return item;"),
        (
            "take(item,target)",
            "take(item,middle)",
            "take(item,middle)",
        ),
        // The child would be abandoned on the false edge, before Call.
        (
            "take(item,target)",
            "take(root,target)",
            "if middle==target",
        ),
        (
            "detach_owner(answer,middle)",
            "detach_owner(answer,target)",
            "let rest=detach_owner",
        ),
        ("attach_owner(answer,root);", "", "return answer;"),
        (
            "if right==end { attach_owner(root,item);",
            "if right==end {",
            "return root; }\n    if middle==target",
        ),
        (
            "if addr==middle { attach_owner(root,answer);",
            "if addr==middle {",
            "return root; }\n    let rest=",
        ),
    ] {
        rejected(&SOURCE.replacen(old, new, 1), site, true);
    }
}

#[test]
fn missing_tokens_and_live_loans_fault_at_the_actual_consumer() {
    use VirExecutionErrorKind as Fault;
    for (i, (old, new, site)) in [
        (
            "detach_owner(root,middle)",
            "detach_owner(root,target)",
            "let item=detach_owner",
        ),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,x)",
            "let list=detach_owner",
        ),
        ("attach_owner(left,item);", "", "let item=detach_owner"),
        (
            "let list=detach_owner(answer,h);",
            "let list=detach_owner(answer,h); let again=detach_owner(answer,h);",
            "let again=",
        ),
        (
            "let list=detach_owner(answer,h);",
            "let view=&mut *answer; let list=detach_owner(answer,h); assert view.prev==end;",
            "let list=",
        ),
        (
            "let list=detach_owner(answer,h);",
            "let list=detach_owner(answer,h); let old=left.value;",
            "left.value;",
        ),
        ("next.prev=a;", "", "assert root.prev==prior;"),
    ]
    .into_iter()
    .enumerate()
    {
        let src = SOURCE.replacen(old, new, 1);
        let vir = lower(&src);
        let unit = vir.resolve().unwrap();
        if i == 3 {
            // Reusing the slot AFTER a correct unpack is outside the replay
            // boundary. Do not misrepresent the report as a verifier pass.
            let d = definition(segment_drain::SOURCE);
            replay_extraction_boundary(&unit, &d, &mut Default::default()).unwrap();
        }
        let e = interpret(unit.runtime()).unwrap_err();
        assert_eq!(
            e.source_span().start(),
            src.find(site).unwrap(),
            "{i}: {e:?}"
        );
        assert!(
            match i {
                0 | 1 => matches!(e.kind(), Fault::PermissionMismatch { .. }),
                2 | 3 => matches!(e.kind(), Fault::PermissionAttachmentMissing(_)),
                4 => matches!(e.kind(), Fault::LoanAccessConflict { .. }),
                5 => matches!(e.kind(), Fault::PermissionAlreadyConsumed(_)),
                _ => matches!(e.kind(), Fault::CheckFailed),
            },
            "{e:?}"
        );
    }
}

#[test]
fn real_packing_and_result_discrimination_are_independent_of_the_body() {
    for (old, new, site) in [
        ("attach_owner(left,item);", "", "take(head,x)"),
        ("left.next=x;", "left.next=b;", "take(head,x)"),
        ("right.prev=x;", "right.prev=a;", "take(head,x)"),
        ("tail.next=end;", "tail.next=x;", "take(head,x)"),
        (
            "attach_owner(head,left);",
            "attach_owner(head,item);",
            "attach_owner(head,item)",
        ),
        (
            "attach_owner(left,item);",
            "attach_owner(left,item); attach_owner(left,right);",
            "attach_owner(left,right)",
        ),
        ("addr==h", "addr==x", "==x { let done="),
        (
            "detach_owner(answer,h)",
            "detach_owner(answer,x)",
            "let list=detach_owner",
        ),
    ] {
        rejected(&SOURCE.replacen(old, new, 1), site, false);
    }
}
