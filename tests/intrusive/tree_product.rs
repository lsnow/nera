//! A public product contains two independent, unbounded tree obligations.
use super::{
    parent_tree::{HARVEST, ORCHARD},
    stream_tests::owners,
    *,
};
use nera::{
    interface_contract::{EffectTarget::*, SealedExit},
    session::{LinkError, ProviderError, ReuseKind},
    verifier::summary::{CallSummaryUse, ResourceName},
};
use std::collections::BTreeSet;

fn issue(s: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("orchard", s)]), Default::default())
        .unwrap()
        .verify_provider("orchard")
}
fn application(s: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("harvest", s)]), Default::default(), "harvest::main").unwrap()
}
fn fresh(call: &CallSummaryUse) -> Vec<AbstractAllocationId> {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    assert_eq!(call.observation.mapping_loss, None);
    let [world] = call.observation.worlds.as_slice() else {
        panic!()
    };
    let [out, trees @ ..] = world.resources.as_slice() else {
        panic!()
    };
    assert_eq!(
        out.formal,
        ResourceName::Input {
            parameter: 0,
            payload_offsets: vec![]
        }
    );
    assert!(matches!(
        out.allocation,
        AbstractAllocationId::VirLocalStorageSite(_)
    ));
    assert_eq!(trees.len(), 7);
    assert_eq!(world.exit_links.len(), 21);
    trees.iter().enumerate().map(|(i,m)|{
        assert_eq!(m.formal,ResourceName::Fresh(i));
        assert!(matches!(m.allocation,AbstractAllocationId::SummaryInstance{resource,..} if resource as usize==i));
        assert_eq!(m.base,0);
        m.allocation
    }).collect()
}
#[test]
fn reverse_projection_and_two_independent_drains_preserve_the_actual_partition() {
    let p = issue(ORCHARD).unwrap();
    let public = p.root().summary();
    assert_eq!(public.opaque_types(), &public.contracts().trees);
    assert!(public.contracts().packages.is_empty() && public.contracts().segments.is_empty());
    let [parts] = public.contracts().products.values().collect::<Vec<_>>()[..] else {
        panic!()
    };
    assert_eq!(
        [parts[0].0.as_str(), parts[1].0.as_str()],
        ["remaining", "joined"]
    );
    assert!(
        parts
            .iter()
            .all(|(_, k)| public.contracts().trees.contains(k))
    );
    for hidden in [
        "parent",
        "left",
        "right",
        "Tree(",
        "payload_offsets",
        "InductiveChild",
    ] {
        assert!(!format!("{:?}", p.root()).contains(hidden));
    }
    for hidden in [
        "&raw",
        "attach_owner",
        "detach_owner",
        "fold ",
        "free(",
        "alloc<",
        "requires ",
        "ensures ",
        "'",
    ] {
        assert!(!HARVEST.contains(hidden));
    }
    for app in [
        HARVEST.to_owned(),
        HARVEST.replace(
            "let joined=pair.joined;\n    let remaining=pair.remaining;",
            "let remaining=pair.remaining; let joined=pair.joined;",
        ),
    ] {
        let session = application(&app);
        assert_eq!(session.sources().entries().len(), 1);
        let proof = session.verify_caller("harvest", &[p.root()]).unwrap();
        assert_eq!(proof.calls().len(), 5);
        let imports = &proof.assumptions()["orchard"];
        let target = &proof.calls()[0].target;
        assert_eq!(imports.exits[target], SealedExit::TreePairCreated);
        let effect = &imports.effects[target];
        assert_eq!(effect.may_read, [Fresh].into());
        assert_eq!(effect.may_write, [Fresh, ResultBuffer(0)].into());
        assert!(effect.may_free.is_empty());
        assert!(
            matches!(session.link_application(&proof,&[],&[&p]),Err(LinkError::MissingSource(s)) if s=="orchard")
        );
        let full = harvest(ORCHARD, &app);
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        linked.replay(&full).unwrap();
        let resolved = linked.validated_unit().resolve().unwrap();
        let runtime = resolved.runtime();
        let executed = interpret(runtime).unwrap();
        assert_eq!(executed.values(), [VirRuntimeValue::U64(42)]);
        let mut views = vec![];
        for event in executed.trace() {
            let VirTracePoint::Instruction(i) = event.point else {
                continue;
            };
            let f = runtime
                .functions
                .iter()
                .find(|f| f.id == event.function)
                .unwrap();
            let b = f.blocks.iter().find(|b| b.id == event.block).unwrap();
            match b.instructions[i as usize].instruction {
                VirInstruction::Call { .. } if f.id == runtime.entry => views.push(0),
                VirInstruction::LoanBeginChecked { .. } => *views.last_mut().unwrap() += 1,
                _ => {}
            }
        }
        assert_eq!(views, [0, 4, 2, 0, 0]);
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().state == SummaryState::Closed
                    && f.summary().audit_complete
                    && f.cfg().all_obligations_proven())
        );
        let entry = &report.functions()[&runtime.entry];
        let [create, right, left, drop_left, drop_right] = entry.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let ids = fresh(create);
        // Constructor preorder: (1,5), (6,7,2,3,4), not allocation order.
        assert_eq!(ids.iter().collect::<BTreeSet<_>>().len(), 7);
        for (call, expected) in [
            (right, &ids[2..]),
            (left, &ids[..2]),
            (drop_left, &ids[..2]),
            (drop_right, &ids[2..]),
        ] {
            assert_eq!(owners(call, false), expected);
        }
        for exit in entry.cfg().returns() {
            assert_eq!(exit.state().predicate_instance_count(), 0);
            for id in &ids {
                let a = exit.state().allocation(*id).unwrap();
                assert_eq!(
                    (a.liveness(), a.ownership()),
                    (LivenessState::Dead, OwnershipState::Unowned)
                );
            }
        }
    }
}

#[test]
fn a_second_call_keeps_the_first_stored_root_and_its_already_taken_sibling() {
    let src=HARVEST.replace("let remaining=pair.remaining;", "let spare=transplant(); let a=spare.remaining; let b=spare.joined; let x=destroy(a); let y=destroy(b); let remaining=pair.remaining;");
    let provider = issue(ORCHARD).unwrap();
    let proof = application(&src)
        .verify_caller("harvest", &[provider.root()])
        .unwrap();
    let full = harvest(ORCHARD, &src);
    let link = full.link_application(&proof, &[], &[&provider]).unwrap();
    link.replay(&full).unwrap();
    let f = &link.preview().verification().unwrap().functions()
        [&link.validated_unit().as_unit().runtime.entry];
    let [one, two, x, y, _, _, a, b] = f.summary().call_uses.as_slice() else {
        panic!()
    };
    let old = fresh(one);
    let new = fresh(two);
    assert_eq!(old.iter().chain(&new).collect::<BTreeSet<_>>().len(), 14);
    assert_eq!(owners(x, false), new[..2]);
    assert_eq!(owners(y, false), new[2..]);
    assert_eq!(owners(a, false), old[..2]);
    assert_eq!(owners(b, false), old[2..]);
    assert_eq!(run(link.validated_unit()), 42);
}

#[test]
fn neither_a_nested_member_nor_a_duplicate_root_can_fill_a_result_field() {
    for value in ["remaining", "moving", "other"] {
        let src = ORCHARD.replace("joined:second", &format!("joined:{value}"));
        let Err(ProviderError::Frontend(ds)) = issue(&src) else {
            panic!("{value}")
        };
        let d = ds[0].diagnostic();
        assert_eq!(
            d.message(),
            "expected a distinct complete root in each result field"
        );
        assert_eq!(
            d.primary_span().unwrap().start(),
            src.find(&format!("joined:{value}")).unwrap() + 7
        );
    }
    for (old, new, at) in [
        ("branch.parent=nil;", "", "fold Tree(branch,nil,nil)"),
        (
            "moving.parent=t;",
            "moving.parent=a;",
            "fold Tree(moving,nil,t)",
        ),
        (
            "first.left=nil;",
            "first.left=s;",
            "fold Tree(first,nil,nil)",
        ),
    ] {
        let src = ORCHARD.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{new}")
        };
        let start = src.rfind(at).unwrap();
        assert!(ds.iter().any(|d| {
            matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))
                && d.status()==Unknown && d.source_span().start()==start
        }),"{new}: {:?}",ds.first());
    }
}

#[test]
fn projection_is_a_move_and_each_unprojected_field_is_still_owed() {
    let p = issue(ORCHARD).unwrap();
    for (value, reason) in [
        ("pair.joined", "package already moved"),
        ("pair.missing", "unknown package field"),
    ] {
        let src = HARVEST.replace("pair.remaining", value);
        let fail = application(&src)
            .verify_caller_detailed("harvest", &[p.root()])
            .unwrap_err();
        assert_eq!(
            fail.diagnostic.primary.unwrap().start(),
            src.rfind(value).unwrap()
        );
        assert!(matches!(fail.error,CallerError::Unsupported(s) if s==reason));
    }
    for src in [
        HARVEST.replace("let done=destroy(rest);", ""),
        HARVEST
            .replace("let remaining=pair.remaining;", "")
            .replace(
                "let rest=walk(remaining,null<Node>(),null<Node>(),5,8);",
                "",
            )
            .replace("let done=destroy(rest);", ""),
    ] {
        let fail = application(&src)
            .verify_caller_detailed("harvest", &[p.root()])
            .unwrap_err();
        assert!(
            matches!(fail.error,CallerError::OutstandingOwner(span) if span.start()==src.find("return value").unwrap())
        );
    }
}

#[test]
fn hidden_descendants_move_with_the_branch_but_the_concrete_link_still_pays_for_them() {
    let app = application(HARVEST);
    let mut extra = String::new();
    let mut folds = String::new();
    let mut prior = "d".to_owned();
    let mut parent = "leaf".to_owned();
    for i in 0..8 {
        extra.push_str(&format!("let x{i}=alloc<Node>(1); let p{i}=&raw mut *x{i}; x{i}.key=33; x{i}.parent={prior}; x{i}.left=nil; x{i}.right=nil; {parent}.left=p{i};\n"));
        folds.insert_str(0, &format!("fold Tree(x{i},nil,{prior});\n"));
        prior = format!("p{i}");
        parent = format!("x{i}");
        if i < 6 {
            continue;
        }
        let src = ORCHARD.replace(
            "fold Tree(leaf,nil,c);",
            &format!("{extra}{folds}fold Tree(leaf,nil,c);"),
        );
        let provider = issue(&src).unwrap();
        let proof = app.verify_caller("harvest", &[provider.root()]).unwrap();
        let full = harvest(&src, HARVEST);
        let link = full.link_application(&proof, &[], &[&provider]);
        if i == 6 {
            let link = link.unwrap();
            link.replay(&full).unwrap();
            let f = &link.preview().verification().unwrap().functions()
                [&link.validated_unit().as_unit().runtime.entry];
            let [_, visited, _, _, released] = f.summary().call_uses.as_slice() else {
                panic!()
            };
            assert_eq!(owners(visited, false).len(), 12);
            assert_eq!(owners(visited, false), owners(released, false));
            assert_eq!(run(link.validated_unit()), 42);
        } else {
            assert!(matches!(link, Err(LinkError::ClosedVerification)));
            let preview = full.verify("harvest").unwrap();
            let d = preview.diagnostics().unwrap().first().unwrap();
            let DiagnosticCheck::Resource(o) = d.check() else {
                panic!()
            };
            assert_eq!(
                d.source_span().start(),
                HARVEST.find("walk(joined,").unwrap()
            );
            assert_eq!(d.status(), Unknown);
            assert!(matches!(
                o.kind(),
                K::PredicateInterfaceValid { ensures: true, .. }
            ));
            assert_eq!(
                o.failure(),
                Some(ResourceFailure::Predicate(
                    nera::verifier::PredicateError::Budget
                ))
            );
        }
    }
}

#[test]
fn private_reordering_reissues_the_same_product_but_cannot_reuse_source_authority() {
    let p = issue(ORCHARD).unwrap();
    let app = application(HARVEST);
    let proof = app.verify_caller("harvest", &[p.root()]).unwrap();
    let src = ORCHARD
        .replace(
            "parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>",
            "right:ptr<Node>, left:ptr<Node>, parent:ptr<Node>",
        )
        .replace(
            "Tree(l,end,root);\n        Tree(r,end,root);",
            "Tree(r,end,root); Tree(l,end,root);",
        )
        .replace("return 42;", "return 43;");
    let new = issue(&src).unwrap();
    assert_eq!(proof.check_reuse(&app, &[new.root()]), Ok(ReuseKind::Exact));
    let full = harvest(&src, HARVEST);
    assert!(
        matches!(full.link_application(&proof,&[],&[&p]),Err(LinkError::Input(s)) if s=="orchard")
    );
    let linked = full.link_application(&proof, &[], &[&new]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 43);
}
