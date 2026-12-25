//! Public conditional transfer between two existing trees. The caller always
//! gets exactly two roots; only concrete replay selects the internal path.
use super::{
    parent_tree::{GARDEN, NURSERY, NURSERY_EXPLICIT, second_graft},
    stream_tests::owners,
    *,
};
use nera::{
    interface_contract::{EffectTarget::*, SealedExit},
    session::{LinkError, ProviderError, ReuseKind},
    verifier::summary::{CallSummaryUse, ResourceName},
};
use std::collections::BTreeSet;

fn issue(src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("nursery", src)]), Default::default())
        .unwrap()
        .verify_provider("nursery")
}
fn app(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("garden", src)]), Default::default(), "garden::main").unwrap()
}
fn inputs(
    call: &CallSummaryUse,
    a: &[AbstractAllocationId],
    b: &[AbstractAllocationId],
    mask: usize,
) {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    assert_eq!(call.observation.mapping_loss, None);
    let [world] = call.observation.worlds.as_slice() else {
        panic!()
    };
    assert_eq!(world.return_evidence, mask);
    let (out, nodes) = world.resources.split_last().unwrap();
    assert_eq!(
        out.formal,
        ResourceName::Input {
            parameter: 4,
            payload_offsets: vec![]
        }
    );
    assert!(matches!(
        out.allocation,
        AbstractAllocationId::VirLocalStorageSite(_)
    ));
    assert_eq!(nodes.len(), a.len() + b.len());
    for (group, ids, parameter) in [(&nodes[..a.len()], a, 0), (&nodes[a.len()..], b, 2)] {
        for (i, (binding, id)) in group.iter().zip(ids).enumerate() {
            assert_eq!(binding.allocation, *id);
            assert_eq!(binding.base, 0);
            assert_eq!(
                binding.formal,
                if i == 0 {
                    ResourceName::Input {
                        parameter,
                        payload_offsets: vec![],
                    }
                } else {
                    ResourceName::InductiveChild { parameter }
                }
            );
        }
    }
}

#[test]
fn two_input_tokens_cross_the_public_boundary_and_both_original_roots_return() {
    let p = issue(NURSERY).unwrap();
    assert_eq!(p.verified_function_count(), 4);
    let caller = app(GARDEN);
    assert_eq!(caller.sources().entries().len(), 1);
    let proof = caller.verify_caller("garden", &[p.root()]).unwrap();
    assert_eq!(proof.calls().len(), 7);
    let imports = &proof.assumptions()["nursery"];
    let id = &proof.calls()[2].target;
    assert_eq!(imports.exits[id], SealedExit::TreeTransferred);
    let effects = &imports.effects[id];
    assert_eq!(effects.may_read, [Parameter(0), Parameter(1)].into());
    assert_eq!(
        effects.may_write,
        [Parameter(0), Parameter(1), ResultBuffer(0)].into()
    );
    assert!(effects.may_free.is_empty());
    for private in [
        "left",
        "right",
        "parent",
        "InductiveChild",
        "Tree(",
        "payload_offsets",
    ] {
        assert!(!format!("{:?}", p.root()).contains(private));
    }
    for operation in [
        "attach_owner",
        "detach_owner",
        "&raw",
        "alloc<",
        "free(",
        "fold ",
        "requires ",
        "ensures ",
        "'",
    ] {
        assert!(!GARDEN.contains(operation));
    }
    assert!(
        matches!(caller.link_application(&proof,&[],&[&p]),Err(LinkError::MissingSource(s)) if s=="nursery")
    );
    let full = garden(NURSERY, GARDEN);
    let linked = full.link_application(&proof, &[], &[&p]).unwrap();
    linked.replay(&full).unwrap();
    let unit = linked.validated_unit().resolve().unwrap();
    let runtime = unit.runtime();
    let report = linked.preview().verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    for (id, f) in report.functions() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.cfg().all_obligations_proven() && f.summary().audit_complete);
        f.summary()
            .validate_structure(&unit, *id, Default::default())
            .unwrap();
        if f.summary().parameters.len() == 6 && f.summary().results == [VirType::Permission] {
            assert_eq!(f.cfg().returns().len(), 4);
            assert!(f.summary().recursion.is_none());
        }
    }
    let entry = &report.functions()[&runtime.entry];
    let [first, second, graft, visited, rest, short, long] = entry.summary().call_uses.as_slice()
    else {
        panic!()
    };
    let a = owners(first, true);
    let b = owners(second, true);
    inputs(graft, &a, &b, 1);
    let joined = [b.as_slice(), &a[1..]].concat();
    for c in [visited, long] {
        assert_eq!(owners(c, false), joined);
    }
    for c in [rest, short] {
        assert_eq!(owners(c, false), a[..1]);
    }
    assert_eq!(a.iter().chain(&b).collect::<BTreeSet<_>>().len(), 6);
    for exit in entry.cfg().returns() {
        assert_eq!(exit.state().predicate_instance_count(), 0);
        for id in a.iter().chain(&b) {
            let alloc = exit.state().allocation(*id).unwrap();
            assert_eq!(
                (alloc.liveness(), alloc.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
    }
    let run = interpret(runtime).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
    let mut views = vec![];
    for step in run.trace() {
        let VirTracePoint::Instruction(i) = step.point else {
            continue;
        };
        let f = runtime
            .functions
            .iter()
            .find(|f| f.id == step.function)
            .unwrap();
        let block = f.blocks.iter().find(|b| b.id == step.block).unwrap();
        match block.instructions[i as usize].instruction {
            VirInstruction::Call { .. } if f.id == runtime.entry => views.push(0),
            VirInstruction::LoanBeginChecked { .. } => *views.last_mut().unwrap() += 1,
            _ => {}
        }
    }
    assert_eq!(views, [0, 0, 0, 3, 1, 0, 0]);
}

#[test]
fn all_four_slot_combinations_preserve_the_unselected_tree_and_original_descendants() {
    let provider = issue(NURSERY).unwrap();
    for mask in 0..4 {
        let src = second_graft(mask);
        let proof = app(&src)
            .verify_caller("garden", &[provider.root()])
            .unwrap();
        let full = garden(NURSERY, &src);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        linked.replay(&full).unwrap();
        let f = &linked.preview().verification().unwrap().functions()
            [&linked.validated_unit().as_unit().runtime.entry];
        let [
            first,
            second,
            third,
            initial,
            again,
            outside,
            visited,
            rest,
            short,
            long,
        ] = f.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let a = owners(first, true);
        let b = owners(second, true);
        let c = owners(third, true);
        inputs(initial, &a, &b, 1);
        let old = &a[..1];
        let joined = [b.as_slice(), &a[1..]].concat();
        let new = joined.as_slice();
        let (x, y, z) = [
            (old, &c[..], new),
            (new, old, &c[..]),
            (old, new, &c[..]),
            (&c[..], new, old),
        ][mask];
        inputs(again, x, y, mask);
        assert_eq!(owners(outside, false), z);
        let (left, right) = if mask == 1 {
            (vec![b[0], a[1], a[2]], vec![a[0], b[1], b[2]])
        } else {
            (x.to_vec(), y.to_vec())
        };
        assert_eq!(owners(rest, false), left);
        assert_eq!(owners(short, false), left);
        assert_eq!(owners(visited, false), right);
        assert_eq!(owners(long, false), right);
        assert_eq!(run(linked.validated_unit()), 42);
    }
}

#[test]
fn an_unprojected_sibling_survives_a_second_call_on_the_first_result() {
    let src=GARDEN.replace("let pair=graft(a,b);", "let c=create(); let first=graft(a,b);\n    let previous=first.joined; let pair=graft(previous,c);")
        .replace("let done=destroy(rest);", "let saved=first.remaining; let original=destroy(saved); let done=destroy(rest);");
    let provider = issue(NURSERY).unwrap();
    let proof = app(&src)
        .verify_caller("garden", &[provider.root()])
        .unwrap();
    let full = garden(NURSERY, &src);
    let link = full.link_application(&proof, &[], &[&provider]).unwrap();
    link.replay(&full).unwrap();
    let entry = &link.preview().verification().unwrap().functions()
        [&link.validated_unit().as_unit().runtime.entry];
    let [
        first,
        second,
        third,
        initial,
        again,
        visited,
        rest,
        saved,
        short,
        long,
    ] = entry.summary().call_uses.as_slice()
    else {
        panic!()
    };
    let a = owners(first, true);
    let b = owners(second, true);
    let c = owners(third, true);
    inputs(initial, &a, &b, 1);
    inputs(again, &[b.as_slice(), &a[1..]].concat(), &c, 1);
    assert_eq!(owners(saved, false), a[..1]);
    for call in [rest, short] {
        assert_eq!(owners(call, false), [b[0], a[1], a[2]]);
    }
    for call in [visited, long] {
        assert_eq!(owners(call, false), [c.as_slice(), &b[1..]].concat());
    }
    assert_eq!(run(link.validated_unit()), 42);
}

#[test]
fn issuer_rejects_lost_parent_reversed_guard_and_wrong_result_role_at_the_actual_detach() {
    for (old, new) in [
        ("moving.parent=address;", "moving.parent=nil;"),
        ("moving.parent=nil;", ""),
        ("source.left=nil;", ""),
        ("slot==nil", "slot!=nil"),
        ("child!=nil", "child==nil"),
        (
            "remaining:source,joined:target",
            "remaining:target,joined:source",
        ),
        ("target.right=child;", "target.left=child;"),
        ("moving.parent=address;", "moving.parent=child;"),
        ("slot=target.right", "slot=target.parent"),
        ("target.right=child;", "target.right=slot;"),
    ] {
        let src = NURSERY_EXPLICIT.replace(old, new);
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{old} -> {new}")
        };
        let at = src.find("let moving=detach_owner").unwrap();
        assert!(ds.iter().any(|d| {
            d.source_span().start() == at && d.status() == Unknown && matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(), K::PredicateCarrierMovable{..}))
        }), "{old}: {:?}",ds.first());
    }
}

#[test]
fn guarded_inference_requires_both_real_positions_and_all_four_stores_or_neither_transfer() {
    for (old, new) in [
        ("child!=nil", "child==nil"),
        ("slot==nil", "slot!=nil"),
        ("target.right=child;", "target.left=child;"),
        ("target.right=child;", "target.right=slot;"),
        ("child.parent=nil;", ""),
        ("source.left=nil;", ""),
        ("child.parent=address;", "child.parent=child;"),
        ("let child=source.left;", "let child=source.parent;"),
        ("let child=source.left;", "let mut child=source.left;"),
        (
            "let child=source.left;",
            "let saved=source.left;let child=saved;",
        ),
        ("source.left=nil;", "assert child!=nil; source.left=nil;"),
        (
            "target.right=child;",
            "target.right=child; attach_owner(target,source);",
        ),
        (
            "source.left=nil;",
            "let other=detach_owner(source,child); source.left=nil;",
        ),
    ] {
        let src = NURSERY.replace(old, new);
        let Err(ProviderError::Frontend(issues)) = issue(&src) else {
            panic!("{old} -> {new}")
        };
        let d = issues[0].diagnostic();
        assert_eq!(
            d.message(),
            "cannot infer a complete guarded owner transfer; a raw address alone cannot authorize a field write",
            "{old}"
        );
        assert_eq!(
            d.primary_span().unwrap().start(),
            src.find("child.parent=").unwrap()
        );
    }
    // The entire inferred pair can still be rejected by the verifier:
    // swapping the same-typed result roles is not a valid handoff.
    let bad = NURSERY.replace(
        "remaining:source,joined:target",
        "remaining:target,joined:source",
    );
    let Err(ProviderError::Unproved(ds)) = issue(&bad) else {
        panic!()
    };
    assert!(ds.iter().any(|d| {
        d.source_span().start()==bad.find("source.left=nil;").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))
    }));
}

#[test]
fn the_client_cannot_duplicate_inputs_reuse_old_roots_or_abandon_either_result() {
    let provider = issue(NURSERY).unwrap();
    for (old, new, at) in [
        ("graft(a,b)", "graft(a,a)", "a);"),
        ("walk(joined,", "walk(b,", "b,"),
        ("walk(remaining,", "walk(a,", "a,"),
        ("destroy(visited)", "destroy(rest)", "rest)"),
    ] {
        let src = GARDEN.replace(old, new);
        let e = app(&src)
            .verify_caller_detailed("garden", &[provider.root()])
            .unwrap_err();
        assert!(matches!(
            e.error,
            CallerError::Unsupported("expected a live package of the declared type")
        ));
        assert_eq!(
            e.diagnostic.primary.unwrap().start(),
            src.rfind(at).unwrap()
        );
    }
    let src = GARDEN.replace("let done=destroy(rest);", "");
    assert!(
        matches!(app(&src).verify_caller("garden",&[provider.root()]),Err(CallerError::OutstandingOwner(span)) if span.start()==src.find("return value").unwrap())
    );
}

#[test]
fn a_partial_partition_or_insufficient_evidence_cannot_publish_the_operation() {
    let preview = garden(NURSERY, GARDEN).verify("garden").unwrap();
    let unit = preview.validated_unit().unwrap().resolve().unwrap();
    let (&id, _) = preview
        .verification()
        .unwrap()
        .functions()
        .iter()
        .find(|(_, f)| {
            f.summary().parameters.len() == 6 && f.summary().results == [VirType::Permission]
        })
        .unwrap();
    for config in [
        CfgAnalysisConfig {
            max_guarded_cases_per_block: 3,
            ..Default::default()
        },
        CfgAnalysisConfig {
            // Enough to close the factory, but not all four transfer paths.
            max_relation_evidence: 1000,
            ..Default::default()
        },
    ] {
        let report = verify_program(&unit, config).unwrap();
        assert!(!report.is_memory_checked_core0());
        assert_ne!(
            report.functions()[&id].summary().state,
            SummaryState::Closed
        );
    }
}

#[test]
fn the_proof_partitions_only_the_two_observed_positions_not_the_width_or_height() {
    let wider = NURSERY
        .replace(
            "left:ptr<Node>, right:ptr<Node>",
            "left:ptr<Node>, extra:ptr<Node>, right:ptr<Node>",
        )
        .replace("exists r:", "exists e:ptr<Node>=root.extra; exists r:")
        .replace("Tree(r,end,root);", "Tree(e,end,root); Tree(r,end,root);")
        .replace(
            "root.key=60;",
            "root.extra=nil;branch.extra=nil;leaf.extra=nil;root.key=60;",
        )
        .replace(
            "let high=root.right;",
            "let more=root.extra; if more!=nil {let more_done=destroy(more);} let high=root.right;",
        );
    let mut variants = vec![(wider, 3, 8)];
    let mut extra = String::new();
    let mut folds = String::new();
    let mut parent = "leaf".to_owned();
    let mut prior = "l".to_owned();
    for i in 0..5 {
        extra.push_str(&format!("let x{i}=alloc<Node>(1);let p{i}=&raw mut *x{i}; x{i}.key=70; x{i}.left=nil; x{i}.right=nil; x{i}.parent={prior}; {parent}.left=p{i};\n"));
        folds.insert_str(0, &format!("fold Tree(x{i},nil,{prior});\n"));
        prior = format!("p{i}");
        parent = format!("x{i}");
        if i >= 3 {
            for lib in [NURSERY, NURSERY_EXPLICIT] {
                variants.push((
                    lib.replace(
                        "fold Tree(leaf,nil,b);",
                        &format!("{extra}{folds}fold Tree(leaf,nil,b);"),
                    ),
                    i + 4,
                    4,
                ));
            }
        }
    }
    for (source, n, worlds) in variants {
        let provider = issue(&source).unwrap();
        let proof = app(GARDEN)
            .verify_caller("garden", &[provider.root()])
            .unwrap();
        let full = garden(&source, GARDEN);
        let link = full.link_application(&proof, &[], &[&provider]);
        if n == 8 {
            assert!(matches!(link, Err(LinkError::ClosedVerification)));
            let preview = full.verify("garden").unwrap();
            let d = preview.diagnostics().unwrap().first().unwrap();
            let DiagnosticCheck::Resource(o) = d.check() else {
                panic!()
            };
            assert_eq!(d.source_span().start(), GARDEN.find("graft(a,b)").unwrap());
            assert_eq!(d.status(), Unknown);
            assert!(matches!(
                o.kind(),
                K::PredicateInterfaceValid { ensures: false, .. }
            ));
            assert_eq!(
                o.failure(),
                Some(ResourceFailure::Predicate(
                    nera::verifier::PredicateError::Budget
                ))
            );
            continue;
        }
        let link = link.unwrap();
        link.replay(&full).unwrap();
        let report = link.preview().verification().unwrap();
        let entry = &report.functions()[&link.validated_unit().as_unit().runtime.entry];
        let [first, second, transfer, read, _, _, release] = entry.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let a = owners(first, true);
        let b = owners(second, true);
        inputs(transfer, &a, &b, 1);
        let expected = [b.as_slice(), &a[1..]].concat();
        assert_eq!(expected.len(), 2 * n - 1);
        assert_eq!(owners(read, false), expected);
        assert_eq!(owners(release, false), expected);
        assert!(report.functions().values().any(|f| {
            f.summary()
                .recursion
                .as_ref()
                .is_some_and(|r| r.peak_worlds == worlds)
        }));
        let operation = report
            .functions()
            .values()
            .find(|f| {
                f.summary().parameters.len() == 6 && f.summary().results == [VirType::Permission]
            })
            .unwrap();
        assert_eq!(operation.cfg().returns().len(), 4);
        assert_eq!(run(link.validated_unit()), 42);
    }
}

#[test]
fn changed_layout_recursive_order_and_operation_names_require_the_actual_implementation() {
    let p = issue(NURSERY).unwrap();
    let caller = app(GARDEN);
    let proof = caller.verify_caller("garden", &[p.root()]).unwrap();
    let src = NURSERY
        .replace(
            "parent:ptr<Node>, left:ptr<Node>, right:ptr<Node>",
            "right:ptr<Node>, parent:ptr<Node>, left:ptr<Node>",
        )
        .replace(
            "Tree(l,end,root);\n        Tree(r,end,root);",
            "Tree(r,end,root); Tree(l,end,root);",
        )
        .replace("return 42;", "return 43;");
    let new = issue(&src).unwrap();
    assert_eq!(
        proof.check_reuse(&caller, &[new.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = garden(&src, GARDEN);
    assert!(
        matches!(full.link_application(&proof,&[],&[&p]),Err(LinkError::Input(s)) if s=="nursery")
    );
    let linked = full.link_application(&proof, &[], &[&new]).unwrap();
    linked.replay(&full).unwrap();
    assert_eq!(run(linked.validated_unit()), 43);
    let rename = |s: &str| {
        s.replace("left", "low")
            .replace("right", "high")
            .replace("parent", "prior_link")
            .replace("graft", "move_branch")
            .replace("Tree", "Crown")
            .replace("Node", "Branch")
    };
    let src = rename(NURSERY);
    let client = rename(GARDEN);
    let p = issue(&src).unwrap();
    let proof = app(&client).verify_caller("garden", &[p.root()]).unwrap();
    let full = garden(&src, &client);
    let link = full.link_application(&proof, &[], &[&p]).unwrap();
    link.replay(&full).unwrap();
    assert_eq!(run(link.validated_unit()), 42);
}
