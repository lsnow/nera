use super::segment_drain::{SOURCE, source};
use super::*;
use VirInstruction as I;
use nera::verifier::summary::{Knowledge, ResourceName};

#[test]
fn one_symbolic_cut_checks_every_suffix_without_a_length_argument() {
    let renamed = SOURCE
        .replace("Node", "Item")
        .replace("destroy", "release")
        .replace("Segment", "Path")
        .replace("prev", "back")
        .replace("next", "link")
        .replace(
            "value:u64, back:ptr<Item>, link:ptr<Item>",
            "link:ptr<Item>, value:u64, back:ptr<Item>",
        );
    let mut costs = std::collections::BTreeSet::new();
    for (src, n) in [(SOURCE.to_owned(), 3), (renamed, 3)]
        .into_iter()
        .chain([0, 1, 2, 5, 13].map(|n| (source(n), n)))
        .flat_map(|(src, n)| {
            let automatic = inferred_drain(&src);
            assert!(!automatic.contains("_owner("));
            [(src, n), (automatic, n)]
        })
    {
        let v = preview(&src);
        assert!(v.is_checked(), "{n}: {:?}", v.outcome());
        let vir = v.validated_unit().unwrap();
        let unit = vir.resolve().unwrap();
        let [main, leaf] = unit.runtime().functions else {
            panic!()
        };
        let report = v.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().state == SummaryState::Closed
            && f.summary().audit_complete));
        let result = &report.functions()[&leaf.id];
        let cfg = result.cfg();
        costs.insert(cfg.obligations().len());
        assert!(cfg.closure_audited());
        assert_eq!(cfg.returns().len(), 2);
        let s = result.summary();
        let pkg = s.inductive.as_ref().unwrap();
        assert!(pkg.consumes_segment && !pkg.consumes_head && !pkg.returns_successor);
        assert_eq!(
            s.parameters
                .iter()
                .filter(|t| **t == VirType::Permission)
                .count(),
            1
        );
        assert!(!s.parameters.contains(&VirType::U64) && s.call_uses.is_empty());
        let root = ResourceName::Input {
            parameter: 0,
            payload_offsets: vec![],
        };
        let child = ResourceName::InductiveChild { parameter: 0 };
        assert_eq!(
            s.effects.may_free,
            Knowledge::Known(vec![root.clone(), child.clone()])
        );
        let Knowledge::Known(reads) = &s.effects.may_read else {
            panic!()
        };
        assert!(reads.iter().any(|r| r.resource == child));
        let mut cuts = 0;
        for b in &leaf.blocks {
            if let VirTerminator::Jump { target } = &b.terminator.terminator
                && target.block == leaf.entry
            {
                cuts += 1;
                let I::PermissionDetach {
                    pointer,
                    result,
                    parent,
                } = b.instructions[0].instruction
                else {
                    panic!()
                };
                assert_eq!(target.arguments[..2], [pointer, result.id]);
                assert!(
                    b.instructions.iter().any(
                        |o| matches!(o.instruction,I::Free{permission,..} if permission==parent)
                    )
                );
                assert!(cfg.obligations().iter().any(|o| o.location()
                    == VirLocation::Terminator {
                        function: leaf.id,
                        block: b.id
                    }
                    && matches!(
                        o.obligation().kind(),
                        K::PredicateInterfaceValid { ensures: false, .. }
                    )
                    && o.obligation().is_proven()));
            }
        }
        assert_eq!(cuts, 1);
        let app = &report.functions()[&main.id];
        let [call] = app.summary().call_uses.as_slice() else {
            panic!()
        };
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        let exit = app.cfg().returns()[0].state();
        assert_eq!(exit.allocations().len(), n.max(1));
        for state in cfg.returns().iter().map(|r| r.state()).chain([exit]) {
            assert_eq!(state.predicate_instance_count(), 0);
            assert!(
                state
                    .allocations()
                    .values()
                    .all(|a| a.liveness() == LivenessState::Dead
                        && a.ownership() == OwnershipState::Unowned)
            );
        }
        assert_eq!(call.observation.worlds.len(), 2);
        for w in &call.observation.worlds {
            assert_eq!(w.effects, s.effects);
            assert_eq!(w.resources.len(), n.max(1));
            assert_eq!(w.resources[0].formal, root);
            assert!(w.resources[1..].iter().all(|r| r.formal == child));
            assert_eq!(
                w.resources.iter().map(|r| r.allocation).collect::<Vec<_>>(),
                exit.allocations().keys().copied().collect::<Vec<_>>()
            );
        }
        let run = interpret(unit.runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
        let mut counts = [0; 4];
        for e in run.trace() {
            if let VirTracePoint::Instruction(i) = e.point {
                let f = &unit.runtime().functions[e.function.get() as usize];
                let b = f.blocks.iter().find(|b| b.id == e.block).unwrap();
                match b.instructions[i as usize].instruction {
                    I::PermissionAttach { .. } => counts[0] += 1,
                    I::PermissionDetach { .. } => counts[1] += 1,
                    I::Load { .. } => counts[2] += 1,
                    I::Free { .. } => counts[3] += 1,
                    _ => {}
                }
            }
        }
        assert_eq!(
            counts,
            [n.saturating_sub(1), n.saturating_sub(1), n, n.max(1)]
        );
    }
    assert_eq!(costs.len(), 1);
}

#[test]
fn attachments_are_required_at_every_depth_and_consumed_only_once() {
    for (old, new, site, outcome) in [
        (
            "attach_owner(middle,last);",
            "",
            "destroy(first",
            CallSummaryOutcome::Preconditions,
        ),
        (
            "attach_owner(first,middle);",
            "",
            "destroy(first",
            CallSummaryOutcome::Preconditions,
        ),
        (
            "attach_owner(first,middle);",
            "attach_owner(first,last);",
            "attach_owner(first,last)",
            CallSummaryOutcome::Preconditions,
        ),
        (
            "attach_owner(first,middle);",
            "attach_owner(first,middle); attach_owner(first,middle);",
            "attach_owner(first,middle)",
            CallSummaryOutcome::Applied,
        ),
        (
            "attach_owner(middle,last);",
            "attach_owner(middle,last);free(last);",
            "free(last);",
            CallSummaryOutcome::Applied,
        ),
        (
            "return destroy(first,end,end,c);",
            "let answer=destroy(first,end,end,c); return last.value;",
            ".value;",
            CallSummaryOutcome::Applied,
        ),
    ] {
        let src = SOURCE.replacen(old, new, 1);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let offset = src.rfind(site).unwrap();
        let main = report
            .functions()
            .values()
            .find(|f| f.summary().inductive.is_none())
            .unwrap();
        if site == "free(last);" {
            // A definitely impossible use stops the block before the call.
            assert!(main.summary().call_uses.is_empty());
        } else {
            assert_eq!(main.summary().call_uses[0].outcome, outcome, "{site}");
        }
        assert_ne!(main.summary().state, SummaryState::Closed);
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==offset && matches!(d.check(), DiagnosticCheck::Resource(o) if match site {
            "free(last);"=>d.status()==Refuted && matches!(o.kind(),K::PermissionAvailable{..}),
            ".value;"=>d.status()==Refuted && matches!(o.kind(),K::AllocationLive{..}),
            "destroy(first"=>d.status()==Unknown && matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}),
            _=>d.status()==Unknown && matches!(o.kind(),K::PredicateCarrierMovable{..}),
        })),"{site}: {:?}",report.diagnostics());
    }
}

#[test]
fn wrong_links_bad_recursive_arguments_and_abandoned_suffix_block_publication() {
    for (old, new, site) in [
        ("saved=root.next;", "saved=root.prev;", "let rest="),
        (
            "detach_owner(root,saved)",
            "detach_owner(root,end)",
            "let rest=",
        ),
        ("if saved!=end", "if saved==end", "let rest="),
        (
            "rest,end,address,last",
            "rest,end,end,last",
            "return destroy(rest",
        ),
        (
            "rest,end,address,last",
            "rest,last,address,last",
            "return destroy(rest",
        ),
        (
            "rest,end,address,last",
            "rest,end,address,address",
            "return destroy(rest",
        ),
        (
            "if saved!=end {",
            "if saved!=end { if saved!=last {free(root);return 42;}",
            "return 42;}",
        ),
        (
            "free(root);\n            return 42;",
            "free(root); free(root); return 42;",
            "free(root); return 42;",
        ),
    ] {
        let src = SOURCE.replacen(old, new, 1);
        let v = preview(&src);
        let report = v.verification().unwrap();
        let offset = src.find(site).unwrap();
        let main = report
            .functions()
            .values()
            .find(|f| !f.summary().call_uses.is_empty())
            .unwrap();
        assert_eq!(
            main.summary().call_uses[0].outcome,
            CallSummaryOutcome::NotClosed
        );
        assert!(report.diagnostics().iter().any(|d|d.source_span().start()==offset && matches!(d.check(), DiagnosticCheck::Resource(o) if match site {
            "let rest="=>d.status()==Unknown && matches!(o.kind(),K::PredicateCarrierMovable{..}),
            "free(root); return 42;"=>d.status()==Refuted && matches!(o.kind(),K::ObjectAllocationLive{..}),
            _=>d.status()==Unknown && matches!(o.kind(),K::PredicateInterfaceValid{ensures,..} if ensures==site.starts_with("return 42")),
        })),"{new}: {:?}",report.diagnostics());
    }
}

#[test]
fn every_free_is_required_even_below_the_source_profile() {
    let v = preview(SOURCE);
    let original = v.validated_unit().unwrap().as_unit();
    let leaf = &original.runtime.functions[1];
    let mut paths = 0;
    for b in &leaf.blocks {
        let Some(index) = b
            .instructions
            .iter()
            .position(|op| matches!(op.instruction, I::Free { .. }))
        else {
            continue;
        };
        paths += 1;
        // Preserve the source map, guards, drop and flag updates. A dead
        // flag or missing SSA carrier is not evidence of a deallocation.
        let mut raw = original.clone();
        let block = raw.runtime.functions[1]
            .blocks
            .iter_mut()
            .find(|block| block.id == b.id)
            .unwrap();
        block.instructions[index].instruction = I::Constant {
            result: VirValue {
                id: VirValueId::new(500),
                ty: VirType::Bool,
            },
            value: VirConstant::Bool(false),
        };
        let vir = raw.into_validated().unwrap();
        let resolved = vir.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        let f = &report.functions()[&leaf.id];
        let exit = matches!(b.terminator.terminator, VirTerminator::Return { .. });
        assert!(f.cfg().obligations().iter().any(|o|o.location()==VirLocation::Terminator{function:leaf.id,block:b.id} && o.obligation().status()==Unknown && matches!(o.obligation().kind(),K::PredicateInterfaceValid{ensures,..} if ensures==exit)));
        assert_eq!(
            report.functions()[&original.runtime.functions[0].id]
                .summary()
                .call_uses[0]
                .outcome,
            CallSummaryOutcome::NotClosed
        );
    }
    assert_eq!(paths, 3);
}

#[test]
fn no_standalone_detach_or_implicit_loss_of_a_live_owner() {
    for (old, new, site, reason) in [
        (
            "attach_owner(first,middle)",
            "attach_owner(first,b)",
            "attach_owner(first,b)",
            "owner transport requires",
        ),
        (
            "detach_owner(root,saved)",
            "detach_owner(root,root)",
            "detach_owner(root,root)",
            "owner transport requires",
        ),
        (
            "return destroy(rest,end,address,last);",
            "return 42;",
            "let rest=",
            "must be followed",
        ),
        (
            "free(root);\n            return destroy",
            "return destroy",
            "let rest=",
            "must be followed",
        ),
        (
            "free(root);\n            return 42;",
            "return 42;",
            "fn destroy(",
            "consuming segment tail jump",
        ),
        (
            "free(root);\n        return 42;",
            "return 42;",
            "fn destroy(",
            "consuming segment tail jump",
        ),
    ] {
        let src = SOURCE.replacen(old, new, 1);
        let v = preview(&src);
        assert!(v.verification().is_none());
        assert!(
            v.frontend_issues()
                .iter()
                .any(|i| i.diagnostic().message().contains(reason)
                    && i.diagnostic().primary_span().unwrap().start() == src.find(site).unwrap()),
            "{new}: {:?}",
            v.frontend_issues()
        );
    }
}
