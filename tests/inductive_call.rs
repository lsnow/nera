#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-call.nera");

#[test]
fn unknown_tail_call_uses_the_public_compiler_and_summary_pipeline() {
    let output = frontend_checks::accepted("inductive-call.nera", SOURCE);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let callee = report
        .functions()
        .get(&nera::VirFunctionId::new(1))
        .unwrap();
    assert_eq!(
        callee.summary().state,
        nera::verifier::summary::SummaryState::Closed
    );
    let boundary = callee.summary().inductive.as_ref().unwrap();
    assert_eq!(boundary.inputs.len(), 1);
    assert_eq!(boundary.returns.len(), 1);
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report
            .diagnostics()
            .iter()
            .map(|d| d.message())
            .collect::<Vec<_>>()
    );
    frontend_checks::checked("inductive-call.nera", SOURCE, 42);
    frontend_checks::checked(
        "inductive-call-twice.nera",
        &SOURCE.replace(
            "node=wrap(node,end,n);",
            "node=wrap(node,end,n); node=wrap(node,end,n);",
        ),
        42,
    );
}

#[test]
fn call_contracts_and_actions_erase_without_changing_runtime_instructions() {
    check_erasure(SOURCE);
    let mut source = SOURCE.replace("node=wrap(node,end,n);", "node=pass0(node,end,n);");
    for i in 0..16 {
        let next = if i == 15 {
            "wrap".into()
        } else {
            format!("pass{}", i + 1)
        };
        source.push_str(&format!("\nfn pass{i}(p:Own<Node>,e:ptr<Node>,n:u64)->Own<Node>\n    requires Chain(p,e,n); ensures Chain(result,e,n);\n{{return {next}(p,e,n);}}\n"));
    }
    frontend_checks::checked("deep-relay.nera", &source, 42);
    check_erasure(&source);
}

fn check_erasure(source: &str) {
    let ordinary = format!(
        "{}{}",
        source.split("predicate Chain").next().unwrap(),
        &source[source.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !["fold ", "unfold ", "finish ", "requires "]
                .iter()
                .any(|prefix| line.starts_with(prefix))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("checked-call.nera", source);
    let erased = frontend_checks::accepted("erased-call.nera", &ordinary);
    let left = checked.vir().unwrap().as_unit();
    let right = erased.vir().unwrap().as_unit();
    assert_eq!(left.runtime.abis, right.runtime.abis);
    assert_eq!(left.runtime.functions.len(), right.runtime.functions.len());
    for (a, b) in left.runtime.functions.iter().zip(&right.runtime.functions) {
        assert_eq!(a.signature, b.signature);
        assert_eq!(a.blocks.len(), b.blocks.len());
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.instructions
                    .iter()
                    .map(|i| &i.instruction)
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| &i.instruction)
                    .collect::<Vec<_>>()
            );
            assert_eq!(a.terminator.terminator, b.terminator.terminator);
        }
    }
}

#[test]
fn invalid_unknown_tail_calls_fail_resource_obligations() {
    use nera::ResourceObligationKind as K;
    type Case = (&'static str, String, fn(K) -> bool);
    let cases: Vec<Case> = vec![
        (
            "unknown-endpoint-guard",
            SOURCE.replace("root == null<Node>()", "root == end"),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "wrong-link",
            SOURCE.replace("head.next=&raw mut *tail;", "head.next=end;"),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "fabricated-input",
            SOURCE.replace(
                "fold Chain(node,end,n);\n    node=wrap(node,end,n);",
                "node=wrap(node,end,n);\n    fold Chain(node,end,n);",
            ),
            |k| matches!(k, K::PredicateInterfaceValid { ensures: false, .. }),
        ),
        (
            "sealed-read",
            SOURCE.replace(
                "head.next=&raw mut *tail;",
                "head.next=&raw mut *tail; let bad=tail.value;",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "sealed-free",
            SOURCE.replace(
                "head.next=&raw mut *tail;",
                "head.next=&raw mut *tail; free(tail);",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "hidden-address",
            SOURCE.replace(
                "    fold Chain(head,end,limit);",
                "    fold Chain(head,end,limit); let bad=&raw mut *tail;",
            ),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "overlapping-head",
            // Direct local moves now retain the opaque candidate and reject
            // fold before execution. Field transport keeps this negative at
            // the resource layer: head still owns the tail's actual carrier.
            SOURCE
                .replace("fn main", "struct Carrier { item:Own<Node>, } fn main")
                .replace(
                    "let head=alloc<Node>(1); head.value=limit; head.next=&raw mut *tail;",
                    "let box=alloc<Carrier>(1); box.item=tail; let head=box.item; free(box);",
                ),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "lost-tail",
            SOURCE
                .replace("    free(head);", "")
                .replace("    finish Chain(head,end,limit);", "")
                .replace("    return tail;", "    return head;"),
            |k| matches!(k, K::PredicateInterfaceValid { ensures: true, .. }),
        ),
        (
            "double-use",
            SOURCE.replace("    free(node);", "    free(node); free(node);"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
    ];
    for (name, source, expected) in cases {
        let output = frontend_checks::accepted(name, &source);
        let program = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report.functions().values().any(|f| {
                f.cfg()
                    .obligations()
                    .iter()
                    .chain(f.cfg().summary_pending())
                    .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind()))
            }),
            "{name}: {:?}",
            report
                .diagnostics()
                .iter()
                .map(|d| d.message())
                .collect::<Vec<_>>()
        );
    }
}

const RELAY: &str = include_str!("../spec/cases/verify/inductive-relay.nera");

#[test]
fn opaque_relays_rebase_root_and_child_effects_without_dropping_worlds() {
    use nera::verifier::summary::{CallSummaryOutcome, Knowledge, ResourceName, SummaryState};
    frontend_checks::checked("relay.nera", RELAY, 42);
    let output = frontend_checks::accepted("relay.nera", RELAY);
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&unit, Default::default()).unwrap();
    let summary = |name: &str| {
        let id = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id;
        report.functions()[&id].summary()
    };
    for (name, target, slot) in [("forward", "relay", 0), ("relay", "restore", 1)] {
        let caller = summary(name);
        let body = summary(target);
        assert_eq!(caller.state, SummaryState::Closed);
        assert!(caller.recursion.is_none());
        assert_eq!(caller.dependencies.len(), 1);
        assert_eq!(caller.dependencies[0].binding, body.binding);
        assert_eq!(caller.dependencies[0].state, SummaryState::Closed);
        let [call] = caller.call_uses.as_slice() else {
            panic!("one call expected")
        };
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        assert_eq!(call.observation.dependency.as_ref(), Some(&body.binding));
        assert_eq!(
            call.observation.worlds.len(),
            body.inductive.as_ref().unwrap().returns.len()
        );
        assert!(
            call.observation
                .worlds
                .iter()
                .all(|w| w.effects == body.effects)
        );
        let child = ResourceName::InductiveChild { parameter: slot };
        assert!(
            matches!(&caller.effects.may_write, Knowledge::Known(writes) if writes.len()==1 && writes[0].resource == child)
        );
        assert!(
            matches!(&caller.effects.may_read, Knowledge::Known(reads) if reads.iter().any(|r| r.resource==child)
            && reads.iter().any(|r| r.resource == ResourceName::Input { parameter:slot, payload_offsets:vec![] }))
        );
        assert_eq!(caller.effects.may_free, Knowledge::Known(vec![]));
    }
    assert_eq!(summary("relay").call_uses[0].observation.worlds.len(), 2);
    assert_eq!(summary("forward").effects, summary("restore").effects);
}

#[test]
fn relaying_a_restored_head_also_preserves_the_empty_endpoint_owner() {
    let source = include_str!("../spec/cases/verify/inductive-write-restore.nera")
        .replace("=edit_restore(", "=pass(")
        + "\nfn pass(p:Own<Node>,e:ptr<Node>,n:u64)->Own<Node> requires Chain(p,e,n); ensures Chain(result,e,n); {return edit_restore(p,e,n);}";
    frontend_checks::checked("relay-empty.nera", &source, 42);
    let output = frontend_checks::accepted("relay-empty.nera", &source);
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&unit, Default::default()).unwrap();
    let calls = &report.functions()[&unit.runtime().entry]
        .summary()
        .call_uses;
    assert_eq!(calls.len(), 2);
    assert!(
        calls.iter().all(|c| c.symbol == "pass"
            && c.outcome == nera::verifier::summary::CallSummaryOutcome::Applied)
    );
}

#[test]
fn relays_fail_closed_on_wrong_snapshot_unrestored_child_and_evidence_loss() {
    use nera::verifier::summary::{CallSummaryOutcome as Outcome, SummaryState};
    for (source, budget, expected) in [
        (
            RELAY.replace("restore(tail,end,limit);", "restore(tail,end,0);"),
            None,
            Some(Outcome::Preconditions),
        ),
        (
            RELAY.replace("view.value=saved;", ""),
            None,
            Some(Outcome::NotClosed),
        ),
        (RELAY.to_owned(), Some(0), None),
    ] {
        let output = frontend_checks::accepted("invalid-relay.nera", &source);
        let unit = output.vir().unwrap().resolve().unwrap();
        let mut config = nera::CfgAnalysisConfig::default();
        if let Some(budget) = budget {
            config.max_summary_evidence = budget;
        }
        let report = nera::verify_program(&unit, config).unwrap();
        assert!(!report.is_memory_checked_core0());
        for f in unit
            .runtime()
            .functions
            .iter()
            .filter(|f| f.name != "restore")
        {
            let summary = report.functions()[&f.id].summary();
            assert_ne!(summary.state, SummaryState::Closed, "{}", f.name);
            if let Some(expected) = expected {
                let call = &summary.call_uses[0];
                assert_eq!(
                    call.outcome,
                    if f.name == "relay" {
                        expected
                    } else {
                        Outcome::NotClosed
                    }
                );
                assert!(call.observation.worlds.is_empty());
            } else {
                assert!(!summary.audit_complete);
            }
        }
    }
}

#[test]
fn relay_admission_excludes_cycles_disconnected_bodies_multiple_calls_and_borrow_forwarding() {
    let borrowed = include_str!("../spec/cases/verify/inductive-borrow-call.nera")
        .replace("=inspect(", "=pass(")
        + "\nfn pass(view:&mut Node,end:ptr<Node>,limit:u64)->u64 requires Chain(view,end,limit); ensures Chain(view,end,limit); {return inspect(view,end,limit);}";
    for text in [
        RELAY.replace(
            "let out=restore(tail,end,limit);",
            "let out=forward(tail,end,limit);",
        ),
        RELAY.replace("outer=forward(outer,end,n);", "outer=restore(outer,end,n);"),
        RELAY.replace("return out;", "return restore(out,end,limit);"),
        borrowed,
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text("gated-relay.nera", &text));
        assert!(output.vir().is_none());
        assert!(
            output.issues().iter().any(|i| i
                .diagnostic()
                .message()
                .contains("unchanged-owner relay profile")),
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn vir_rechecks_a_reachable_cycle_even_when_every_function_is_called() {
    let source = RELAY.replace(
        "outer=forward(outer,end,n);",
        "outer=forward(outer,end,n); outer=restore(outer,end,n);",
    );
    let output = frontend_checks::accepted("shared-leaf.nera", &source);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let resolved = output.vir().unwrap().resolve().unwrap();
    assert!(
        nera::verify_program(&resolved, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    let forward = unit
        .runtime
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.instructions)
        .find_map(|i| match &i.instruction {
            nera::VirInstruction::Call { target, .. } if target.symbol == "forward" => {
                Some(target.clone())
            }
            _ => None,
        })
        .unwrap();
    let relay = unit
        .runtime
        .functions
        .iter_mut()
        .find(|f| f.name == "relay")
        .unwrap();
    for i in &mut relay.blocks[0].instructions {
        if let nera::VirInstruction::Call { target, .. } = &mut i.instruction {
            assert_eq!(target.signature, forward.signature);
            *target = forward.clone();
        }
    }
    assert!(matches!(
        unit.into_validated().unwrap_err().kind(),
        nera::VirValidationErrorKind::PredicateBodyFeatureGated(_)
    ));
}

#[test]
fn broader_function_profiles_remain_explicitly_gated() {
    for source in [
        SOURCE.replace("return tail;", "return wrap(tail,end,limit);"),
        SOURCE.replace("return tail;", "while false {} return tail;"),
        SOURCE.replace(" ensures Chain(result,end,limit);", ""),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text("gated-call.nera", source));
        assert!(output.vir().is_none());
        assert!(
            output.issues().iter().any(|i| i
                .diagnostic()
                .message()
                .contains("recursive resource validation")),
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn old_call_carrier_cannot_be_reused_by_well_typed_vir() {
    let text = SOURCE.replace(
        "node=wrap(node,end,n);",
        "node=wrap(node,end,n); node=wrap(node,end,n);",
    );
    let output = frontend_checks::accepted("old-carrier.nera", &text);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let mut previous: Option<Vec<nera::VirValueId>> = None;
    for instruction in &mut unit.runtime.functions[0].blocks[0].instructions {
        if let nera::VirInstruction::Call { arguments, .. } = &mut instruction.instruction {
            if let Some(old) = &previous {
                *arguments = old.clone();
            } else {
                previous = Some(arguments.clone());
            }
        }
    }
    let validated = unit.into_validated().unwrap();
    let report = nera::verify_program(&validated.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report.functions()[&nera::VirFunctionId::new(0)]
            .cfg()
            .summary_pending()
            .iter()
            .any(|o| matches!(
                o.obligation().kind(),
                nera::ResourceObligationKind::PredicateInterfaceValid { ensures: false, .. }
            ) && o.obligation().status() == nera::ObligationStatus::Refuted
                && o.obligation().failure()
                    == Some(nera::ResourceFailure::Predicate(
                        nera::verifier::PredicateError::NoMatchingCarrier
                    )))
    );
}
