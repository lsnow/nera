#[path = "support/frontend_checks.rs"]
mod frontend_checks;

#[test]
fn local_inductive_source_reaches_verification_interpreter_and_codegen() {
    frontend_checks::checked(
        "inductive-local.nera",
        include_str!("../spec/cases/verify/inductive-local.nera"),
        42,
    );
}

use nera::{ObligationStatus, ResourceObligationKind, VirFunctionId};
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-local.nera");
fn source(body: &str) -> String {
    format!(
        "{} fn main()->u64 {{ {body} return 42; }}",
        SOURCE.split("fn main").next().unwrap()
    )
}
const SETUP: &str =
    "let end=null<Node>(); let n=42; let node=alloc<Node>(1); node.value=n; node.next=end;";
const CLEANUP: &str =
    "free(node); unfold Chain(end,end,n); finish Chain(end,end,n); finish Chain(node,end,n);";

#[test]
fn empty_and_nested_local_packages_verify_without_exporting_authority() {
    for body in [
        "let end=null<Node>(); let n=42; fold Chain(end,end,n); unfold Chain(end,end,n) as(saved); fold Chain(end,end,n) with(done=saved); unfold Chain(end,end,n); finish Chain(end,end,n);".to_owned(),
        format!("{SETUP} let outer=alloc<Node>(1); outer.value=n; outer.next=&raw mut *node;
            fold Chain(end,end,n); fold Chain(node,end,n); fold Chain(outer,end,n);
            unfold Chain(outer,end,n); unfold Chain(node,end,n); {CLEANUP}
            free(outer); finish Chain(outer,end,n);"),
        format!("{SETUP} fold Chain(end,end,n); fold Chain(node,end,n);
            unfold Chain(node,end,n); node.value=7; fold Chain(node,end,n);
            unfold Chain(node,end,n); {CLEANUP}"),
    ] {
        frontend_checks::checked("local-cases.nera", &source(&body), 42);
    }
    // No default is required to restore an already checked witness.
    let text = SOURCE
        .replace("exists done:u64=limit", "exists done:u64")
        .replacen(
            "fold Chain(end,end,n);",
            "fold Chain(end,end,n) with(done=n);",
            1,
        );
    frontend_checks::checked("local-no-default.nera", &text, 42);
    let text = SOURCE
        .replace("else { exists next", "else { exists label:u64; exists next")
        .replacen(
            "fold Chain(node,end,n);",
            "fold Chain(node,end,n) with(label=n);",
            1,
        )
        .replace("as(saved_next)", "as(saved_label,saved_next)")
        .replace(
            "with(next=saved_next)",
            "with(label=saved_label,next=saved_next)",
        );
    frontend_checks::checked("local-step-no-default.nera", &text, 42);
    for (ty, value) in [("usize", "42usize"), ("bool", "true")] {
        let text=source(&format!("let end=null<Node>(); let n={value}; fold Chain(end,end,n); unfold Chain(end,end,n) as(saved); fold Chain(end,end,n) with(done=saved); unfold Chain(end,end,n); finish Chain(end,end,n);"))
            .replace("limit:u64",&format!("limit:{ty}"))
            .replace("done:u64",&format!("done:{ty}"));
        frontend_checks::checked("local-typed-witness.nera", &text, 42);
    }
}

#[test]
fn invalid_local_resources_reach_the_target_action_obligation() {
    for (text, action) in [
        (
            SOURCE.replace("node.next=end;", "node.next=&raw mut *node;"),
            1,
        ),
        (SOURCE.replace("node.value=n;", ""), 1),
        (
            SOURCE.replacen(
                "fold Chain(node,end,n);",
                "free(node); fold Chain(node,end,n);",
                1,
            ),
            1,
        ),
        (
            SOURCE.replace(
                "let answer=node.value;",
                "let answer=node.value; node.next=&raw mut *node;",
            ),
            3,
        ),
    ] {
        let output = frontend_checks::accepted("bad-local.nera", &text);
        let resolved = output.vir().unwrap().resolve().unwrap();
        let cfg = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap();
        assert!(
            cfg.obligations().iter().any(|r| r.obligation().kind()
                == ResourceObligationKind::PredicateActionValid { action }
                && r.obligation().status() == ObligationStatus::Unknown),
            "{:?}",
            cfg.obligations()
        );
        assert!(
            !nera::verify_program(&resolved, Default::default())
                .is_ok_and(|r| r.is_memory_checked_core0())
        );
        assert_eq!(
            cfg,
            nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap(),
            "independent closure replay"
        );
    }
}

#[test]
fn action_reason_reaches_canonical_diagnostic_and_both_text_modes() {
    use nera::verification::{TextReportMode, render_text, verify_source};
    let text = SOURCE.replace("node.next=end;", "node.next=&raw mut *node;");
    let preview = verify_source(
        &nera::SourceFile::from_text("bad-link.nera", text),
        Default::default(),
    );
    let cfg = preview.verification().unwrap().functions()[&VirFunctionId::new(0)].cfg();
    let action = cfg
        .obligations()
        .iter()
        .find(|r| {
            r.obligation().kind() == ResourceObligationKind::PredicateActionValid { action: 1 }
        })
        .unwrap();
    let Some(nera::ResourceFailure::Predicate(error)) = action.obligation().failure() else {
        panic!("missing action cause")
    };
    assert_eq!(action.obligation().status(), ObligationStatus::Unknown);
    let reason = format!("{} ({error:?})", error.class().description());
    assert!(
        preview
            .diagnostics()
            .unwrap()
            .iter()
            .any(|d| d.finding() == action.finding() && d.message().contains(&reason))
    );
    for mode in [TextReportMode::Summary, TextReportMode::Explain] {
        assert!(render_text(&preview, mode).contains(&reason));
    }
}

#[test]
fn sealed_permissions_and_unfinished_packages_cannot_be_ignored_at_exit() {
    for text in [
        source("let end=null<Node>(); let n=42; fold Chain(end,end,n);"),
        SOURCE.replace("finish Chain(node,end,n);", ""),
        SOURCE.replace(
            "unfold Chain(node,end,n) as(saved_next);",
            "free(node); unfold Chain(node,end,n) as(saved_next);",
        ),
    ] {
        let output = frontend_checks::accepted("unfinished-local.nera", &text);
        let resolved = output.vir().unwrap().resolve().unwrap();
        let cfg = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap();
        assert!(
            cfg.obligations()
                .iter()
                .any(|r| !r.obligation().is_proven())
        );
        assert!(
            !nera::verify_program(&resolved, Default::default())
                .is_ok_and(|r| r.is_memory_checked_core0())
        );
    }
    let output = frontend_checks::accepted(
        "unfinished-empty.nera",
        &source("let end=null<Node>(); let n=42; fold Chain(end,end,n);"),
    );
    let cfg = nera::analyze_function_cfg(
        &output.vir().unwrap().resolve().unwrap(),
        VirFunctionId::new(0),
    )
    .unwrap();
    assert!(cfg.obligations().iter().any(|r| matches!(
        r.obligation().kind(),
        ResourceObligationKind::PredicateBoundaryRestored {
            function_exit: true,
            ..
        }
    ) && r.obligation().status()
        == ObligationStatus::Refuted));
}

#[test]
fn local_admission_keeps_general_calls_cycles_and_shared_or_child_loans_gated() {
    for text in [
        SOURCE.replace("return answer;", "while false {} return answer;"),
        SOURCE.replace("return answer;", "return main();"),
        SOURCE.replace("fn main", "predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); } fn main")
            .replace("return answer;", "let extra=alloc<Node>(1); extra.value=7; extra.next=end; fold Seed(extra); unfold Seed(extra); free(extra); finish Seed(extra); return answer;"),
        SOURCE.replace("return answer;", "let x=7; let r=&x; let value=*r; return answer;"),
        SOURCE.replace("return answer;", "let mut x=7; let r=&mut x; let child=&mut *r; let value=*child; return answer;"),
        SOURCE.replace("fn main", "fn identity(x:u64)->u64 { return x; } fn main")
            .replace("return answer;", "return identity(answer);"),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text("gated-local.nera", &text));
        assert!(output.vir().is_none(), "{text}");
        assert!(output.issues().iter().any(|i| i.diagnostic().message().contains("bounded acyclic action profile")), "{:?}",output.issues());
    }
}

#[test]
fn erasure_does_not_add_runtime_operations_or_change_abi() {
    let output = frontend_checks::accepted("local.nera", SOURCE);
    let ordinary: String = SOURCE
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("fold ")
                && !line.starts_with("unfold ")
                && !line.starts_with("finish ")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let ordinary = format!(
        "struct Node {{ value:u64,next:ptr<Node>, }} fn main{}",
        ordinary.split("fn main").nth(1).unwrap()
    );
    let baseline = frontend_checks::accepted("ordinary.nera", &ordinary);
    let a = output.vir().unwrap().as_unit();
    let b = baseline.vir().unwrap().as_unit();
    assert_eq!(a.runtime.abis, b.runtime.abis);
    let instructions = |u: &nera::VirUnit| {
        u.runtime.functions[0].blocks[0]
            .instructions
            .iter()
            .map(|i| i.instruction.clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(instructions(a), instructions(b));
    assert_eq!(
        nera::interpret(output.vir().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        nera::interpret(baseline.vir().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values()
    );
}

#[test]
fn independent_vir_admission_does_not_prove_the_requested_constructor_guard() {
    let output = frontend_checks::accepted("guard.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let nera::VirPredicateActionKind::Inductive(node) = &unit.specs.predicate_actions()[1].kind
    else {
        panic!()
    };
    let root = node.parameters[0];
    let nera::VirPredicateActionKind::Inductive(base) =
        &mut unit.specs.predicate_actions_mut()[0].kind
    else {
        panic!()
    };
    base.parameters[0] = root;
    let validated = unit.into_validated().unwrap();
    let resolved = validated.resolve().unwrap();
    let cfg = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap();
    assert!(cfg.obligations().iter().any(|r| r.obligation().kind()
        == ResourceObligationKind::PredicateActionValid { action: 0 }
        && r.obligation().status() == ObligationStatus::Unknown));
    assert!(
        !nera::verify_program(&resolved, Default::default())
            .is_ok_and(|r| r.is_memory_checked_core0())
    );
}

const CARRIER: &str = include_str!("../spec/cases/verify/inductive-owner-carrier.nera");

#[test]
fn local_inductive_owner_fields_transport_closed_and_hidden_packages() {
    frontend_checks::checked("inductive-owner-carrier.nera", CARRIER, 42);
    // Field use before folding remains an ordinary ownership transition.
    frontend_checks::checked("ordinary-owner-before-fold.nera", &SOURCE
        .replace("fn main", "struct Box { item:Own<Node>, } fn main")
        .replace("let node=alloc<Node>(1);", "let owned=alloc<Node>(1); let box=alloc<Box>(1); box.item=owned; let node=box.item; free(box);"), 42);
}

fn opened_carrier_source() -> String {
    SOURCE.replace("fn main", "struct Box { item:Own<Node>, } fn main")
        .replace("let node=alloc<Node>(1);", "let mut node=alloc<Node>(1);")
        .replace("    let answer=node.value;", "    let box=alloc<Box>(1); box.item=node; node=box.item; free(box);\n    let answer=node.value;")
}

#[test]
fn opened_head_field_roundtrip_preserves_witness_identity_and_refold() {
    frontend_checks::checked("opened-head-field.nera", &opened_carrier_source(), 42);
}

#[test]
fn independently_rebound_vir_still_rejects_the_old_consumed_carrier() {
    let output = frontend_checks::accepted("opened-field.nera", &opened_carrier_source());
    let mut unit = output.vir().unwrap().as_unit().clone();
    let (index, source) = unit
        .specs
        .predicate_actions()
        .iter()
        .enumerate()
        .find_map(|(index, action)| {
            let nera::VirPredicateActionKind::Inductive(request) = &action.kind else {
                return None;
            };
            request
                .head()
                .and_then(|_| request.opened.first())
                .map(|input| (index, input.action as usize))
        })
        .unwrap();
    let nera::VirPredicateActionKind::Inductive(open) =
        &unit.specs.predicate_actions()[source].kind
    else {
        panic!()
    };
    let old = open.head().unwrap();
    let action = &mut unit.specs.predicate_actions_mut()[index];
    let action_id = action.id;
    let nera::VirPredicateActionKind::Inductive(request) = &mut action.kind else {
        panic!()
    };
    assert_ne!(request.head().unwrap().permission, old.permission);
    request.parameters[0] = old.pointer;
    let nera::InductivePredicateActionKind::Fold {
        carrier: nera::InductivePredicateCarrier::Step { head, .. },
        ..
    } = &mut request.kind
    else {
        panic!()
    };
    *head = old;
    let validated = unit.into_validated().unwrap();
    let resolved = validated.resolve().unwrap();
    let cfg = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap();
    assert!(cfg.obligations().iter().any(|r| r.obligation().kind()
        == ResourceObligationKind::PredicateActionValid { action: action_id }
        && r.obligation().status() == ObligationStatus::Unknown));
    assert!(
        !nera::verify_program(&resolved, Default::default())
            .is_ok_and(|r| r.is_memory_checked_core0())
    );
}

fn carrier_unproven(text: &str, expected: impl Fn(ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("invalid-inductive-carrier.nera", text);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let cfg = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap();
    assert!(
        cfg.obligations()
            .iter()
            .any(|r| expected(r.obligation().kind()) && !r.obligation().status().is_proven()),
        "{:?}",
        cfg.obligations()
            .iter()
            .filter(|r| !r.obligation().status().is_proven())
            .collect::<Vec<_>>()
    );
    assert!(
        !nera::verify_program(&resolved, Default::default())
            .is_ok_and(|r| r.is_memory_checked_core0())
    );
}

#[test]
fn stored_packages_cannot_be_dropped_taken_twice_or_taken_while_hidden() {
    carrier_unproven(
        &CARRIER.replace(
            "    unfold Chain(outer,end,n);\n",
            "    node=second.item;\n    unfold Chain(outer,end,n);\n",
        ),
        |k| matches!(k, ResourceObligationKind::ResourcePayloadAvailable { .. }),
    );
    carrier_unproven(
        &CARRIER.replace(
            "    node=second.item;",
            "    node=second.item; let duplicate=second.item; free(duplicate);",
        ),
        |k| matches!(k, ResourceObligationKind::ResourcePayloadAvailable { .. }),
    );
    carrier_unproven(
        &CARRIER.replace(
            "    node=second.item;",
            "    free(second);\n    node=second.item;",
        ),
        |k| {
            matches!(
                k,
                ResourceObligationKind::PredicateBoundaryRestored { .. }
                    | ResourceObligationKind::ResourcePayloadAvailable { .. }
                    | ResourceObligationKind::PermissionAvailable { .. }
                    | ResourceObligationKind::ObjectDropPayloadValid { .. }
            )
        },
    );
}

#[test]
fn own_local_reassignment_is_a_candidate_not_a_package_identity_proof() {
    carrier_unproven(
        &CARRIER
            .replace(
                "    node=second.item;",
                "    node=alloc<Node>(1); node.value=n; node.next=end;",
            )
            .replace("    free(first); free(second);", ""),
        |k| matches!(k, ResourceObligationKind::PredicateActionValid { .. }),
    );
}

#[test]
fn owner_carrier_actions_erase_without_changing_runtime_or_abi() {
    let output = frontend_checks::accepted("carrier.nera", CARRIER);
    let ordinary = CARRIER
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("fold ")
                && !line.starts_with("unfold ")
                && !line.starts_with("finish ")
        })
        .collect::<Vec<_>>()
        .join("\n")
        .replace("free(outer); finish Chain(outer,end,n);", "free(outer);");
    let ordinary = format!(
        "struct Node {{ value:u64,next:ptr<Node>, }} struct Carrier {{ item:Own<Node>, }} fn main{}",
        ordinary.split("fn main").nth(1).unwrap()
    );
    let baseline = frontend_checks::accepted("carrier-erased.nera", &ordinary);
    let instructions = |unit: &nera::VirUnit| {
        unit.runtime.functions[0].blocks[0]
            .instructions
            .iter()
            .map(|i| i.instruction.clone())
            .collect::<Vec<_>>()
    };
    let a = output.vir().unwrap().as_unit();
    let b = baseline.vir().unwrap().as_unit();
    assert_eq!(a.runtime.abis, b.runtime.abis);
    assert_eq!(instructions(a), instructions(b));
}
