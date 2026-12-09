//! Source selection supplies requests; guard/value proofs belong to resources.
#[path = "support/frontend_checks.rs"]
mod frontend_checks;
use nera::{ObligationStatus, ResourceObligationKind, VirFunctionId};
const NULL: &str = include_str!("../spec/cases/verify/inductive-null-endpoint.nera");
const SEGMENT: &str = include_str!("../spec/cases/verify/inductive-local.nera");
fn source(body: &str) -> String {
    format!(
        "{} fn main()->u64 {{ {body} return 42; }}",
        SEGMENT.split("fn main").next().unwrap()
    )
}
const SETUP: &str =
    "let end=null<Node>(); let n=42; let node=alloc<Node>(1); node.value=n; node.next=end;";
fn unproven(text: &str, action: u32) {
    let output = frontend_checks::accepted("guard-failure.nera", text);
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
        nera::analyze_function_cfg(&resolved, VirFunctionId::new(0)).unwrap()
    );
}
#[test]
fn typed_null_constructor_guards_reach_all_public_consumers() {
    frontend_checks::checked("null-endpoint.nera", NULL, 42);
    frontend_checks::checked(
        "reversed-null-endpoint.nera",
        &NULL.replace("root == null<Node>()", "null<Node>() == root"),
        42,
    );
}
#[test]
fn distinct_raw_locals_can_describe_the_same_empty_endpoint() {
    for setup in [
        "let a=null<Node>(); let end=null<Node>(); let n=42;".to_owned(),
        "let n=42; let node=alloc<Node>(1); node.value=n; node.next=null<Node>(); let a=&raw mut *node; let end=a;".to_owned(),
    ] {
        let cleanup = if setup.contains("alloc") {
            "free(node);"
        } else {
            ""
        };
        frontend_checks::checked(
            "aliased-empty.nera",
            &source(&format!(
                "{setup}
            fold Chain(a,end,n); unfold Chain(a,end,n) as(saved);
            fold Chain(a,end,n) with(done=saved); unfold Chain(a,end,n);
            finish Chain(a,end,n); {cleanup}"
            )),
            42,
        );
    }
}
#[test]
fn unique_tail_matching_uses_actual_addresses_and_scalar_values() {
    let body = format!(
        "{SETUP} let start=null<Node>(); let stop=end; let count=n;
        fold Chain(start,end,n); fold Chain(node,stop,count) with(next=end);
        unfold Chain(node,stop,count); free(node);
        unfold Chain(start,end,n); finish Chain(start,end,n); finish Chain(node,stop,count);"
    );
    frontend_checks::checked("tail-aliases.nera", &source(&body), 42);
    unproven(&source(&body.replace("let count=n;", "let count=43;")), 1);
    unproven(
        &source(&body.replace("node.next=end;", "node.next=&raw mut *node;")),
        1,
    );
}
#[test]
fn a_raw_root_never_supplies_head_authority_or_proves_a_false_guard() {
    let text = source(&format!(
        "{SETUP} let alias=&raw mut *node;
        fold Chain(alias,end,n); unfold Chain(alias,end,n); finish Chain(alias,end,n); free(node);"
    ));
    unproven(&text, 0);
    let output = frontend_checks::accepted("raw-root.nera", &text);
    let nera::VirPredicateActionKind::Inductive(request) =
        &output.vir().unwrap().as_unit().specs.predicate_actions()[0].kind
    else {
        panic!()
    };
    assert!(request.head().is_none());
    unproven(
        &NULL
            .replace(
                "    fold Chain(end,n);",
                "    let alias=&raw mut *node;\n    fold Chain(end,n);",
            )
            .replace("Chain(end,n)", "Chain(alias,n)"),
        0,
    );
}
#[test]
fn ambiguous_tails_are_not_selected_by_order_even_when_runtime_values_match() {
    let text = source(&format!(
        "{SETUP} let a=null<Node>(); let b=null<Node>();
        fold Chain(a,end,n); fold Chain(b,end,n); fold Chain(node,end,n);"
    ));
    let output = nera::analyze(&nera::SourceFile::from_text("ambiguous.nera", &text));
    assert!(output.vir().is_none());
    assert!(
        output.issues().iter().any(|i| i
            .diagnostic()
            .message()
            .contains("ambiguous local tail candidates")),
        "{:?}",
        output.issues()
    );
}
