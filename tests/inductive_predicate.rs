use nera::{FrontendIssueKind, SourceFile, analyze};

const SOURCE: &str = include_str!("../spec/cases/frontend/inductive-predicate-gated.nera");

#[test]
fn parsed_inductive_declarations_cannot_publish_hir_or_vir() {
    for source in [
        SOURCE.to_owned(),
        SOURCE.replace("root == end", "end == root"),
        SOURCE.replace("root == end", "root == null<Node>()"),
        SOURCE
            .replace("Segment", "Chain")
            .replace("root", "head")
            .replace("next", "link"),
        SOURCE
            .replace(
                "root:ptr<Node>, end:ptr<Node>, before:ptr<Node>, last:ptr<Node>",
                "before:ptr<Node>, last:ptr<Node>, end:ptr<Node>, root:ptr<Node>",
            )
            .replace("Segment(next,end,root,last)", "Segment(root,last,end,next)"),
        SOURCE.replace(
            "fn main()->u64 { return 0; }",
            "fn main()->u64 { assert true; return 0; }",
        ),
    ] {
        let output = analyze(&SourceFile::from_text("gated.nera", source));
        // Public analysis intentionally withholds the AST after semantic
        // admission fails. Parser tests independently inspect both branches.
        assert!(output.hir().is_none());
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|issue| issue.kind() == FrontendIssueKind::Unsupported
                    && issue
                        .diagnostic()
                        .message()
                        .contains("recursive resource validation")),
            "{:?}",
            output.issues()
        );
    }
}

fn rejected_definition(source: &str, expected: &str) {
    let output = analyze(&SourceFile::from_text("invalid-inductive.nera", source));
    assert!(output.hir().is_none() && output.vir().is_none());
    assert!(
        output
            .issues()
            .iter()
            .any(|i| i.diagnostic().message().contains(expected)),
        "expected {expected}: {:?}",
        output.issues()
    );
    assert!(
        !output.issues().iter().any(|i| i
            .diagnostic()
            .message()
            .contains("unused definitions remain outside the local action profile")),
        "invalid definition reached the execution gate: {:?}",
        output.issues()
    );
}

#[test]
fn malformed_constructors_are_rejected_before_the_execution_gate() {
    for (from, to, message) in [
        ("root == end", "true", "expected an address equality"),
        ("root == end", "root != end", "base guard"),
        ("root == end", "root == root", "base guard"),
        ("root == end", "root == null<u64>()", "address type"),
        (
            "before == last;",
            "owns(root);",
            "base case must have no resources",
        ),
        (
            "before == last;",
            "root.prev == last;",
            "direct raw field of the owned root",
        ),
        ("owns(root);", "", "exactly one owned root"),
        (
            "owns(root);",
            "owns(root); owns(root);",
            "exactly one owned root",
        ),
        (
            "initialized(root,0usize..1usize);",
            "",
            "explicit whole-root initialization",
        ),
        (
            "initialized(root,0usize..1usize);",
            "initialized(root,0usize..2usize);",
            "whole-node initialization requires 0..1",
        ),
        (
            "Segment(next,end,root,last);",
            "",
            "exactly one positive recursive child",
        ),
        (
            "Segment(next,end,root,last);",
            "Segment(next,end,root,last); Segment(next,end,root,last);",
            "exactly one positive recursive child",
        ),
        (
            "Segment(next,end,root,last);",
            "Other(next,end,root,last);",
            "direct positive self applications",
        ),
        (
            "Segment(next,end,root,last);",
            "Segment(next,end,root);",
            "child arity mismatch",
        ),
        (
            "Segment(next,end,root,last);",
            "Segment(root,end,root,last);",
            "child root must come from",
        ),
        (
            "Segment(next,end,root,last);",
            "Segment(next,root,root,last);",
            "preserve the endpoint",
        ),
        (
            "Segment(next,end,root,last);",
            "Segment(next,end,before,last);",
            "child predecessor",
        ),
        (
            "root.next;",
            "end.next;",
            "direct raw field of the owned root",
        ),
        (
            "exists next:ptr<Node> = root.next;",
            "exists next:ptr<Node> = later; exists later:ptr<Node> = root.next;",
            "unbound address",
        ),
        (
            "before == last;",
            "next == last;",
            "outside its branch scope",
        ),
        (
            "exists next:ptr<Node> = root.next;",
            "exists next:ptr<u64> = root.next;",
            "address type",
        ),
        ("value:u64", "value:Own<u64>", "node shape"),
        ("value:u64", "value:&mut u64", "node shape"),
    ] {
        rejected_definition(&SOURCE.replace(from, to), message);
    }
}

#[test]
fn witness_names_are_branch_local_and_defaults_do_not_imply_initialization() {
    let source = SOURCE.replace(
        "before == last;",
        "exists next:ptr<Node> = null<Node>(); before == last;",
    );
    let output = analyze(&SourceFile::from_text("branch-witness.nera", &source));
    assert!(
        output.issues().iter().any(|i| i
            .diagnostic()
            .message()
            .contains("unused definitions remain outside the local action profile")),
        "{:?}",
        output.issues()
    );
    rejected_definition(
        &source.replace("initialized(root,0usize..1usize);", ""),
        "explicit whole-root initialization",
    );
    rejected_definition(
        &SOURCE.replace(
            "exists next:ptr<Node> = root.next;",
            "exists next:ptr<Node> = root.next; exists next:ptr<Node> = root.next;",
        ),
        "duplicate or empty binder",
    );
}

#[test]
fn all_declared_address_parameters_fit_the_recursive_call_budget() {
    for count in [64, 65] {
        let parameters = (0..count)
            .map(|i| format!("p{i}:ptr<Node>"))
            .collect::<Vec<_>>()
            .join(",");
        let arguments = (0..count)
            .map(|i| {
                if i == 0 {
                    "p0.next".to_owned()
                } else {
                    format!("p{i}")
                }
            })
            .collect::<Vec<_>>()
            .join(",");
        let source = format!(
            "struct Node {{ next:ptr<Node>, }}
            predicate Chain({parameters}) {{ if (p0 == p1) {{ }} else {{
                owns(p0); initialized(p0,0usize..1usize); Chain({arguments});
            }} }} fn main()->u64 {{return 0;}}"
        );
        let output = analyze(&SourceFile::from_text("parameter-budget.nera", source));
        let expected = if count == 64 {
            "unused definitions remain outside the local action profile"
        } else {
            "budget exceeded"
        };
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message().contains(expected)),
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn unused_inductive_definition_in_another_module_is_still_rejected() {
    use nera::session::CompilerSession;
    use nera::source::{SourceDatabase, SourceInput};
    let files = vec![
        SourceInput::new(
            "app",
            SourceFile::from_text("app.nera", "module app; fn main()->u64{return 0;}"),
        ),
        SourceInput::new(
            "lib",
            SourceFile::from_text("lib.nera", format!("module lib; {SOURCE}")),
        ),
    ];
    let compiler = CompilerSession::modules(
        SourceDatabase::new(files).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let output = compiler.analyze("app").unwrap();
    assert!(output.frontend().vir().is_none());
    assert!(
        output.frontend().issues().iter().any(|issue| issue.kind()
            == FrontendIssueKind::Unsupported
            && issue
                .diagnostic()
                .message()
                .contains("recursive resource validation")),
        "{:?}",
        output.frontend().issues()
    );
}

fn scalar_source() -> String {
    SOURCE.replace(
        "last:ptr<Node>)",
        "last:ptr<Node>, bound:u64, index:usize, enabled:bool)",
    ).replace(
        "before == last;",
        "exists item:u64 = bound; before == last; item <= bound; enabled || !enabled; index >= 0usize;",
    ).replace(
        "owns(root);",
        "exists item:u64 = root.value; exists chosen:bool = enabled; owns(root); item <= bound + 1u64; chosen || !chosen;",
    ).replace(
        "Segment(next,end,root,last);",
        "Segment(next,end,root,last,bound,index + 1usize,enabled);",
    )
}

#[test]
fn mixed_scalar_definitions_reach_only_the_resource_gate() {
    let source = scalar_source();
    let parameters = (2..64)
        .map(|i| format!("p{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let arguments = (2..64)
        .map(|i| format!("p{i}"))
        .collect::<Vec<_>>()
        .join(",");
    for source in [
        source.clone(),
        format!(
            "struct Node {{ next:ptr<Node>, }}
             predicate Chain(root:ptr<Node>, end:ptr<Node>, {parameters}) {{
                if (root == end) {{ }} else {{
                    owns(root); initialized(root,0usize..1usize);
                    Chain(root.next,end,{arguments});
                }}
             }} fn main()->u64 {{return 0;}}"
        ),
        source
            .replace(
                "bound:u64, index:usize, enabled:bool",
                "enabled:bool, bound:u64, index:usize",
            )
            .replace(
                "last,bound,index + 1usize,enabled",
                "last,enabled,bound,index + 1usize",
            ),
        // Move a scalar ahead of the observed head: observation slots must be
        // rebound to declaration positions, not compact address indices.
        source
            .replace("root:ptr<Node>,", "bound:u64, root:ptr<Node>,")
            .replace("last:ptr<Node>, bound:u64,", "last:ptr<Node>,")
            .replace(
                "Segment(next,end,root,last,bound,",
                "Segment(bound,next,end,root,last,",
            ),
    ] {
        let output = analyze(&SourceFile::from_text("scalar-inductive.nera", source));
        assert!(output.hir().is_none() && output.vir().is_none());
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
fn scalar_type_scope_observation_and_resource_errors_fail_before_admission() {
    let source = scalar_source();
    for (from, to, expected) in [
        ("item <= bound;", "item + bound;", "ill-typed"),
        ("index + 1usize", "index + 1u64", "ill-typed"),
        (
            "bound,index + 1usize,enabled",
            "enabled,index + 1usize,enabled",
            "ill-typed",
        ),
        (
            "exists item:u64 = bound;",
            "exists item:u64 = root.value;",
            "invalid scalar expression",
        ),
        (
            "exists item:u64 = root.value;",
            "exists item:u64 = end.value;",
            "invalid scalar expression",
        ),
        (
            "exists item:u64 = root.value;",
            "exists item:u64 = later; exists later:u64 = bound;",
            "unbound address",
        ),
        ("item <= bound;", "chosen;", "expected an address equality"),
        (
            "exists item:u64 = root.value;",
            "exists item:usize = root.value;",
            "ill-typed",
        ),
        (
            "initialized(root,0usize..1usize);",
            "",
            "explicit whole-root initialization",
        ),
        ("owns(root);", "owns(bound);", "exactly one owned root"),
        ("root == end", "root == bound", "address type"),
        (
            "exists item:u64 = root.value;",
            "exists item:u64 = root.next;",
            "address type",
        ),
    ] {
        rejected_definition(&source.replace(from, to), expected);
    }
}
