use super::*;
use crate::frontend::AstPredicateBody;

const SOURCE: &str = include_str!("../../../../spec/cases/frontend/inductive-predicate-gated.nera");

#[test]
fn inductive_predicate_preserves_cases_witness_scope_and_source_spans() {
    let source = SourceFile::from_text("inductive.nera", SOURCE);
    let lexed = crate::lex(&source);
    let parsed = parse(&source, lexed.tokens(), false).unwrap();
    let declaration = &parsed.ast.predicates[0];
    let AstPredicateBody::Inductive(cases) = &declaration.body else {
        panic!("inductive body must not be flattened into finite clauses");
    };
    assert_eq!(
        &SOURCE[cases.guard.span.start()..cases.guard.span.end()],
        "root == end"
    );
    assert!(cases.base.witnesses.is_empty());
    assert_eq!(cases.base.clauses.len(), 1);
    assert_eq!(cases.step.witnesses.len(), 1);
    assert_eq!(cases.step.witnesses[0].name, "next");
    assert_eq!(cases.step.clauses.len(), 4);
    for branch in [&cases.base, &cases.step] {
        let text = &SOURCE[branch.span.start()..branch.span.end()];
        assert!(text.starts_with('{') && text.ends_with('}'));
        assert!(
            branch
                .clauses
                .iter()
                .all(|c| branch.span.start() < c.span.start() && c.span.end() < branch.span.end())
        );
    }
    let text = &SOURCE[declaration.span.start()..declaration.span.end()];
    assert!(text.starts_with("predicate Segment(") && text.ends_with("\n}"));
}

#[test]
fn inductive_predicate_rejects_incomplete_nested_and_mixed_branches() {
    for body in [
        "if p==q { } else { }",
        "if (p==q) { }",
        "if (p==q) { } else owns(p);",
        "if (p==q) { } else { } owns(p);",
        "owns(p); if (p==q) { } else { }",
        "exists x:usize=0usize; if (p==q) { } else { }",
        "if (p==q) { if (p==q) { } else { } } else { }",
        "if (p==q) { let x=0; } else { }",
        "if (p==q) { } else { return; }",
    ] {
        let source = SourceFile::from_text(
            "bad.nera",
            format!("predicate P(p:ptr<u64>,q:ptr<u64>) {{{body}}} fn main()->u64 {{return 0;}}"),
        );
        let lexed = crate::lex(&source);
        assert!(parse(&source, lexed.tokens(), false).is_err(), "{body}");
    }
}

#[test]
fn inductive_predicate_declaration_budget_is_shared_by_both_branches() {
    for (left, right, accepted) in [(48, 48, true), (48, 49, false), (97, 0, false)] {
        let source = SourceFile::from_text(
            "clauses.nera",
            format!(
                "predicate P(p:ptr<u64>) {{if (true) {{{}}} else {{{}}}}} fn main()->u64 {{return 0;}}",
                "true;".repeat(left),
                "true;".repeat(right)
            ),
        );
        let lexed = crate::lex(&source);
        assert_eq!(parse(&source, lexed.tokens(), false).is_ok(), accepted);
    }
    for (right, accepted) in [(16, true), (17, false)] {
        let witnesses = |count| {
            (0..count)
                .map(|i| format!("exists x{i}:usize;"))
                .collect::<String>()
        };
        let source = SourceFile::from_text(
            "witnesses.nera",
            format!(
                "predicate P(p:ptr<u64>) {{if (true) {{{}}} else {{{}}}}} fn main()->u64 {{return 0;}}",
                witnesses(16),
                witnesses(right)
            ),
        );
        let lexed = crate::lex(&source);
        assert_eq!(parse(&source, lexed.tokens(), false).is_ok(), accepted);
    }
}

#[test]
fn finite_predicate_body_keeps_existing_witnesses_and_clauses() {
    let source = SourceFile::from_text(
        "finite.nera",
        "predicate P(p:ptr<u64>) {exists n:usize=1usize; owns(p); initialized(p,0usize..n);} fn main()->u64{return 0;}",
    );
    let lexed = crate::lex(&source);
    let parsed = parse(&source, lexed.tokens(), false).unwrap();
    let AstPredicateBody::Finite(body) = &parsed.ast.predicates[0].body else {
        panic!("existing predicate must remain finite");
    };
    assert_eq!(body.witnesses.len(), 1);
    assert_eq!(body.clauses.len(), 2);
}
