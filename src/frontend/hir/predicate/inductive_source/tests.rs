use super::*;
use crate::{FrontendIssueKind, SourceFile};

const DEFINITION: &str = "struct Node { value:u64,next:ptr<Node>, }
    predicate Chain(root:ptr<Node>,end:ptr<Node>,limit:u64) {
        if (root == end) { exists done:u64=limit; done == limit; }
        else { exists next:ptr<Node>=root.next; owns(root);
            initialized(root,0usize..1usize); Chain(next,end,limit); }
    }";
fn source(body: &str) -> SourceFile {
    SourceFile::from_text(
        "inductive-source.nera",
        format!("{DEFINITION} fn main()->u64 {{ {body} return 0; }}"),
    )
}
fn candidate(source: &SourceFile) -> Result<HirProgram, FrontendFailure> {
    let lexed = crate::lex(source);
    let parsed = crate::frontend::parser::parse(source, lexed.tokens(), false).unwrap();
    let graph = crate::frontend::modules::ModuleGraph::single(&parsed.ast).unwrap();
    Elaborator::new(graph).elaborate_candidate(&[&parsed.ast])
}
fn gated(source: &SourceFile) {
    let output = crate::analyze(source);
    assert!(output.hir().is_none() && output.vir().is_none());
    assert!(
        output
            .issues()
            .iter()
            .any(|i| i.kind() == FrontendIssueKind::Unsupported
                && i.diagnostic()
                    .message()
                    .contains("recursive resource validation")),
        "{:?}",
        output.issues()
    );
}
fn rejected(source: &SourceFile, message: &str) {
    let output = crate::analyze(source);
    assert!(output.hir().is_none() && output.vir().is_none());
    assert!(
        output
            .issues()
            .iter()
            .any(|i| i.diagnostic().message().contains(message)),
        "expected {message}: {:?}",
        output.issues()
    );
}

#[test]
fn source_base_actions_reach_public_validated_hir_and_lowering() {
    for explicit in ["", " with(done=n)"] {
        let source = source(&format!(
            "let end=null<Node>(); let n=7;
            fold Chain(end,end,n){explicit}; unfold Chain(end,end,n); finish Chain(end,end,n);"
        ));
        let hir = candidate(&source).unwrap();
        let actions = &hir.specs().predicate_actions;
        assert_eq!(actions.len(), 3);
        let requests: Vec<_> = actions
            .iter()
            .map(|a| {
                let HirPredicateActionKind::Inductive(request) = &a.kind else {
                    panic!()
                };
                assert_eq!(request.parameters[0], request.parameters[1]);
                assert_eq!(request.holder, request.parameters[0].get());
                assert!(request.head().is_none());
                request
            })
            .collect();
        let Kind::Fold {
            carrier: Carrier::Base,
            witnesses,
        } = &requests[0].kind
        else {
            panic!()
        };
        assert_eq!(
            witnesses,
            &vec![(!explicit.is_empty()).then_some(requests[0].parameters[2])]
        );
        assert!(
            matches!(&requests[1].kind, Kind::Unfold { carrier: Carrier::Base, witnesses } if witnesses.is_empty())
        );
        assert_eq!(
            requests[2].kind,
            Kind::Finish {
                head: None,
                tail: None
            }
        );
        crate::frontend::lower::lower(&hir, &source).unwrap();
        admitted(&source);
    }
}

#[test]
fn source_inputs_reject_arity_type_nonlocals_and_branch_foreign_witnesses_before_gate() {
    let setup = "let end=null<Node>(); let n=7; let flag=true;";
    for (action, message) in [
        ("fold Chain(end,end);", "arity mismatch"),
        ("fold Chain(n,end,n);", "input type mismatch"),
        ("fold Chain(end,end,flag);", "input type mismatch"),
        ("fold Chain(end,end,n+1);", "must name a runtime local"),
        (
            "fold Chain(null<Node>(),end,n);",
            "must name a runtime local",
        ),
        (
            "fold Chain(end,end,n) with(done=flag);",
            "input type mismatch",
        ),
        (
            "fold Chain(end,end,n) with(done=n,done=n);",
            "duplicate existential witness",
        ),
        (
            "fold Chain(end,end,n) with(next=end);",
            "selected inductive branch",
        ),
        (
            "unfold Chain(end,end,n) as(a,b);",
            "opened binder arity mismatch",
        ),
    ] {
        rejected(&source(&format!("{setup} {action}")), message);
    }
}

#[test]
fn source_base_witnesses_require_explicit_values_when_no_default_exists() {
    let text = format!(
        "{} fn main()->u64 {{ let end=null<Node>(); let n=7;
        fold Chain(end,end,n); return 0; }}",
        DEFINITION.replace("done:u64=limit", "done:u64")
    );
    rejected(
        &SourceFile::from_text("missing-witness.nera", &text),
        "missing an existential witness",
    );
    let explicit = text.replace(
        "fold Chain(end,end,n);",
        "fold Chain(end,end,n) with(done=n);",
    );
    let file = SourceFile::from_text("explicit-witness.nera", explicit);
    assert!(candidate(&file).is_ok());
    admitted(&file);
}

#[test]
fn source_binding_uses_declared_positions_and_real_lexical_scope() {
    let text = format!(
        "{} fn main()->u64 {{ let end=null<Node>(); let n=7;
        fold Chain(n,end,end); unfold Chain(n,end,end); finish Chain(n,end,end); return 0; }}",
        DEFINITION
            .replace(
                "root:ptr<Node>,end:ptr<Node>,limit:u64",
                "limit:u64,end:ptr<Node>,root:ptr<Node>"
            )
            .replace("root == end", "end == root")
            .replace("Chain(next,end,limit)", "Chain(limit,end,next)")
    );
    let file = SourceFile::from_text("reordered-base.nera", text);
    let hir = candidate(&file).unwrap();
    let HirPredicateActionKind::Inductive(request) = &hir.specs().predicate_actions[0].kind else {
        panic!()
    };
    assert_eq!(request.holder, request.parameters[2].get());
    admitted(&file);
    rejected(
        &source("let end=null<Node>(); { let n=7; } fold Chain(end,end,n);"),
        "name must be defined before it is used",
    );
}

#[test]
fn raw_roots_request_base_without_inventing_a_head_or_a_tail() {
    let hir = lowered_local(&source(
        "let root=null<Node>(); let end=null<Node>(); let n=7; fold Chain(root,end,n);",
    ));
    assert!(matches!(
        requests(&hir)[0].kind,
        Kind::Fold {
            carrier: Carrier::Base,
            ..
        }
    ));
    rejected(
        &source("let root=alloc<Node>(1); let end=null<Node>(); let n=7; fold Chain(root,end,n);"),
        "resource-checked tail selection",
    );
    let source = SourceFile::from_text(
        "inductive-contract.nera",
        format!(
            "{DEFINITION}
        fn main(p:Own<Node>, n:u64)->u64 requires Chain(p,p,n); {{ free(p); return 0; }}"
        ),
    );
    rejected(&source, "inductive interface input type mismatch");
}

#[test]
fn unused_inductive_declarations_still_block_publication_after_candidate_validation() {
    let file = source("");
    assert!(candidate(&file).is_ok());
    gated(&file);
}

#[test]
fn base_scalar_inputs_keep_bool_and_usize_nominal_types_through_lowering() {
    for (ty, value) in [("bool", "true"), ("usize", "7usize")] {
        let definition = DEFINITION
            .replace("limit:u64", &format!("limit:{ty}"))
            .replace("done:u64", &format!("done:{ty}"));
        let file = SourceFile::from_text("typed-base.nera", format!("{definition}
            fn main()->u64 {{ let end=null<Node>(); let n={value};
            fold Chain(end,end,n) with(done=n); unfold Chain(end,end,n); finish Chain(end,end,n); return 0; }}"));
        let hir = candidate(&file).unwrap();
        crate::frontend::lower::lower(&hir, &file).unwrap();
        admitted(&file);
    }
}

const NODE_SETUP: &str = "let end=null<Node>(); let n=7; let root=alloc<Node>(1);
    root.value=n; root.next=end;";

fn requests(hir: &HirProgram) -> Vec<&Request<HirLocalId, HirLocalId>> {
    hir.specs()
        .predicate_actions
        .iter()
        .map(|action| {
            let HirPredicateActionKind::Inductive(request) = &action.kind else {
                panic!()
            };
            request
        })
        .collect()
}
fn lowered_local(file: &SourceFile) -> HirProgram {
    let hir = candidate(file).unwrap();
    crate::frontend::lower::lower(&hir, file).unwrap();
    admitted(file);
    hir
}

#[test]
fn source_step_actions_bind_the_same_head_and_tail_through_refold_and_finish() {
    for explicit in ["", " with(next=end)"] {
        for finish_child in [false, true] {
            let child_finish = if finish_child {
                "unfold Chain(end,end,n); finish Chain(end,end,n);"
            } else {
                ""
            };
            let file = source(&format!(
                "{NODE_SETUP}
                fold Chain(end,end,n); fold Chain(root,end,n){explicit};
                unfold Chain(root,end,n); root.next=end; fold Chain(root,end,n){explicit};
                unfold Chain(root,end,n); free(root); {child_finish}
                finish Chain(root,end,n);"
            ));
            let hir = lowered_local(&file);
            let actions = requests(&hir);
            let tail = actions[0].holder;
            let head = actions[1].parameters[0];
            for action in &actions[1..5] {
                assert_eq!(action.holder, head.get());
                match &action.kind {
                    Kind::Fold { carrier, witnesses } | Kind::Unfold { carrier, witnesses } => {
                        assert_eq!(*carrier, Carrier::Step { head, tail });
                        assert_eq!(witnesses.len(), 1);
                    }
                    _ => panic!(),
                }
            }
            assert_eq!(
                actions.last().unwrap().kind,
                Kind::Finish {
                    head: Some(head),
                    tail: (!finish_child).then_some(tail),
                }
            );
        }
    }
}

#[test]
fn source_step_binding_tracks_nested_children_without_reselecting_descendants() {
    let file = source(&format!(
        "{NODE_SETUP}
        let outer=alloc<Node>(1); outer.value=n; outer.next=&raw mut *root;
        fold Chain(end,end,n); fold Chain(root,end,n); fold Chain(outer,end,n);
        unfold Chain(outer,end,n); unfold Chain(root,end,n);
        free(root); unfold Chain(end,end,n); finish Chain(end,end,n);
        finish Chain(root,end,n); free(outer); finish Chain(outer,end,n);"
    ));
    let hir = lowered_local(&file);
    let actions = requests(&hir);
    assert!(
        matches!(actions[2].kind, Kind::Fold { carrier: Carrier::Step { tail, .. }, .. }
        if tail == actions[1].holder)
    );
    assert!(matches!(
        actions.last().unwrap().kind,
        Kind::Finish {
            head: Some(_),
            tail: None
        }
    ));
}

#[test]
fn source_tail_binding_rejects_missing_hidden_open_finished_and_replaced_children() {
    for (body, message) in [
        ("fold Chain(root,end,n);", "no local candidate"),
        (
            "fold Chain(end,end,n); unfold Chain(end,end,n); fold Chain(root,end,n);",
            "no local candidate",
        ),
        (
            "fold Chain(end,end,n); fold Chain(root,end,n); unfold Chain(end,end,n);",
            "matching preceding",
        ),
        (
            "fold Chain(end,end,n); unfold Chain(end,end,n); finish Chain(end,end,n); fold Chain(root,end,n);",
            "no local candidate",
        ),
        (
            "fold Chain(end,end,n); unfold Chain(end,end,n); finish Chain(end,end,n); fold Chain(end,end,n);",
            "matching preceding",
        ),
        (
            "fold Chain(end,end,n); fold Chain(root,end,n); unfold Chain(root,end,n); unfold Chain(end,end,n); fold Chain(root,end,n);",
            "original closed or finished tail",
        ),
        (
            "fold Chain(end,end,n); fold Chain(root,end,n); finish Chain(root,end,n);",
            "matching preceding",
        ),
        (
            "fold Chain(end,end,n); fold Chain(root,end,n); unfold Chain(root,end,n); unfold Chain(root,end,n);",
            "matching preceding",
        ),
    ] {
        rejected(&source(&format!("{NODE_SETUP} {body}")), message);
    }
}

#[test]
fn source_step_binding_defers_unique_tail_value_matching_to_resources() {
    for (extra, action) in [
        ("let other=8;", "fold Chain(root,end,other);"),
        ("let other=null<Node>();", "fold Chain(root,other,n);"),
        (
            "let other=null<Node>();",
            "fold Chain(root,end,n) with(next=other);",
        ),
    ] {
        let hir = lowered_local(&source(&format!(
            "{NODE_SETUP} {extra} fold Chain(end,end,n); {action}"
        )));
        let actions = requests(&hir);
        assert!(
            matches!(actions[1].kind,Kind::Fold {carrier:Carrier::Step {tail,..},..} if tail==actions[0].holder)
        );
    }
    for (action, message) in [
        (
            "fold Chain(root,end,n) with(done=n);",
            "selected inductive branch",
        ),
        ("fold Chain(root,end,n) with(next=n);", "type mismatch"),
        (
            "fold Chain(root,end,n) with(next=end,next=end);",
            "duplicate existential witness",
        ),
        (
            "unfold Chain(root,end,n) as(a,b);",
            "opened binder arity mismatch",
        ),
    ] {
        rejected(
            &source(&format!("{NODE_SETUP} fold Chain(end,end,n); {action}")),
            message,
        );
    }
}

#[test]
fn source_selection_rejects_changed_branches_unsupported_control_flow_and_rebinding() {
    for barrier in [
        "{}",
        "if true { unfold Chain(end,end,n); } else {}",
        "while false {}",
        "let mut x=0; x=1;",
        "{ fold Chain(root,end,n); }",
    ] {
        let file = source(&format!(
            "{NODE_SETUP} fold Chain(end,end,n); {barrier} fold Chain(root,end,n);"
        ));
        rejected(&file, "no local candidate");
    }
    let file = source(&format!(
        "{NODE_SETUP} {{ fold Chain(end,end,n); }} fold Chain(root,end,n);"
    ));
    rejected(&file, "no local candidate");
    let file = SourceFile::from_text(
        "call-barrier.nera",
        format!(
            "{DEFINITION}
        fn identity(x:u64)->u64 {{ return x; }}
        fn main()->u64 {{ {NODE_SETUP} fold Chain(end,end,n);
            let x=identity(n); fold Chain(root,end,n); return x; }}"
        ),
    );
    rejected(&file, "no local candidate");
}

#[test]
fn source_selection_keeps_nominal_declaration_function_and_shadowing_boundaries() {
    let other = DEFINITION
        .split_once("    predicate")
        .unwrap()
        .1
        .replace("Chain", "Other");
    let file = SourceFile::from_text(
        "declaration.nera",
        format!(
            "{DEFINITION} predicate{other}
        fn main()->u64 {{ {NODE_SETUP} fold Other(end,end,n); fold Chain(root,end,n); return 0; }}"
        ),
    );
    rejected(&file, "no local candidate");
    let file = SourceFile::from_text(
        "function.nera",
        format!(
            "{DEFINITION}
        fn first()->u64 {{ let end=null<Node>(); let n=7; fold Chain(end,end,n); return 0; }}
        fn main()->u64 {{ {NODE_SETUP} fold Chain(root,end,n); return 0; }}"
        ),
    );
    rejected(&file, "no local candidate");
    let file = source(&format!(
        "{NODE_SETUP} fold Chain(end,end,n);
        {{ let end=null<Node>(); fold Chain(root,end,n); }}"
    ));
    rejected(&file, "no local candidate");
}

#[test]
fn source_step_binding_uses_declared_root_and_child_positions() {
    let file = source(&format!(
        "{NODE_SETUP} fold Chain(end,end,n); fold Chain(root,end,n);
        unfold Chain(root,end,n); free(root); finish Chain(root,end,n);"
    ));
    let text = file
        .text()
        .unwrap()
        .replace(
            "root:ptr<Node>,end:ptr<Node>,limit:u64",
            "limit:u64,end:ptr<Node>,root:ptr<Node>",
        )
        .replace("root == end", "end == root")
        .replace("Chain(next,end,limit)", "Chain(limit,end,next)")
        .replace("Chain(end,end,n)", "Chain(n,end,end)")
        .replace("Chain(root,end,n)", "Chain(n,end,root)");
    let hir = lowered_local(&SourceFile::from_text("reordered-step.nera", text));
    let actions = requests(&hir);
    assert_eq!(actions[1].holder, actions[1].parameters[2].get());
    assert!(
        matches!(actions[1].kind, Kind::Fold {carrier: Carrier::Step {tail, ..}, ..} if tail == actions[0].holder)
    );
}

#[test]
fn source_step_without_default_restores_frozen_witnesses_for_refold() {
    let definition =
        DEFINITION.replace("else { exists next", "else { exists label:u64; exists next");
    let make = |body| {
        SourceFile::from_text(
            "step-witness.nera",
            format!(
                "{definition} fn main()->u64 {{ {NODE_SETUP} fold Chain(end,end,n); {body} return 0; }}"
            ),
        )
    };
    rejected(
        &make("fold Chain(root,end,n);"),
        "missing an existential witness",
    );
    let hir = lowered_local(&make(
        "fold Chain(root,end,n) with(label=n);
        unfold Chain(root,end,n) as(saved_label,saved_next);
        fold Chain(root,end,n) with(label=saved_label,next=saved_next);",
    ));
    let actions = requests(&hir);
    assert_eq!(actions[3].opened.len(), 2);
    assert!(actions[3].opened.iter().all(|s| s.action == 2));
    assert!(matches!(&actions[3].kind, Kind::Fold { witnesses, .. } if witnesses == &[None,None]));
}

#[test]
fn source_selection_does_not_claim_that_a_unique_tail_matches_the_heap() {
    // A bad next field still elaborates to the *same request*. Only the resource
    // consumer can reject its mismatch; frontend selection must never prove it.
    let file = source(
        "let end=null<Node>(); let n=7; let root=alloc<Node>(1);
        root.value=n; root.next=&raw mut *root;
        fold Chain(end,end,n); fold Chain(root,end,n);",
    );
    let hir = lowered_local(&file);
    let actions = requests(&hir);
    assert!(
        matches!(actions[1].kind, Kind::Fold {carrier: Carrier::Step {tail, ..}, ..} if tail == actions[0].holder)
    );
}

#[test]
fn source_child_substitution_follows_scalar_witness_defaults_and_explicit_inputs() {
    for (ty, n, other) in [
        ("u64", "7", "8"),
        ("usize", "7usize", "8usize"),
        ("bool", "true", "false"),
    ] {
        let definition = DEFINITION
            .replace("limit:u64", &format!("limit:{ty}"))
            .replace("done:u64", &format!("done:{ty}"))
            .replace(
                "else { exists next",
                &format!("else {{ exists k:{ty}=limit; exists j:{ty}=k; exists next"),
            )
            .replace("Chain(next,end,limit)", "Chain(next,end,j)");
        for (actual, explicit) in [
            ("n", ""),
            ("other", ""),
            ("other", " with(k=n)"),
            ("n", " with(j=other)"),
        ] {
            let file = SourceFile::from_text(
                "scalar-child.nera",
                format!(
                    "{definition}
                fn main()->u64 {{ let end=null<Node>(); let n={n}; let other={other};
                    let root=alloc<Node>(1); root.value=0; root.next=end;
                    fold Chain(end,end,n); fold Chain(root,end,{actual}){explicit}; return 0; }}"
                ),
            );
            // The sole tail remains an untrusted request even when local IDs
            // disagree. Public resource tests check the actual values.
            lowered_local(&file);
        }
    }
}

#[test]
fn opened_base_witnesses_preserve_nominal_types_without_runtime_locals() {
    for (ty, value) in [("u64", "7"), ("usize", "7usize"), ("bool", "true")] {
        let definition = DEFINITION
            .replace("limit:u64", &format!("limit:{ty}"))
            .replace("done:u64=limit", &format!("done:{ty}"));
        let file = SourceFile::from_text(
            "opened-base.nera",
            format!(
                "{definition}
            fn main()->u64 {{ let end=null<Node>(); let n={value};
            fold Chain(end,end,n) with(done=n); unfold Chain(end,end,n) as(saved);
            fold Chain(end,end,n) with(done=saved); return 0; }}"
            ),
        );
        let hir = lowered_local(&file);
        let actions = requests(&hir);
        assert_eq!(
            actions[2].opened,
            vec![crate::InductiveOpenedInput {
                action: 1,
                holder: actions[2].holder,
                branch: BranchId::Base,
                binder: 0
            }]
        );
        assert_eq!(actions[2].values(), actions[2].parameters);
        assert_eq!(hir.functions()[0].body().unwrap().locals.len(), 2);
    }
}

#[test]
fn opened_names_cannot_escape_their_live_package_or_enter_runtime_expressions() {
    let prefix = format!(
        "{NODE_SETUP} fold Chain(end,end,n); fold Chain(root,end,n);
        unfold Chain(root,end,n) as(saved);"
    );
    for (body, message) in [
        (
            "fold Chain(root,end,n); unfold Chain(root,end,n); fold Chain(root,end,n) with(next=saved);",
            "same live package",
        ),
        (
            "{} fold Chain(root,end,n) with(next=saved);",
            "same live package",
        ),
        (
            "{ fold Chain(root,end,n) with(next=saved); }",
            "same live package",
        ),
        (
            "if true {} else {} fold Chain(root,end,n) with(next=saved);",
            "same live package",
        ),
        (
            "let mut x=0; x=1; fold Chain(root,end,n) with(next=saved);",
            "same live package",
        ),
        (
            "free(root); finish Chain(root,end,n); fold Chain(root,end,n) with(next=saved);",
            "same live package",
        ),
        (
            "fold Chain(root,end,n) with(next=saved,next=end);",
            "duplicate existential witness",
        ),
        ("let saved=7;", "cannot shadow"),
        ("let x=saved;", "name must be defined"),
        ("fold Chain(saved,end,n);", "name must be defined"),
    ] {
        rejected(&source(&format!("{prefix} {body}")), message);
    }
    for name in ["root", "n", "end"] {
        rejected(
            &source(&format!(
                "{NODE_SETUP} fold Chain(end,end,n); fold Chain(root,end,n);
            unfold Chain(root,end,n) as({name});"
            )),
            "cannot shadow",
        );
    }
}

#[test]
fn independent_hir_rejects_forged_opened_sources() {
    let original = candidate(&source(&format!(
        "{NODE_SETUP} fold Chain(end,end,n);
        fold Chain(root,end,n); unfold Chain(root,end,n) as(saved);
        fold Chain(root,end,n) with(next=saved);"
    )))
    .unwrap();
    for mutation in 0..8 {
        let mut tables = tables(&original);
        let action = &mut tables.specs.predicate_actions[3];
        let HirPredicateActionKind::Inductive(request) = &mut action.kind else {
            panic!()
        };
        match mutation {
            0 => request.opened[0].action = 3,
            1 => request.opened[0].action = 1,
            2 => request.opened[0].holder += 1,
            3 => request.opened[0].branch = BranchId::Base,
            4 => request.opened[0].binder = 1,
            5 => request.opened.push(request.opened[0]),
            6 => {
                let Kind::Fold { witnesses, .. } = &mut request.kind else {
                    panic!()
                };
                witnesses[0] = Some(request.parameters[1]);
            }
            7 => {
                let statements = &mut tables.functions[0].body.as_mut().unwrap().root.statements;
                let positions: Vec<_> = statements
                    .iter()
                    .enumerate()
                    .filter_map(|(index, s)| {
                        matches!(s.kind, HirStatementKind::Predicate { .. }).then_some(index)
                    })
                    .collect();
                statements.swap(positions[2], positions[3]);
                tables.assign_canonical_node_ids().unwrap();
            }
            _ => unreachable!(),
        }
        assert!(
            HirProgram::from_tables(tables).is_err(),
            "mutation {mutation}"
        );
    }
}

fn tables(base: &HirProgram) -> HirProgramTables {
    HirProgramTables {
        data_layout: base.data_layout(),
        entry_module: base.entry_module_id(),
        entry_function: base.entry_function_id(),
        modules: base.modules().to_vec(),
        types: base.types().to_vec(),
        type_capabilities: base
            .types()
            .iter()
            .map(|t| base.type_capabilities(t.id).unwrap())
            .collect(),
        layouts: base.layouts().to_vec(),
        fields: base.fields().to_vec(),
        variants: base.variants().to_vec(),
        generic_parameters: base.generic_parameters().to_vec(),
        regions: base.regions().to_vec(),
        region_constraints: base.region_constraints().to_vec(),
        functions: base.functions().to_vec(),
        contracts: base.contracts().to_vec(),
        predicates: base.predicates().to_vec(),
        specs: base.specs().clone(),
    }
}

#[test]
fn opened_witnesses_cannot_switch_binders_packages_or_survive_calls() {
    let definition = DEFINITION.replace(
        "exists done:u64=limit;",
        "exists done:u64=limit; exists other:u64=limit;",
    );
    for (action, message) in [
        ("unfold Chain(end,end,n) as(a,a);", "cannot shadow"),
        (
            "unfold Chain(end,end,n) as(a,b); fold Chain(end,end,n) with(done=b,other=a);",
            "same live package",
        ),
        (
            "unfold Chain(end,end,n) as(a,b); fold Chain(other,other,n) with(done=a);",
            "same live package",
        ),
    ] {
        let file = SourceFile::from_text(
            "opened-binders.nera",
            format!(
                "{definition}
            fn main()->u64 {{ let end=null<Node>(); let other=null<Node>(); let n=7;
            fold Chain(end,end,n); {action} return 0; }}"
            ),
        );
        rejected(&file, message);
    }
    let file = SourceFile::from_text(
        "opened-call.nera",
        format!(
            "{DEFINITION}
        fn identity(x:u64)->u64 {{ return x; }}
        fn main()->u64 {{ let end=null<Node>(); let n=7;
        fold Chain(end,end,n); unfold Chain(end,end,n) as(saved); let x=identity(n);
        fold Chain(end,end,n) with(done=saved); return 0; }}"
        ),
    );
    rejected(&file, "same live package");
}

fn admitted(source: &SourceFile) {
    let output = crate::analyze(source);
    assert!(
        output.hir().is_some() && output.vir().is_some(),
        "{:?}",
        output.issues()
    );
}
