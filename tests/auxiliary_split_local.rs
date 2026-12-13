#[path = "support/frontend_checks.rs"]
mod frontend_checks;
use nera::{InductivePredicateActionKind as Kind, VirPredicateActionKind as Action};

const SOURCE: &str = include_str!("../spec/cases/verify/auxiliary-split-apply.nera");
const APPLY: &str =
    "unfold Chain(first,end,end,last) using split_at(first,second,end,end,start,last);";

#[test]
fn split_outputs_are_independently_consumable_even_with_a_shared_root_local() {
    frontend_checks::checked("split.nera", SOURCE, 42);
    frontend_checks::checked(
        "renamed.nera",
        &SOURCE
            .replace("Chain", "Route")
            .replace("split_at", "divide")
            .replace("prev", "backward")
            .replace("next", "forward"),
        42,
    );
    // The second owner also names the empty boundary nested in the left output.
    // Moving it must rename both candidates without changing either identity.
    let moved = SOURCE.replacen(APPLY, &format!("{APPLY}\n    let moved=second;"), 1);
    let (before, after) = moved.split_once("let moved=second;").unwrap();
    frontend_checks::checked(
        "moved-cut.nera",
        &format!(
            "{before}let moved=second;{}",
            after.replace("second", "moved")
        ),
        42,
    );
    let reversed = SOURCE.replace(
        "    unfold Chain(first,second,end,start);\n    unfold Chain(second,second,start,start);\n    finish Chain(second,second,start,start);\n    unfold Chain(second,end,start,last);",
        "    unfold Chain(second,end,start,last);\n    unfold Chain(first,second,end,start);\n    unfold Chain(second,second,start,start);\n    finish Chain(second,second,start,start);",
    );
    frontend_checks::checked("right-first.nera", &reversed, 42);
}

#[test]
fn split_then_concatenate_reuses_real_outputs_and_survives_empty_tombstones() {
    let concatenate = include_str!("../spec/cases/verify/auxiliary-concat-apply.nera")
        .split("lemma concatenate")
        .nth(1)
        .unwrap()
        .split("fn main")
        .next()
        .unwrap();
    let source = SOURCE.replace("fn main", &format!("lemma concatenate{concatenate}\nfn main"))
        .replace(
            "    unfold Chain(first,second,end,start);\n    unfold Chain(second,second,start,start);\n    finish Chain(second,second,start,start);",
            "    fold Chain(first,end,end,last) using concatenate(first,second,end,end,start,last);\n    unfold Chain(first,end,end,last);",
        )
        .replace("finish Chain(first,second,end,start);", "finish Chain(first,end,end,last);");
    frontend_checks::checked("roundtrip.nera", &source, 42);
    // Repeat the rewrite at the same addresses: finished synthetic candidates
    // cannot mask the new live instance or be reused as authority.
    let repeated = source.replace(
        "    unfold Chain(first,end,end,last);",
        &format!("    {APPLY}\n    fold Chain(first,end,end,last) using concatenate(first,second,end,end,start,last);\n    unfold Chain(first,end,end,last);"),
    );
    frontend_checks::checked("repeated.nera", &repeated, 42);
}

#[test]
fn split_supports_single_link_permuted_roles_and_longer_prefixes() {
    let source = r#"
struct Cell { value:u64, next:ptr<Cell>, }
predicate Path(end:ptr<Cell>,root:ptr<Cell>) {
    if (root == end) { }
    else { owns(root); initialized(root,0usize..1usize); Path(end,root.next); }
}
lemma divide(a:ptr<Cell>,b:ptr<Cell>,c:ptr<Cell>) {
    requires Path(c,a) && decomposes(Path(c,a),b);
    ensures Path(b,a) * Path(c,b); induction a;
}
fn main()->u64 {
    let end=null<Cell>();
    let first=alloc<Cell>(1); let middle=alloc<Cell>(1); let last=alloc<Cell>(1);
    let m=&raw mut *middle; let l=&raw mut *last;
    first.value=20; first.next=m;
    middle.value=0; middle.next=l;
    last.value=22; last.next=end;
    fold Path(end,end); fold Path(end,last); fold Path(end,middle); fold Path(end,first);
    unfold Path(end,first) using divide(first,last,end);
    unfold Path(last,first); unfold Path(last,middle);
    unfold Path(last,last); finish Path(last,last);
    unfold Path(end,last); unfold Path(end,end); finish Path(end,end);
    let answer=first.value+last.value;
    free(first); free(middle); free(last);
    finish Path(end,last); finish Path(last,middle); finish Path(last,first);
    return answer;
}
"#;
    frontend_checks::checked("permuted-long.nera", source, 42);
    // At the end cut both resulting empty tokens have identical parameters.
    // Finish the visible right one before opening the hidden left boundary.
    let at_end = source.replace("divide(first,last,end)", "divide(first,end,end)")
        .replace(
            "    unfold Path(last,first); unfold Path(last,middle);\n    unfold Path(last,last); finish Path(last,last);\n    unfold Path(end,last); unfold Path(end,end); finish Path(end,end);",
            "    unfold Path(end,end); finish Path(end,end);\n    unfold Path(end,first); unfold Path(end,middle); unfold Path(end,last);\n    unfold Path(end,end); finish Path(end,end);",
        ).replace("finish Path(last,middle); finish Path(last,first);", "finish Path(end,middle); finish Path(end,first);");
    frontend_checks::checked("end-cut.nera", &at_end, 42);
}

fn application(unit: &nera::VirUnit) -> usize {
    unit.specs
        .predicate_actions()
        .iter()
        .position(
            |a| matches!(&a.kind, Action::Inductive(r) if matches!(r.kind, Kind::Split { .. })),
        )
        .unwrap()
}

#[test]
fn malformed_split_requests_fail_independent_vir_admission() {
    let output = frontend_checks::accepted("split.nera", SOURCE);
    for mutation in 0..10 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let index = application(&unit);
        let origin = unit.specs.predicates()[0].origin;
        let a = &mut unit.specs.predicate_actions_mut()[index];
        let Action::Inductive(r) = &mut a.kind else {
            panic!()
        };
        let Kind::Split {
            helper,
            arguments,
            right,
            steps,
        } = &mut r.kind
        else {
            panic!()
        };
        match mutation {
            0 => *helper = 999,
            1 => {
                arguments.pop();
            }
            2 => r.parameters.swap(0, 1),
            3 => arguments[0] = arguments[1],
            4 => *steps = 0,
            5 => *steps = 4097,
            6 => *right = r.holder,
            7 => {
                a.location = nera::VirLocation::FunctionEntry {
                    function: a.location.function(),
                }
            }
            8 => a.origin = origin,
            _ => r.opened.push(nera::InductiveOpenedInput {
                action: 0,
                holder: r.holder,
                branch: nera::predicate_logic::inductive::BranchId::Step,
                binder: 0,
            }),
        }
        assert!(unit.validate().is_err(), "mutation {mutation}");
    }
}

#[test]
fn false_cut_substitutions_and_input_locations_fail_the_resource_obligation() {
    let output = frontend_checks::accepted("split.nera", SOURCE);
    for mutation in 0..5 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let index = application(&unit);
        let a = &mut unit.specs.predicate_actions_mut()[index];
        let id = a.id;
        let Action::Inductive(r) = &mut a.kind else {
            panic!()
        };
        let Kind::Split {
            arguments, steps, ..
        } = &mut r.kind
        else {
            panic!()
        };
        match mutation {
            0 => r.holder = 999,
            1 => *steps += 1,
            2 => arguments[1] = arguments[0],
            3 => arguments[4] = arguments[3],
            _ => {
                let nera::VirLocation::Instruction { ordinal, .. } = &mut a.location else {
                    panic!()
                };
                *ordinal -= 1;
            }
        }
        let unit = unit
            .into_validated()
            .expect("shape valid, resource request false");
        let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
        assert!(
            cfg.obligations()
                .iter()
                .chain(cfg.summary_pending())
                .any(|o| o.obligation().kind()
                    == nera::ResourceObligationKind::PredicateActionValid { action: id }
                    && !o.obligation().is_proven()),
            "mutation {mutation}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn source_split_requires_a_rule_and_a_closed_constructor_path() {
    for source in [
        SOURCE.replace("using split_at", "using missing"),
        SOURCE.replace(
            "split_at(first,second,end,end,start,last)",
            "split_at(first,second,end,end,start)",
        ),
        SOURCE.replace(APPLY, &APPLY.replacen("unfold", "fold", 1)),
        SOURCE.replace(APPLY, &APPLY.replacen("unfold", "finish", 1)),
        SOURCE.replace(
            APPLY,
            &format!("unfold Chain(first,end,end,last);\n{APPLY}"),
        ),
        SOURCE.replace("    fold Chain(first,end,end,last);\n", ""),
        SOURCE.replace(
            "split_at(first,second,end,end,start,last)",
            "split_at(first,last,end,end,start,last)",
        ),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text("invalid-split.nera", source));
        assert_ne!(
            output.status(),
            nera::FrontendStatus::AcceptedProposal,
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn splitting_closed_resources_does_not_restore_node_access() {
    for root in ["first", "second"] {
        let source = SOURCE.replace(APPLY, &format!("{APPLY}\n    let forbidden={root}.value;"));
        let output = frontend_checks::accepted("sealed-access.nera", &source);
        let unit = output.vir().unwrap();
        let id = unit.as_unit().specs.predicate_actions()[application(unit.as_unit())].id;
        let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
        assert!(
            cfg.obligations().iter().any(|o| o.obligation().kind()
                == nera::ResourceObligationKind::PredicateActionValid { action: id }
                && o.obligation().is_proven()),
            "the split itself must succeed"
        );
        assert!(
            cfg.obligations()
                .iter()
                .chain(cfg.summary_pending())
                .any(|o| matches!(
                    o.obligation().kind(),
                    nera::ResourceObligationKind::PermissionAvailable { .. }
                ) && !o.obligation().is_proven()),
            "{root}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn opaque_suffix_split_returns_the_same_entry_responsibility_after_refresh() {
    let source = include_str!("../spec/cases/verify/auxiliary-split-return.nera");
    frontend_checks::checked("opaque-suffix-return.nera", source, 42);
    frontend_checks::checked(
        "repeated-return.nera",
        &source.replace(
            "let returned=wrap(node,end);",
            "let once=wrap(node,end); let returned=wrap(once,end);",
        ),
        42,
    );
    frontend_checks::checked(
        "refold-refreshed-input.nera",
        &source.replace(
            "free(head); finish Path(head,tail);",
            "free(head); finish Path(head,tail);\n        let observed=&raw mut *tail;\n        if (observed != end) { unfold Path(tail,end); let value=tail.value; fold Path(tail,end); }",
        ),
        42,
    );
}

#[test]
fn returning_transformed_suffix_still_requires_cleanup_and_exact_output_authority() {
    use nera::ResourceObligationKind as K;
    let source = include_str!("../spec/cases/verify/auxiliary-split-return.nera");
    type Case = (&'static str, String, fn(K) -> bool);
    let cases: Vec<Case> = vec![
        (
            "missing-prefix-cleanup",
            source.replace("free(head); finish Path(head,tail);", "finish Path(head,tail);"),
            |k| matches!(k, K::PredicateActionValid { .. }),
        ),
        (
            "sealed-suffix-read",
            source.replace("unfold Path(head,end) using divide(head,tail,end);", "unfold Path(head,end) using divide(head,tail,end); let forbidden=tail.value;"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
        (
            "fresh-prefix-is-not-the-input",
            source.replace(
                "        unfold Path(head,end) using divide(head,tail,end);\n        unfold Path(head,tail);\n        unfold Path(tail,tail); finish Path(tail,tail);\n        free(head); finish Path(head,tail);\n        return tail;",
                "        return head;",
            ),
            |k| matches!(k, K::PredicateInterfaceValid { ensures: true, .. }),
        ),
        (
            "caller-double-free",
            source.replace("free(returned);", "free(returned); free(returned);"),
            |k| matches!(k, K::PermissionAvailable { .. }),
        ),
    ];
    for (name, source, expected) in cases {
        let output = frontend_checks::accepted(name, &source);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report.functions().values().any(|f| f
                .cfg()
                .obligations()
                .iter()
                .chain(f.cfg().summary_pending())
                .any(|o| expected(o.obligation().kind()) && !o.obligation().is_proven())),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}
