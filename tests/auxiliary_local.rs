#[path = "support/frontend_checks.rs"]
mod frontend_checks;
use nera::{InductivePredicateActionKind as Kind, VirPredicateActionKind as Action};

const DOUBLE: &str = include_str!("../spec/cases/verify/auxiliary-concat-apply.nera");
const SINGLE: &str = r#"
struct Cell { value:u64, next:ptr<Cell>, }
predicate Path(root:ptr<Cell>,end:ptr<Cell>) {
    if (root == end) { }
    else { owns(root); initialized(root,0usize..1usize); Path(root.next,end); }
}
lemma concatenate(a:ptr<Cell>,b:ptr<Cell>,c:ptr<Cell>) {
    requires (Path(a,b) * Path(b,c)) && outside(Path(a,b),c);
    ensures Path(a,c); induction a;
}
fn main()->u64 {
    let end=null<Cell>();
    let first=alloc<Cell>(1); let second=alloc<Cell>(1);
    let last=&raw mut *second;
    first.value=20; first.next=last;
    second.value=22; second.next=end;
    fold Path(last,second);
    fold Path(first,second);
    fold Path(end,end);
    fold Path(second,end);
    fold Path(first,end) using concatenate(first,second,end);
    unfold Path(first,end); unfold Path(second,end);
    let answer=first.value+second.value;
    free(first); free(second);
    unfold Path(end,end); finish Path(end,end);
    finish Path(second,end); finish Path(first,end);
    return answer;
}
"#;

#[test]
fn explicit_fold_applications_check_real_single_and_double_segment_composition() {
    frontend_checks::checked("double.nera", DOUBLE, 42);
    frontend_checks::checked("single.nera", SINGLE, 42);
    let longer = SINGLE
        .replace(
            "let last=&raw",
            "let middle=alloc<Cell>(1); let between=&raw mut *middle;\n    let last=&raw",
        )
        .replace(
            "first.next=last;",
            "first.next=between; middle.value=0; middle.next=last;",
        )
        .replace(
            "fold Path(first,second);",
            "fold Path(middle,second); fold Path(first,second);",
        )
        .replace(
            "unfold Path(first,end); unfold Path(second,end);",
            "unfold Path(first,end); unfold Path(middle,end); unfold Path(second,end);",
        )
        .replace(
            "free(first); free(second);",
            "free(first); free(middle); free(second);",
        )
        .replace(
            "finish Path(second,end); finish Path(first,end);",
            "finish Path(second,end); finish Path(middle,end); finish Path(first,end);",
        );
    frontend_checks::checked("longer-prefix.nera", &longer, 42);
    frontend_checks::checked(
        "renamed.nera",
        &DOUBLE
            .replace("Chain", "Route")
            .replace("concatenate", "attach")
            .replace("next", "forward")
            .replace("prev", "backward"),
        42,
    );
    let mut permuted = SINGLE.replace(
        "Path(root:ptr<Cell>,end:ptr<Cell>)",
        "Path(end:ptr<Cell>,root:ptr<Cell>)",
    );
    for (a, b) in [
        ("root.next", "end"),
        ("a", "b"),
        ("b", "c"),
        ("a", "c"),
        ("last", "second"),
        ("first", "second"),
        ("second", "end"),
        ("first", "end"),
    ] {
        permuted = permuted.replace(&format!("Path({a},{b})"), &format!("Path({b},{a})"));
    }
    frontend_checks::checked("permuted.nera", &permuted, 42);
}

#[test]
fn malformed_local_applications_fail_before_resource_transfer() {
    for source in [
        DOUBLE.replace(
            "using concatenate(first,second,end,end,start,last)",
            "using missing(first,second,end,end,start,last)",
        ),
        DOUBLE.replace(
            "using concatenate(first,second,end,end,start,last)",
            "using concatenate(first,second,end,end,start)",
        ),
        DOUBLE.replace(
            "using concatenate(first,second,end,end,start,last)",
            "using concatenate(first,second,end,end,start,start)",
        ),
        DOUBLE.replace(
            "fold Chain(first,end,end,last) using",
            "unfold Chain(first,end,end,last) using",
        ),
        DOUBLE.replace(
            "fold Chain(first,end,end,last) using",
            "finish Chain(first,end,end,last) using",
        ),
        DOUBLE.replace(
            "fold Chain(first,end,end,last) using",
            "fold Chain(first,end,end,last) with(next=end) using",
        ),
        DOUBLE.replace("    fold Chain(second,end,start,last);\n", ""),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text(
            "invalid-application.nera",
            source,
        ));
        assert_ne!(
            output.status(),
            nera::FrontendStatus::AcceptedProposal,
            "{:?}",
            output.issues()
        );
    }
}

fn application(unit: &nera::VirUnit) -> usize {
    unit.specs
        .predicate_actions()
        .iter()
        .position(
            |a| matches!(&a.kind, Action::Inductive(r) if matches!(r.kind, Kind::Concatenate {..})),
        )
        .unwrap()
}

#[test]
fn independent_vir_validation_binds_helper_substitution_shape_and_location() {
    let output = frontend_checks::accepted("located.nera", DOUBLE);
    for mutation in 0..12 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let index = application(&unit);
        let predicate_origin = unit.specs.predicates()[0].origin;
        let action = &mut unit.specs.predicate_actions_mut()[index];
        let Action::Inductive(request) = &mut action.kind else {
            panic!()
        };
        let Kind::Concatenate {
            helper,
            arguments,
            left,
            right,
            steps,
        } = &mut request.kind
        else {
            panic!()
        };
        match mutation {
            0 => *helper = u32::MAX,
            1 => {
                arguments.pop();
            }
            2 => request.parameters.swap(0, 1),
            3 => arguments[0] = arguments[1],
            4 => *steps = 0,
            5 => *steps = 4097,
            6 => *left = *right,
            7 => request.holder = u32::MAX,
            8 => {
                action.location = nera::VirLocation::FunctionEntry {
                    function: action.location.function(),
                }
            }
            9 => {
                action.location = nera::VirLocation::Instruction {
                    function: action.location.function(),
                    block: action.location.block().unwrap(),
                    ordinal: u64::MAX,
                }
            }
            10 => action.origin = predicate_origin,
            _ => request.opened.push(nera::InductiveOpenedInput {
                action: 0,
                holder: *left,
                branch: nera::predicate_logic::inductive::BranchId::Step,
                binder: 0,
            }),
        }
        assert!(unit.validate().is_err(), "mutation {mutation}");
    }
}

#[test]
fn structurally_valid_requests_still_recheck_current_packages_at_the_fold_obligation() {
    let output = frontend_checks::accepted("current-state.nera", DOUBLE);
    for mutation in 0..5 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let index = application(&unit);
        let action = &mut unit.specs.predicate_actions_mut()[index];
        let id = action.id;
        let Action::Inductive(request) = &mut action.kind else {
            panic!()
        };
        let Kind::Concatenate {
            arguments,
            right,
            steps,
            ..
        } = &mut request.kind
        else {
            panic!()
        };
        match mutation {
            0 => *right = 999,
            1 => *steps += 1,
            2 => arguments[1] = arguments[0],
            3 => arguments[4] = arguments[3],
            _ => {
                let nera::VirLocation::Instruction { ordinal, .. } = &mut action.location else {
                    panic!()
                };
                *ordinal -= 1;
            }
        }
        let unit = unit
            .into_validated()
            .expect("shape is admissible; only resource evidence is wrong");
        let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "mutation {mutation}");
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
fn helper_application_is_erased_from_runtime_and_physical_abi() {
    for source in [
        DOUBLE,
        include_str!("../spec/cases/verify/auxiliary-split-apply.nera"),
    ] {
        let output = frontend_checks::accepted("with.nera", source);
        let plain = format!(
            "{}\nfn main{}",
            source.lines().next().unwrap(),
            source
                .split("fn main")
                .nth(1)
                .unwrap()
                .lines()
                .filter(|line| !["fold ", "unfold ", "finish "]
                    .iter()
                    .any(|word| line.trim_start().starts_with(word)))
                .collect::<Vec<_>>()
                .join("\n")
        );
        let plain = frontend_checks::accepted("without.nera", &plain);
        let (a, b) = (
            output.vir().unwrap().as_unit(),
            plain.vir().unwrap().as_unit(),
        );
        assert_eq!(a.memory, b.memory);
        assert_eq!(a.runtime.abis, b.runtime.abis);
        for (a, b) in a.runtime.functions.iter().zip(&b.runtime.functions) {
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
}

#[test]
fn a_cyclic_endpoint_is_rejected_by_the_actual_fold_application() {
    let source = format!(
        "{}    return 42;\n}}",
        DOUBLE.split("    unfold Chain(first").next().unwrap()
    )
    .replace("second.next=end", "second.next=start")
    .replace(
        "Chain(end,end,second,last)",
        "Chain(start,first,second,last)",
    )
    .replace(
        "Chain(second,end,start,last)",
        "Chain(second,first,start,last)",
    )
    .replace("Chain(first,end,end,last)", "Chain(first,first,end,last)")
    .replace(
        "concatenate(first,second,end,end,start,last)",
        "concatenate(first,second,first,end,start,last)",
    );
    let output = frontend_checks::accepted("cycle.nera", &source);
    let id = output.vir().unwrap().as_unit().specs.predicate_actions()
        [application(output.vir().unwrap().as_unit())]
    .id;
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| o.obligation().kind()
                == nera::ResourceObligationKind::PredicateActionValid { action: id }
                && !o.obligation().is_proven()),
        "{:?}",
        report.diagnostics()
    );
}
