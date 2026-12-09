#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-borrow-call.nera");
#[test]
fn borrower_returns_the_same_package_before_caller_cleanup() {
    frontend_checks::checked("inductive-borrow-call.nera", SOURCE, 42);
    frontend_checks::checked(
        "borrow-twice.nera",
        &SOURCE.replace(
            "let observed=inspect(&mut *outer,end,n);",
            "let first=inspect(&mut *outer,end,n); let observed=inspect(&mut *outer,end,n);",
        ),
        42,
    );
    frontend_checks::checked(
        "borrow-constant.nera",
        &SOURCE.replace("return limit;", "return 17;"),
        17,
    );
    frontend_checks::checked(
        "borrow-abi-root-slot.nera",
        &SOURCE
            .replace(
                "inspect(view:&mut Node,end:ptr<Node>,limit:u64)",
                "inspect(end:ptr<Node>,view:&mut Node,limit:u64)",
            )
            .replace("inspect(&mut *outer,end,n)", "inspect(end,&mut *outer,n)"),
        42,
    );
}

#[test]
fn head_loans_and_wrong_arguments_do_not_establish_a_package_precondition() {
    for source in [
        SOURCE.replace("inspect(&mut *outer,end,n)", "inspect(&mut *outer,end,n+1)"),
        SOURCE.replace(
            "    fold Chain(outer,end,n);\n    let observed=inspect(&mut *outer,end,n);",
            "    let observed=inspect(&mut *outer,end,n);\n    fold Chain(outer,end,n);",
        ),
    ] {
        let output = frontend_checks::accepted("bad-borrow.nera", &source);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(report.functions().values().any(|f| {
            f.cfg()
                .obligations()
                .iter()
                .chain(f.cfg().summary_pending())
                .any(|o| {
                    !o.obligation().is_proven()
                        && matches!(
                            o.obligation().kind(),
                            nera::ResourceObligationKind::PredicateInterfaceValid {
                                ensures: false,
                                ..
                            }
                        )
                })
        }));
    }
}

#[test]
fn a_borrowed_package_exposes_no_field_permission_or_free_authority() {
    for source in [
        SOURCE.replace(
            "let address=&raw mut *view;",
            "let value=view.value; let address=&raw mut *view;",
        ),
        SOURCE.replace(
            "let address=&raw mut *view;",
            "view.value=7; let address=&raw mut *view;",
        ),
    ] {
        let output = frontend_checks::accepted("bad-borrower.nera", &source);
        let program = output.vir().unwrap().resolve().unwrap();
        let cfg = nera::analyze_function_cfg(&program, nera::VirFunctionId::new(1)).unwrap();
        assert!(cfg.obligations().iter().any(|o| !o.obligation().is_proven()
            && matches!(
                o.obligation().kind(),
                nera::ResourceObligationKind::PermissionAvailable { .. }
            )));
        assert!(
            !nera::verify_program(&program, Default::default())
                .is_ok_and(|r| r.is_memory_checked_core0())
        );
    }
    // Independent VIR cannot turn the reference ABI into a free capability.
    let output = frontend_checks::accepted("borrow.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let block = &mut unit.runtime.functions[1].blocks[0];
    let pointer = block.parameters[0].id;
    let permission = block.parameters[1].id;
    block
        .instructions
        .iter_mut()
        .find(|i| matches!(i.instruction, nera::VirInstruction::Check { .. }))
        .unwrap()
        .instruction = nera::VirInstruction::Free {
        pointer,
        permission,
    };
    let unit = unit.into_validated().unwrap();
    let cfg =
        nera::analyze_function_cfg(&unit.resolve().unwrap(), nera::VirFunctionId::new(1)).unwrap();
    assert!(cfg.obligations().iter().any(|o| !o.obligation().is_proven()
        && matches!(
            o.obligation().kind(),
            nera::ResourceObligationKind::PermissionAvailable { .. }
        )));
}

#[test]
fn independent_interface_cannot_relabel_a_borrow_as_an_owner_result() {
    let output = frontend_checks::accepted("borrow.nera", SOURCE);
    for fault in 0..4 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        if fault == 3 {
            unit.specs
                .predicate_interfaces_mut()
                .iter_mut()
                .find(|i| !i.ensures)
                .unwrap()
                .bindings
                .clear();
            assert!(unit.into_validated().is_err());
            continue;
        }
        let post = unit
            .specs
            .predicate_interfaces_mut()
            .iter_mut()
            .find(|i| i.ensures)
            .unwrap();
        match fault {
            0 => post.in_place = false,
            1 => post.bindings[0].1 = 0,
            2 => post.arguments.inputs[0].1 = nera::predicate_logic::WitnessInput::Result(0),
            _ => unreachable!(),
        }
        assert!(unit.into_validated().is_err(), "fault {fault}");
    }
}

#[test]
fn borrow_call_specs_erase_without_changing_abi_or_call_loans() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Chain").next().unwrap(),
        &SOURCE[SOURCE.find("fn main").unwrap()..]
    );
    let ordinary = ordinary
        .lines()
        .filter(|line| {
            !["fold ", "unfold ", "finish ", "requires "]
                .iter()
                .any(|prefix| line.trim_start().starts_with(prefix))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("borrow.nera", SOURCE);
    let erased = frontend_checks::accepted("borrow-erased.nera", &ordinary);
    let a = checked.vir().unwrap().as_unit();
    let b = erased.vir().unwrap().as_unit();
    assert_eq!(a.runtime.abis, b.runtime.abis);
    assert_eq!(a.runtime.functions.len(), b.runtime.functions.len());
    for (a, b) in a.runtime.functions.iter().zip(&b.runtime.functions) {
        assert_eq!(a.signature, b.signature);
        assert_eq!(a.blocks.len(), b.blocks.len());
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.instructions
                    .iter()
                    .map(|i| without_origin(&i.instruction))
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| without_origin(&i.instruction))
                    .collect::<Vec<_>>()
            );
            assert_eq!(a.terminator.terminator, b.terminator.terminator);
        }
    }
}

// Origins locate erased source text; they are not executable loan semantics.
fn without_origin(instruction: &nera::VirInstruction) -> nera::VirInstruction {
    let mut instruction = instruction.clone();
    match &mut instruction {
        nera::VirInstruction::LoanBegin { effect, .. }
        | nera::VirInstruction::LoanEnd { effect } => effect.origin = nera::VirOriginId::new(0),
        nera::VirInstruction::LoanEndAuthority { effect } => {
            effect.origin = nera::VirOriginId::new(0)
        }
        _ => {}
    }
    instruction
}
