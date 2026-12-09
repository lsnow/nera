#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-tail-read.nera");
#[test]
fn opaque_child_is_read_through_a_checked_reference_and_returned() {
    frontend_checks::checked("inductive-tail-read.nera", SOURCE, 42);
}

#[test]
fn empty_child_and_sequential_borrows_restore_the_same_package() {
    for (name, source) in [
        (
            "repeat-call",
            SOURCE.replace(
                "outer=detach_restore(outer,end,n);",
                "outer=detach_restore(outer,end,n); outer=detach_restore(outer,end,n);",
            ),
        ),
        (
            "repeat-borrow",
            SOURCE.replace(
                "assert value == value;",
                "assert value == value; let second=&*next; let second_value=second.value; assert second_value == second_value;",
            ),
        ),
        (
            "empty-child",
            SOURCE
                .replace("let node=alloc<Node>(1);", "let mut node=alloc<Node>(1);")
                .replace(
                    "    let mut outer=",
                    "    node=detach_restore(node,end,n);
    let mut outer=",
                ),
        ),
    ] {
        assert_ne!(source, SOURCE);
        frontend_checks::checked(name, &source, 42);
    }
}

#[test]
fn unchecked_or_live_child_authority_cannot_be_used_or_refolded() {
    use nera::ResourceObligationKind as K;
    for (name, source) in [
        (
            "no-child-guard",
            SOURCE.replace("if (next != null<Node>())", "if (limit == limit)"),
        ),
        (
            "null-root",
            SOURCE.replace("let view=&*next;", "let view=&*end;"),
        ),
        (
            "changed-link",
            SOURCE.replace("let next=tail.next;", "tail.next=end; let next=tail.next;"),
        ),
        (
            "duplicate-child",
            SOURCE.replace(
                "let value=view.value;",
                "let duplicate=&*next; let value=view.value; let other=duplicate.value; assert other == other;",
            ),
        ),
        (
            "live-refold",
            SOURCE.replacen(
                "            fold Chain(tail,end,limit);",
                "            fold Chain(tail,end,limit); let after=view.value; assert after == after;",
                1,
            ),
        ),
    ] {
        let output = frontend_checks::accepted(name, &source);
        let program = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report
                .functions()
                .values()
                .any(|f| f
                    .cfg()
                    .obligations()
                    .iter()
                    .any(|o| !o.obligation().is_proven()
                        && matches!(
                            o.obligation().kind(),
                            K::LoanCompatible { .. }
                                | K::PredicateActionValid { .. }
                                | K::LoanEndedExactlyOnce { .. }
                        ))),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn checked_child_read_erases_specs_but_not_the_real_access_or_abi() {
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
                .any(|p| line.trim_start().starts_with(p))
        })
        .collect::<Vec<_>>()
        .join("\n");
    let checked = frontend_checks::accepted("checked-tail", SOURCE);
    let erased = frontend_checks::accepted("erased-tail", &ordinary);
    let program = erased.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(42)]
    );
    // Erasure is operational only: the raw address cannot prove the read.
    assert!(
        !nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    nera::backend::X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(program.runtime())
        .unwrap();
    let left = &checked.vir().unwrap().as_unit().runtime;
    let right = &erased.vir().unwrap().as_unit().runtime;
    assert_eq!(left.abis, right.abis);
    for (a, b) in left.functions.iter().zip(&right.functions) {
        assert_eq!(a.signature, b.signature);
        assert_eq!(a.blocks.len(), b.blocks.len());
        for (a, b) in a.blocks.iter().zip(&b.blocks) {
            assert_eq!(
                a.instructions
                    .iter()
                    .map(|i| std::mem::discriminant(&i.instruction))
                    .collect::<Vec<_>>(),
                b.instructions
                    .iter()
                    .map(|i| std::mem::discriminant(&i.instruction))
                    .collect::<Vec<_>>()
            );
        }
    }
}

#[test]
fn independent_vir_cannot_upgrade_or_remove_checked_borrow_authorization() {
    let output = frontend_checks::accepted("checked-tail", SOURCE);
    for mutation in 0..4 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let function = &mut unit.runtime.functions[1];
        let block = function
            .blocks
            .iter_mut()
            .find(|b| {
                b.instructions
                    .iter()
                    .any(|i| matches!(i.instruction, nera::VirInstruction::LoanBeginChecked { .. }))
            })
            .unwrap();
        let endpoint = block
            .parameters
            .iter()
            .skip(1)
            .find(|v| matches!(v.ty, nera::VirType::Pointer { .. }))
            .unwrap()
            .id;
        let instruction = block
            .instructions
            .iter_mut()
            .find(|i| matches!(i.instruction, nera::VirInstruction::LoanBeginChecked { .. }))
            .unwrap();
        let nera::VirInstruction::LoanBeginChecked { effect, .. } = &mut instruction.instruction
        else {
            panic!()
        };
        match mutation {
            0 => effect.kind = nera::VirLoanKind::Mutable,
            1 => effect.parent = Some(effect.loan),
            2 => effect.range.end_bytes = 1,
            _ => effect.source_pointer = endpoint,
        }
        let validated = unit.into_validated();
        if mutation < 3 {
            assert!(validated.is_err(), "mutation {mutation}");
        } else {
            let validated = validated.unwrap();
            let program = validated.resolve().unwrap();
            assert!(
                !nera::verify_program(&program, Default::default())
                    .unwrap()
                    .is_memory_checked_core0()
            );
            assert!(nera::interpret(program.runtime()).is_err());
        }
    }
}
