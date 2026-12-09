#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-write-restore.nera");

#[test]
fn opaque_head_writes_restore_the_original_values_and_hidden_tail() {
    frontend_checks::checked("inductive-write-restore.nera", SOURCE, 42);
}

#[test]
fn restored_packages_can_be_opened_and_called_again() {
    frontend_checks::checked(
        "repeat-write.nera",
        &SOURCE.replace(
            "outer=edit_restore(outer,end,n);",
            "outer=edit_restore(outer,end,n); outer=edit_restore(outer,end,n);",
        ).replacen(
            "        fold Chain(tail,end,limit);",
            "        fold Chain(tail,end,limit); unfold Chain(tail,end,limit); let saved=tail.next; tail.next=end; tail.next=saved; fold Chain(tail,end,limit);",
            1,
        ),
        42,
    );
}

fn rejected(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-restore.nera", source);
    let program = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&program, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0(), "{source}");
    let cfg = report.functions()[&nera::VirFunctionId::new(1)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{source}\n{:?}",
        report.diagnostics()
    );
}

#[test]
fn refold_requires_original_values_not_just_equal_unknown_abstractions() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE.replace("tail.value=value;", ""),
        SOURCE.replace("tail.next=next;", ""),
        SOURCE.replace("tail.value=value;", "tail.value=limit;"),
        SOURCE.replace("tail.next=next;", "tail.next=end;"),
        SOURCE.replace("let next=tail.next;", "let next=end;"),
    ] {
        rejected(&source, |k| matches!(k, K::PredicateActionValid { .. }));
    }
}

#[test]
fn writing_never_grants_free_or_closed_package_access() {
    use nera::ResourceObligationKind as K;
    rejected(
        &SOURCE.replace("        tail.value=0;", "        free(tail);"),
        |k| matches!(k, K::PermissionCanFree { .. }),
    );
    rejected(
        &SOURCE.replace(
            "        unfold Chain(tail,end,limit);",
            "        tail.value=0; unfold Chain(tail,end,limit);",
        ),
        |k| matches!(k, K::PermissionAvailable { .. }),
    );
}

#[test]
fn boolean_and_usize_fields_restore_their_own_histories() {
    let source = SOURCE
        .replace("value:u64,", "value:u64, flag:bool, size:usize,")
        .replace("node.value=n;", "node.value=n; node.flag=true; node.size=1usize;")
        .replace("outer.value=77;", "outer.value=77; outer.flag=false; outer.size=2usize;")
        .replace("        let value=tail.value;", "        let flag=tail.flag; let size=tail.size; tail.flag=true; tail.size=0usize; tail.flag=flag; tail.size=size;\n        let value=tail.value;");
    // The frozen inductive definition asks for whole-byte initialization.
    // Fill the bool alignment group with real fields rather than assuming
    // padding bytes were initialized by individual field stores.
    let padding_fields = (0..7).map(|i| format!("flag{i}:bool,")).collect::<String>();
    let source = source.replace("flag:bool,", &format!("flag:bool,{padding_fields}"));
    let initialize = |name| {
        (0..7)
            .map(|i| format!("{name}.flag{i}=false;"))
            .collect::<String>()
    };
    let source = source
        .replace(
            "node.flag=true;",
            &format!("node.flag=true;{}", initialize("node")),
        )
        .replace(
            "outer.flag=false;",
            &format!("outer.flag=false;{}", initialize("outer")),
        );
    frontend_checks::checked("typed-restore.nera", &source, 42);
    rejected(
        &source.replace("tail.flag=flag;", "tail.flag=tail.flag0;"),
        |k| matches!(k, nera::ResourceObligationKind::PredicateActionValid { .. }),
    );
}

#[test]
fn nested_heads_retain_read_only_opening() {
    let source = include_str!("../spec/cases/verify/inductive-open.nera")
        .replace(
            "struct Node {",
            "struct Tag { value:u64, } struct Node { tag:Tag,",
        )
        .replace("node.value=n;", "node.tag.value=1; node.value=n;")
        .replace("outer.value=0;", "outer.tag.value=2; outer.value=0;");
    frontend_checks::checked("nested-read.nera", &source, 42);
    rejected(
        &source.replace(
            "        let value=tail.value;",
            "        tail.value=0; let value=tail.value;",
        ),
        |k| matches!(k, nera::ResourceObligationKind::PermissionWritable { .. }),
    );
}

#[test]
fn field_count_bound_preserves_read_only_fallback() {
    let base = include_str!("../spec/cases/verify/inductive-open.nera");
    for extras in [62, 63] {
        let fields = (0..extras)
            .map(|i| format!("extra{i}:u64,"))
            .collect::<String>();
        let initialize = |name| {
            (0..extras)
                .map(|i| format!("{name}.extra{i}=0;"))
                .collect::<String>()
        };
        let source = base
            .replace("struct Node {", &format!("struct Node {{ {fields}"))
            .replace(
                "node.value=n;",
                &format!("node.value=n;{}", initialize("node")),
            )
            .replace(
                "outer.value=0;",
                &format!("outer.value=0;{}", initialize("outer")),
            );
        frontend_checks::checked("wide-read.nera", &source, 42);
        let written = source.replace(
            "        let value=tail.value;",
            "        let saved=tail.value; tail.value=0; tail.value=saved; let value=tail.value;",
        );
        if extras == 62 {
            frontend_checks::checked("wide-write.nera", &written, 42);
        } else {
            rejected(&written, |k| {
                matches!(k, nera::ResourceObligationKind::PermissionWritable { .. })
            });
        }
    }
}

#[test]
fn restoration_actions_erase_but_runtime_writes_and_checks_remain() {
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
    let checked = frontend_checks::accepted("checked.nera", SOURCE);
    let erased = frontend_checks::accepted("erased.nera", &ordinary);
    let program = erased.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(42)]
    );
    nera::backend::X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(program.runtime())
        .unwrap();
    let left = &checked.vir().unwrap().as_unit().runtime;
    let right = &erased.vir().unwrap().as_unit().runtime;
    assert_eq!(left.abis, right.abis);
    assert_eq!(left.functions.len(), right.functions.len());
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
            let edges = |t: &nera::VirTerminator| match t {
                nera::VirTerminator::Jump { target } => vec![target.block],
                nera::VirTerminator::Branch {
                    then_target,
                    else_target,
                    ..
                } => vec![then_target.block, else_target.block],
                nera::VirTerminator::Return { .. } => vec![],
            };
            assert_eq!(
                std::mem::discriminant(&a.terminator.terminator),
                std::mem::discriminant(&b.terminator.terminator)
            );
            assert_eq!(
                edges(&a.terminator.terminator),
                edges(&b.terminator.terminator)
            );
        }
    }
}
