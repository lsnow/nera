#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-raw-borrow.nera");

#[test]
fn checked_raw_reference_uses_the_opened_actual_carrier_and_ends_before_refold() {
    frontend_checks::checked("inductive-raw-borrow.nera", SOURCE, 42);
}

#[test]
fn raw_addresses_cannot_borrow_closed_freed_or_foreign_resources() {
    use nera::ResourceObligationKind as K;
    let cases = [
        (
            "closed",
            SOURCE
                .replace("        unfold Chain(tail,end,limit);", "")
                .replace(
                    "        let value=view.value;",
                    "        unfold Chain(tail,end,limit);\n        let value=view.value;",
                ),
        ),
        (
            "tail-is-not-head",
            SOURCE.replace(
                "let view=&mut *address;",
                "let child=tail.next; let view=&mut *child;",
            ),
        ),
        (
            "null",
            SOURCE.replace("let view=&mut *address;", "let view=&mut *end;"),
        ),
        (
            "live-loan-refold",
            SOURCE.replace(
                "        fold Chain(tail,end,limit);",
                "        fold Chain(tail,end,limit); assert view.value == value;",
            ),
        ),
    ];
    for (name, source) in cases {
        let output = frontend_checks::accepted(name, &source);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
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
                            K::PermissionAvailable { .. }
                                | K::PointerProvenanceKnown { .. }
                                | K::PermissionMatchesAllocation { .. }
                                | K::PredicateActionValid { .. }
                                | K::LoanCompatible { .. }
                        ))),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn raw_borrow_erasure_keeps_the_same_real_loan_and_native_abi() {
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
fn vir_raw_borrow_cannot_substitute_an_unowned_address_for_the_checked_source() {
    let output = frontend_checks::accepted("raw-borrow.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let function = &mut unit.runtime.functions[1];
    let entry = function
        .blocks
        .iter()
        .find(|b| b.id == function.entry)
        .unwrap();
    let nera::VirTerminator::Branch { then_target, .. } = &entry.terminator.terminator else {
        panic!()
    };
    let endpoint_slot = then_target
        .arguments
        .iter()
        .position(|id| *id == entry.parameters[2].id)
        .unwrap();
    let block = function
        .blocks
        .iter_mut()
        .find(|b| {
            b.instructions
                .iter()
                .any(|i| matches!(i.instruction, nera::VirInstruction::LoanBeginChecked { .. }))
        })
        .unwrap();
    let endpoint = block.parameters[endpoint_slot].id;
    let effect = block
        .instructions
        .iter_mut()
        .find_map(|i| {
            if let nera::VirInstruction::LoanBeginChecked { effect, .. } = &mut i.instruction {
                Some(effect)
            } else {
                None
            }
        })
        .unwrap();
    effect.source_pointer = endpoint;
    let validated = unit.into_validated().unwrap();
    let program = validated.resolve().unwrap();
    assert!(
        !nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert!(nera::interpret(program.runtime()).is_err());
}

#[test]
fn ordinary_raw_aliases_need_live_initialized_owner_authority() {
    let source = "fn main()->u64 { let p=alloc<u64>(1); *p=42; let address=&raw mut *p; let r=&mut *address; let n=*r; free(p); return n; }";
    frontend_checks::checked("raw-alias.nera", source, 42);
    frontend_checks::checked(
        "shared-raw-alias.nera",
        &source.replace("&mut *address", "&*address"),
        42,
    );
    for bad in [
        source.replace("*p=42;", ""),
        source.replace("let r=&mut *address;", "free(p); let r=&mut *address;"),
        source.replace("let n=*r; free(p);", "free(p); let n=*r;"),
    ] {
        let output = frontend_checks::accepted("bad-alias.nera", &bad);
        assert!(
            !nera::verify_program(
                &output.vir().unwrap().resolve().unwrap(),
                Default::default()
            )
            .unwrap()
            .is_memory_checked_core0()
        );
    }
}

#[test]
fn interior_raw_borrows_and_reborrows_use_the_actual_selection() {
    let source = "fn main()->u64 { let p=alloc<u64>(2); *p=1; let address=p+8; *address=42; let r=&mut *address; let n=*r; free(p); return n; }";
    frontend_checks::checked("interior-raw", source, 42);
    frontend_checks::checked(
        "interior-shared",
        &source.replace("&mut *address", "&*address"),
        42,
    );
    frontend_checks::checked(
        "interior-reborrow",
        &source.replace(
            "let n=*r;",
            "let child=&mut *r; *child=41; let shared=&*r; let n=*shared+1;",
        ),
        42,
    );
    frontend_checks::checked(
        "disjoint-raw-loans",
        &source.replace("let n=*r;", "let first=&mut *p; *first=7; let n=*r;"),
        42,
    );
}

#[test]
fn stored_raw_addresses_preserve_checked_access_facts() {
    let source = "struct Holder { address:ptr<u64>, } fn main()->u64 { let p=alloc<u64>(1); *p=42; let h=Holder { address:&raw mut *p }; let address=h.address; let r=&mut *address; let n=*r; free(p); return n; }";
    frontend_checks::checked("stored-raw", source, 42);
    frontend_checks::checked(
        "copied-raw",
        &source.replace(
            "let address=h.address;",
            "let copy=h; let address=copy.address;",
        ),
        42,
    );
    frontend_checks::checked(
        "stored-shared",
        &source.replace("&mut *address", "&*address"),
        42,
    );
    frontend_checks::checked(
        "stored-interior",
        &source
            .replace(
                "alloc<u64>(1); *p=42;",
                "alloc<u64>(2); let target=p+8; *target=42; let base=&raw mut *p; let q=base+8;",
            )
            .replace("address:&raw mut *p", "address:q"),
        42,
    );
}

#[test]
fn raw_borrow_envelopes_and_stored_facts_do_not_grant_authority() {
    use nera::ResourceObligationKind as K;
    let source = "struct Holder { address:ptr<u64>, } fn main()->u64 { let p=alloc<u64>(2); *p=42; let h=Holder { address:&raw mut *p }; let address=h.address; let r=&mut *address; let n=*r; free(p); return n; }";
    type RejectedBorrow = (&'static str, String, fn(K) -> bool);
    let cases: [RejectedBorrow; 7] = [
        (
            "freed",
            source.replace("let r=&mut *address;", "free(p); let r=&mut *address;"),
            |k| matches!(k, K::LoanCompatible { .. } | K::AllocationLive { .. }),
        ),
        ("uninitialized", source.replace("*p=42;", ""), |k| {
            matches!(k, K::ObjectValueBytesInitialized { .. })
        }),
        (
            "misaligned",
            source
                .replace("let h=Holder", "let base=&raw mut *p; let h=Holder")
                .replace("address:&raw mut *p", "address:base+1"),
            |k| matches!(k, K::ObjectAligned { .. }),
        ),
        (
            "one-past",
            source
                .replace("let h=Holder", "let base=&raw mut *p; let h=Holder")
                .replace("address:&raw mut *p", "address:base+16"),
            |k| matches!(k, K::LoanRangeContained { .. }),
        ),
        (
            "foreign",
            source
                .replace("let h=Holder", "let mut other=42; let h=Holder")
                .replace("address:&raw mut *p", "address:&raw mut other"),
            |k| matches!(k, K::LoanCompatible { .. }),
        ),
        (
            "null",
            source.replace("address:&raw mut *p", "address:null<u64>()"),
            |k| matches!(k, K::LoanCompatible { .. }),
        ),
        (
            "overlap",
            source.replace("let n=*r;", "let other=&mut *address; *other=7; let n=*r;"),
            |k| matches!(k, K::LoanCompatible { .. }),
        ),
    ];
    for (name, source, expected) in cases {
        let output = frontend_checks::accepted(name, &source);
        let program = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        assert!(
            report.functions().values().any(|f| f
                .cfg()
                .obligations()
                .iter()
                .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind()))),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn raw_borrow_does_not_guess_between_carriers_or_change_raw_dereference_rules() {
    for (body, message) in [
        (
            "let p=alloc<u64>(1); let q=alloc<u64>(1); *p=1; *q=2; let address=&raw mut *p; let r=&mut *address; free(p); free(q);",
            "one unambiguous existing Own carrier",
        ),
        (
            "let p=alloc<u64>(1); *p=42; let address=&raw mut *p; let n=*address; free(p);",
            "no access permission",
        ),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text(
            "raw-gate.nera",
            format!("fn main()->u64 {{ {body} return 42; }}"),
        ));
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message().contains(message)),
            "{:?}",
            output.issues()
        );
    }
}
