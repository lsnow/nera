#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-tail-write.nera");
#[test]
fn checked_child_writes_restore_the_original_values_and_package() {
    frontend_checks::checked("inductive-tail-write.nera", SOURCE, 42);
}

fn rejected(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let output = frontend_checks::accepted("bad-child-write", source);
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
fn every_written_field_must_recover_its_own_historical_value() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE.replace("view.value=value;", ""),
        SOURCE.replace("view.next=saved_next;", ""),
        SOURCE.replace("view.value=value;", "view.value=limit;"),
        SOURCE.replace("view.next=saved_next;", "view.next=end;"),
    ] {
        rejected(&source, |k| matches!(k, K::LoanEndedExactlyOnce { .. }));
    }
}

#[test]
fn restoration_does_not_authorize_overlapping_loans_or_early_refold() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE.replace("if (next != null<Node>())", "if (limit == limit)"),
        SOURCE.replace("let view=&mut *next;", "let view=&mut *end;"),
        SOURCE.replace(
            "let value=view.value;",
            "let other=&*next; let value=view.value; assert other.value == other.value;",
        ),
        SOURCE.replace(
            "let value=view.value;",
            "let other=&mut *next; let value=view.value; other.value=0;",
        ),
        SOURCE.replacen(
            "            fold Chain(tail,end,limit);",
            "            fold Chain(tail,end,limit); assert view.value == value;",
            1,
        ),
    ] {
        rejected(&source, |k| {
            matches!(k, K::LoanCompatible { .. } | K::PredicateActionValid { .. })
        });
    }
}

#[test]
fn child_can_be_borrowed_again_after_restoration_including_read_only_mutable_views() {
    for source in [
        SOURCE.replace("outer=detach_restore(outer,end,n);", "outer=detach_restore(outer,end,n); outer=detach_restore(outer,end,n);"),
        SOURCE.replace("view.next=saved_next;", "view.next=saved_next; let again=&mut *next; let saved=again.value; again.value=9; again.value=saved;"),
        include_str!("../spec/cases/verify/inductive-tail-read.nera").replace("let view=&*next;", "let view=&mut *next;"),
    ] {
        frontend_checks::checked("repeat-child-write", &source, 42);
    }
}

#[test]
fn actual_child_store_survives_erasure_but_does_not_prove_restoration() {
    let source = SOURCE.replace("view.value=value;", "");
    let output = frontend_checks::accepted("unrestored-runtime", &source);
    let program = output.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(7)]
    );
    assert!(
        !nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
}

#[test]
fn independent_authority_end_also_requires_child_snapshot_restoration() {
    use nera::{VirInstruction as I, VirLoanAuthorityEffect};
    for restore in [true, false] {
        let source = if restore {
            SOURCE.to_owned()
        } else {
            SOURCE.replace("view.value=value;", "")
        };
        let output = frontend_checks::accepted("authority-end", &source);
        let mut unit = output.vir().unwrap().as_unit().clone();
        let mut replaced = 0;
        for i in unit.runtime.functions[1]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.instructions)
        {
            if let I::LoanEnd { effect } = i.instruction {
                i.instruction = I::LoanEndAuthority {
                    effect: VirLoanAuthorityEffect {
                        source_pointer: effect.source_pointer,
                        source_permission: effect.source_permission,
                        reference: effect.reference,
                        origin: effect.origin,
                    },
                };
                replaced += 1;
            }
        }
        assert_eq!(replaced, 1);
        let validated = unit.into_validated().unwrap();
        let program = validated.resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert_eq!(
            report.is_memory_checked_core0(),
            restore,
            "{:?}",
            report.diagnostics()
        );
        assert_eq!(
            nera::interpret(program.runtime()).unwrap().values(),
            [nera::VirRuntimeValue::U64(if restore { 42 } else { 7 })]
        );
    }
}
