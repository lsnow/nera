#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const SOURCE: &str = include_str!("../spec/cases/verify/inductive-child-open.nera");
#[test]
fn checked_child_unfolds_transfers_its_tail_and_refolds_before_loan_end() {
    frontend_checks::checked("inductive-child-open", SOURCE, 42);
}

fn resource_rejected(source: &str, expected: fn(nera::ResourceObligationKind) -> bool) {
    let out = frontend_checks::accepted("invalid-child-open", source);
    let program = out.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&program, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    let cfg = report.functions()[&nera::VirFunctionId::new(1)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| !o.obligation().is_proven() && expected(o.obligation().kind())),
        "{:?}",
        report.diagnostics()
    );
}

#[test]
fn refold_requires_original_values_and_the_same_exposed_tail() {
    use nera::ResourceObligationKind as K;
    for source in [
        SOURCE.replace("view.value=value;", ""),
        SOURCE.replace("view.next=saved_next;", ""),
        SOURCE.replace("view.value=value;", "view.value=limit;"),
        SOURCE.replace("scratch.next=child_next;", "scratch.next=end;"),
    ] {
        resource_rejected(&source, |k| matches!(k, K::PredicateActionValid { .. }));
    }
}

#[test]
fn unchanged_values_do_not_replace_an_explicit_child_refold() {
    let source = SOURCE.replace("            fold Chain(view,end,limit);", "");
    let output = nera::analyze(&nera::SourceFile::from_text("missing-refold", &source));
    // The source candidate graph rejects the still-open tail. Independent VIR
    // below also checks this boundary without relying on candidate selection.
    assert_ne!(output.status(), nera::FrontendStatus::AcceptedProposal);
}

#[test]
fn repeat_openings_and_empty_suffixes_use_the_same_loan_and_resource_protocol() {
    for source in [
        SOURCE.replace("outer=detach_restore(outer,end,n);", "outer=detach_restore(outer,end,n); outer=detach_restore(outer,end,n);"),
        SOURCE.replace("            fold Chain(view,end,limit);", "            fold Chain(view,end,limit); unfold Chain(view,end,limit); fold Chain(view,end,limit);"),
        SOURCE.replace("    let last=alloc<Node>(1); last.value=77; last.next=end;", "")
            .replace("    fold Chain(last,end,n);", "")
            .replace("node.next=&raw mut *last;", "node.next=end;")
            .replace("    unfold Chain(last,end,n);", "")
            .replace("    assert last.value == 77;", "")
            .replace("    free(last);", "")
            .replace("    finish Chain(last,end,n);", ""),
    ] {
        frontend_checks::checked("repeat-child-open", &source, 42);
    }
}

#[test]
fn independent_vir_cannot_skip_refold_substitute_tail_or_use_owner_authority() {
    use nera::{
        InductivePredicateActionKind as K, InductivePredicateCarrier as C,
        VirPredicateActionKind as A,
    };
    let output = frontend_checks::accepted("independent-child-open", SOURCE);
    for fault in 0..4 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let (owner_permission, other_value) = unit.runtime.functions[1]
            .blocks
            .iter()
            .find_map(|b| {
                let owner = b.instructions.iter().find_map(|i| match i.instruction {
                    nera::VirInstruction::LoanBeginChecked { effect, .. } => {
                        Some(effect.source_permission)
                    }
                    _ => None,
                })?;
                let value = b.instructions.iter().find_map(|i| match i.instruction {
                    nera::VirInstruction::Constant {
                        result,
                        value: nera::VirConstant::U64(7),
                    } => Some(result.id),
                    _ => None,
                })?;
                Some((owner, value))
            })
            .unwrap();
        let request = unit
            .specs
            .predicate_actions_mut()
            .iter_mut()
            .find_map(|a| {
                let A::Inductive(r) = &mut a.kind else {
                    return None;
                };
                (a.location.function() == nera::VirFunctionId::new(1)
                    && r.holder == u32::MAX
                    && matches!(
                        r.kind,
                        K::Fold {
                            carrier: C::Opaque { .. },
                            ..
                        }
                    ))
                .then_some(r)
            })
            .unwrap();
        let K::Fold {
            carrier: C::Opaque { head, tail },
            ..
        } = request.kind
        else {
            panic!()
        };
        match fault {
            0 => {
                request.kind = K::Unfold {
                    carrier: C::Opaque { head, tail },
                    witnesses: vec![],
                }
            }
            1 => {
                request.kind = K::Fold {
                    carrier: C::Opaque {
                        head,
                        tail: Some(u32::MAX - 2),
                    },
                    witnesses: vec![],
                }
            }
            2 => {
                request.kind = K::Fold {
                    carrier: C::Opaque {
                        head: nera::VirPredicateBinding {
                            permission: owner_permission,
                            ..head
                        },
                        tail,
                    },
                    witnesses: vec![],
                }
            }
            _ => request.parameters[2] = other_value,
        }
        let validated = unit.into_validated().unwrap();
        let program = validated.resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "fault {fault}");
        assert!(
            report.functions()[&nera::VirFunctionId::new(1)]
                .cfg()
                .obligations()
                .iter()
                .any(|o| !o.obligation().is_proven()
                    && matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::PredicateActionValid { .. }
                    )),
            "fault {fault}"
        );
    }
}

#[test]
fn explicit_child_actions_erase_without_runtime_predicate_objects_or_new_abi() {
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
    let checked = frontend_checks::accepted("checked-child", SOURCE);
    let erased = frontend_checks::accepted("erased-child", &ordinary);
    let program = erased.vir().unwrap().resolve().unwrap();
    assert_eq!(
        nera::interpret(program.runtime()).unwrap().values(),
        [nera::VirRuntimeValue::U64(42)]
    );
    assert!(
        !nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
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
