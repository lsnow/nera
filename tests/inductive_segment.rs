#[path = "support/frontend_checks.rs"]
mod frontend_checks;

const SOURCE: &str = include_str!("../spec/cases/verify/inductive-segment.nera");

#[test]
fn segment_links_survive_calls_and_are_reestablished_after_writes() {
    frontend_checks::checked("inductive-segment.nera", SOURCE, 42);
}

#[test]
fn incorrect_boundaries_and_stale_field_witnesses_fail_the_intended_action() {
    // Action IDs identify the actual constructor/refold being challenged. Each
    // variant must pass source/VIR admission, not merely hit a profile gate.
    for (name, text, action) in [
        (
            "wrong-empty-boundary",
            SOURCE.replace("Segment(end,end,last,last)", "Segment(end,end,start,last)"),
            0,
        ),
        (
            "wrong-predecessor",
            SOURCE.replace(
                "second.value=22; second.prev=start;",
                "second.value=22; second.prev=end;",
            ),
            1,
        ),
        (
            "wrong-endpoint",
            SOURCE.replace("second.next=end;", "second.next=start;"),
            1,
        ),
        (
            "stale-predecessor",
            SOURCE.replace("    second.prev=start;\n", ""),
            5,
        ),
        (
            "stale-next-witness",
            SOURCE.replace("    second.next=end;\n", ""),
            5,
        ),
        (
            "freed-head",
            SOURCE.replace(
                "    fold Segment(second,end,start,last) with(next=saved_next);",
                "    free(second);\n    fold Segment(second,end,start,last) with(next=saved_next);",
            ),
            5,
        ),
    ] {
        let output = frontend_checks::accepted(name, &text);
        let program = output.vir().unwrap().resolve().unwrap();
        let report = nera::verify_program(&program, Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
        assert!(
            cfg.obligations()
                .iter()
                .chain(cfg.summary_pending())
                .any(|o| o.obligation().kind()
                    == nera::ResourceObligationKind::PredicateActionValid { action }
                    && !o.obligation().is_proven()),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn runtime_link_checks_do_not_grant_sealed_field_access_or_admit_pointer_ordering() {
    let text = SOURCE.replacen(
        "    unfold Segment(first,end,end,last);",
        "    assert first.next == last;\n    unfold Segment(first,end,end,last);",
        1,
    );
    let output = frontend_checks::accepted("sealed-link-read.nera", &text);
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(!report.is_memory_checked_core0());
    let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
    assert!(
        cfg.obligations()
            .iter()
            .chain(cfg.summary_pending())
            .any(|o| matches!(
                o.obligation().kind(),
                nera::ResourceObligationKind::PermissionAvailable { .. }
            ) && !o.obligation().is_proven())
    );

    let output = frontend_checks::accepted("segment.nera", SOURCE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    let comparison = unit.runtime.functions[0].blocks[0]
        .instructions
        .iter_mut()
        .find_map(|i| match &mut i.instruction {
            nera::VirInstruction::PointerCompare { predicate, .. } => Some(predicate),
            _ => None,
        })
        .unwrap();
    *comparison = nera::VirIntegerPredicate::LessThan;
    assert!(
        unit.into_validated().is_err(),
        "independent admission still gates ordering"
    );
}

#[test]
fn segment_call_boundaries_preserve_actual_predecessor_and_endpoint_arguments() {
    for (name, text) in [
        (
            "wrong-call-predecessor",
            SOURCE.replacen(
                "relay(first,end,end,last)",
                "relay(first,end,start,last)",
                1,
            ),
        ),
        (
            "wrong-call-endpoint",
            SOURCE.replacen("relay(first,end,end,last)", "relay(first,last,end,last)", 1),
        ),
        (
            "wrong-call-last",
            SOURCE.replacen("relay(first,end,end,last)", "relay(first,end,end,start)", 1),
        ),
    ] {
        let output = frontend_checks::accepted(name, &text);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0(), "{name}");
        let cfg = report.functions()[&nera::VirFunctionId::new(0)].cfg();
        assert!(
            cfg.obligations()
                .iter()
                .chain(cfg.summary_pending())
                .any(|o| matches!(
                    o.obligation().kind(),
                    nera::ResourceObligationKind::PredicateInterfaceValid { ensures: false, .. }
                ) && !o.obligation().is_proven()),
            "{name}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn segment_specifications_and_opened_witnesses_have_no_runtime_abi_or_instructions() {
    let ordinary = format!(
        "{}{}",
        SOURCE.split("predicate Segment").next().unwrap(),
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
    let checked = frontend_checks::accepted("segment.nera", SOURCE);
    let erased = frontend_checks::accepted("segment-erased.nera", &ordinary);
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
