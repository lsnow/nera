#[path = "support/frontend_checks.rs"]
mod frontend_checks;
const NODE: &str = include_str!("../spec/cases/verify/auxiliary-node.nera");
const PURE: &str = include_str!("../spec/cases/verify/auxiliary-pure.nera");
#[test]
fn finite_helpers_check_empty_facts_and_single_node_call_conversion() {
    frontend_checks::checked("auxiliary-node.nera", NODE, 42);
    frontend_checks::checked("auxiliary-pure.nera", PURE, 42);
    frontend_checks::checked(
        "auxiliary-empty.nera",
        include_str!("../spec/cases/verify/auxiliary-empty.nera"),
        42,
    );
}

#[test]
fn finite_actions_report_their_runtime_anchor_without_a_separate_occurrence() {
    let out = frontend_checks::accepted("auxiliary-node.nera", NODE);
    let unit = out.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&unit, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let actions = out.vir().unwrap().as_unit().specs.predicate_actions();
    assert_eq!(actions.len(), 3);
    for action in actions {
        let function = &report.functions()[&action.location.function()];
        let check = function
            .cfg()
            .obligations()
            .iter()
            .find(|c| {
                c.obligation().kind()
                    == nera::ResourceObligationKind::PredicateActionValid { action: action.id }
            })
            .unwrap();
        assert_eq!(check.finding().occurrence(), None);
        assert_eq!(check.finding().origin(), action.origin);
        assert_eq!(check.location(), action.location);
    }
}

fn rejected(source: &str, message: &str) {
    let output = nera::analyze(&nera::SourceFile::from_text("rejected-helper.nera", source));
    assert_ne!(
        output.status(),
        nera::FrontendStatus::AcceptedProposal,
        "{source}"
    );
    assert!(
        format!("{:?}", output.issues()).contains(message),
        "{:?}",
        output.issues()
    );
}

#[test]
fn declarations_are_checked_even_when_unused_and_dependencies_are_not_axioms() {
    for suffix in [
        "lemma false_fact(x:u64,y:u64) { requires true; ensures x == y; }",
        "lemma a(x:u64,y:u64) { requires x == y; ensures y == x; using a; }",
        "lemma a(x:u64,y:u64) { requires x == y; ensures y == x; using b; } lemma b(x:u64,y:u64) { requires x == y; ensures y == x; using a; }",
        "lemma a(x:u64,y:bool) { requires x == y; ensures y == x; }",
        "lemma a(x:u64,y:u64) { requires x == y; ensures y == x; using missing; }",
    ] {
        rejected(
            &format!("fn main()->u64 {{return 42;}} {suffix}"),
            "auxiliary",
        );
    }
    rejected(
        &NODE.replace("initialized(p.value,0usize..1usize);", ""),
        "auxiliary proof failed",
    );
    rejected(
        &PURE.replace("using reuse(a,b)", "using missing(a,b)"),
        "helper candidate",
    );
    rejected(
        &PURE.replace("using reuse(a,b)", "using reuse(a,a)"),
        "auxiliary",
    );
    rejected(
        &PURE.replace("lemma empty", "pub lemma empty"),
        "module-private",
    );
}

#[test]
fn finite_conversion_requires_the_actual_live_closed_source_resource() {
    for source in [
        NODE.replace("fold Stored(node);", ""),
        NODE.replace("fold Stored(node);", "fold Ready(node);"),
        NODE.replace("node.value=42;", ""),
        NODE.replace(
            "fold Stored(node);",
            "fold Stored(node); unfold Stored(node);",
        ),
    ] {
        let output = frontend_checks::accepted("missing-premise.nera", &source);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0(), "{source}");
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| {
                    matches!(
                        o.obligation().failure(),
                        Some(nera::ResourceFailure::Predicate(_))
                    ) && o.obligation().status() == nera::ObligationStatus::Unknown
                }),
            "{source}"
        );
    }
    // Without the checked candidate, the different predicate identities cannot
    // cross the call just because their physical representations are equal.
    let plain = NODE.replace(" using expose(node)", "");
    let output = frontend_checks::accepted("no-candidate.nera", &plain);
    assert!(
        !nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default()
        )
        .unwrap()
        .is_memory_checked_core0()
    );
}

#[test]
fn checked_helper_is_rebound_for_each_call_and_instance() {
    let source = NODE.replacen(
        "return answer;",
        "let other=alloc<Node>(1); other.value=0; fold Stored(other); return answer + read(other);",
        1,
    );
    frontend_checks::checked("two-helper-calls.nera", &source, 42);
}

#[test]
fn independent_vir_validation_replays_proofs_types_modules_and_targets() {
    use nera::predicate_logic::auxiliary::{Claim, Proof, Target};
    let output = frontend_checks::accepted("helpers.nera", NODE);
    let base = output.vir().unwrap().as_unit();
    for mutation in 0..8 {
        let mut unit = base.clone();
        match mutation {
            0 => unit.specs.helpers[0].proof = Proof::Reflexivity,
            1 => unit.specs.helpers[0].definition.dependencies.push(0),
            2 => unit.specs.helpers[0].definition.module = 999,
            3 => unit.specs.helper_applications[0].helper = 999,
            4 => unit.specs.helper_applications[0].function = 0,
            5 => unit.specs.helper_applications[0].parameters[0] = 999,
            6 => unit.specs.helper_applications[0].target = Target::Clause(0),
            7 => unit.specs.helpers[0].definition.conclusion = Claim::True,
            _ => unreachable!(),
        }
        assert_eq!(
            unit.validate().unwrap_err().kind(),
            &nera::VirValidationErrorKind::InvalidAuxiliarySpecification,
            "mutation {mutation}"
        );
    }
}

#[test]
fn helpers_have_no_runtime_values_instructions_or_abi() {
    let with = frontend_checks::accepted("with.nera", NODE);
    let without = NODE
        .replace(
            "lemma expose(p:ptr<Node>) {\n    requires Stored(p);\n    ensures Ready(p);\n}\n",
            "",
        )
        .replace(" using expose(node)", "");
    let without = frontend_checks::accepted("without.nera", &without);
    let a = &with.vir().unwrap().as_unit().runtime;
    let b = &without.vir().unwrap().as_unit().runtime;
    assert_eq!(a.abis, b.abis);
    assert_eq!(
        with.vir().unwrap().as_unit().memory,
        without.vir().unwrap().as_unit().memory
    );
    assert_eq!(a.functions.len(), b.functions.len());
    for (a, b) in a.functions.iter().zip(&b.functions) {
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
    assert_eq!(
        nera::interpret(without.vir().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [nera::VirRuntimeValue::U64(42)]
    );
}

#[test]
fn empty_segment_candidate_checks_current_endpoints_and_grants_no_node_access() {
    const EMPTY: &str = include_str!("../spec/cases/verify/auxiliary-empty.nera");
    let nonempty=EMPTY.replace("let end=&raw mut *node;", "let end=null<Node>(); node.value=42; node.next=end; fold Segment(end,end);")
        .replace("Segment(node,node)","Segment(node,end)")
        .replace("finish Segment(node,end);\n    free(node);", "free(node); unfold Segment(end,end); finish Segment(end,end); finish Segment(node,end);");
    let output = frontend_checks::accepted("nonempty-helper.nera", &nonempty);
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(!report.is_memory_checked_core0());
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
                        nera::ResourceObligationKind::PredicateInterfaceValid { .. }
                    )))
    );
    let no_access = EMPTY.replace(
        "{ return node; }",
        "{ let value=node.value; assert value == value; return node; }",
    );
    let output = frontend_checks::accepted("empty-has-no-access.nera", &no_access);
    assert!(
        !nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default()
        )
        .unwrap()
        .is_memory_checked_core0()
    );
    rejected(
        &EMPTY.replace("requires p == e;", "requires true;"),
        "auxiliary",
    );
}

#[test]
fn helpers_stay_private_across_modules_and_public_calls_keep_the_checked_body() {
    use nera::session::CompilerSession;
    use nera::source::{SourceDatabase, SourceInput};
    let lib = "module lib; lemma equal(x:u64,y:u64) {requires x == y; ensures y == x;} pub fn same(x:u64,y:u64)->u64 requires y == x using equal(x,y); {return x;}";
    for import in ["use lib::same;", "use lib::same; use lib::equal;"] {
        let app = format!("module app; {import} fn main()->u64 {{return same(42,42);}}");
        let sources = SourceDatabase::new(vec![
            SourceInput::new("app", nera::SourceFile::from_text("app.nera", &app)),
            SourceInput::new("lib", nera::SourceFile::from_text("lib.nera", lib)),
        ])
        .unwrap();
        let session = CompilerSession::modules(sources, Default::default(), "app::main").unwrap();
        let analysis = session.analyze("app").unwrap();
        if import.contains("lib::equal") {
            assert_ne!(
                analysis.frontend().status(),
                nera::FrontendStatus::AcceptedProposal
            );
            assert!(format!("{:?}", analysis.frontend().issues()).contains("private declaration"));
        } else {
            assert!(session.verify("app").unwrap().is_checked());
        }
    }
}

#[test]
fn helper_limits_and_runtime_proof_entries_fail_closed() {
    let source = "fn main()->u64 {return 42;}".to_owned()
        + &(0..129)
            .map(|i| format!("lemma h{i}() {{requires true; ensures true;}}"))
            .collect::<String>();
    rejected(&source, "auxiliary declaration budget");
    rejected("fn main()->u64 {prove true; return 42;}", "not supported");
    rejected(
        "lemma h() {requires true; ensures true; return;} fn main()->u64 {return 42;}",
        "proof bodies",
    );
}

#[test]
fn helper_fixtures_pass_the_public_verification_cli() {
    for case in [
        "auxiliary-pure",
        "auxiliary-node",
        "auxiliary-empty",
        "auxiliary-concat",
        "auxiliary-concat-apply",
        "auxiliary-concat-call",
        "auxiliary-loop",
        "auxiliary-split-apply",
        "auxiliary-split-return",
        "auxiliary-split",
    ] {
        let result = std::process::Command::new(env!("CARGO_BIN_EXE_nera"))
            .args(["verify", &format!("spec/cases/verify/{case}.nera")])
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert!(String::from_utf8_lossy(&result.stdout).contains("Checked"));
    }
}

const CALL: &str = include_str!("../spec/cases/verify/auxiliary-concat-call.nera");
const LOOP: &str = include_str!("../spec/cases/verify/auxiliary-loop.nera");

#[test]
fn separated_call_preserves_both_packages_and_rechecks_each_actual_cut() {
    frontend_checks::checked("two-packages", CALL, 42);
    let repeated = CALL.replace(
        "let returned=keep(first,cut,end);",
        "let next=keep(first,cut,end); let returned=keep(next,cut,end);",
    );
    frontend_checks::checked("two-calls", &repeated, 42);
    for wrong in [
        CALL.replace("keep(first,cut,end)", "keep(first,end,end)"),
        repeated.replace("keep(next,cut,end)", "keep(next,end,end)"),
        CALL.replacen("fold Path(second,end);", "", 1).replace(
            "unfold Path(returned,second);",
            "fold Path(second,end); unfold Path(returned,second);",
        ),
    ] {
        let output = frontend_checks::accepted("wrong-cut", &wrong);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .any(
                    |f| f.cfg().obligations().iter().any(|o| o.obligation().status()
                        == nera::ObligationStatus::Unknown
                        && o.obligation().failure()
                            == Some(nera::ResourceFailure::Predicate(
                                nera::verifier::PredicateError::MissingHolder
                            ))
                        && matches!(
                            o.obligation().kind(),
                            nera::ResourceObligationKind::PredicateInterfaceValid {
                                ensures: false,
                                ..
                            }
                        ))
                )
        );
    }
}

#[test]
fn concatenation_audit_binds_actual_inputs_cut_and_work_to_the_call() {
    use nera::verifier::{relation::audit::RelationReplayCache, summary::audit::SummaryAudit};
    let output = frontend_checks::accepted("call-audit", CALL);
    let unit = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&unit, Default::default()).unwrap();
    let mut audit = SummaryAudit::from_report(&report);
    let cache = RelationReplayCache::new(&unit, Default::default()).unwrap();
    assert!(cache.accepts_summary_audit(&audit));
    let w = audit
        .functions
        .iter_mut()
        .flat_map(|f| &mut f.summary.call_uses)
        .find_map(|c| c.observation.concatenation.as_mut())
        .unwrap();
    assert_ne!(w.inputs[0], w.inputs[1]);
    assert_ne!(w.whole, w.boundary);
    assert_eq!(w.arguments.len(), 3);
    assert!(w.work > 0);
    w.inputs.swap(0, 1);
    assert!(!cache.accepts_summary_audit(&audit));
}

#[test]
fn loop_helper_premises_are_checked_at_entry_and_on_the_back_edge() {
    frontend_checks::checked("loop", LOOP, 42);
    let source = LOOP
        .replace("ensures b == a", "ensures true")
        .replace("invariant j==i", "invariant true");
    for (bad, edge) in [
        (source.replace("mut j=0", "mut j=1"), false),
        (source.replace("j=i;", "j=0;"), true),
    ] {
        let output = frontend_checks::accepted("wrong-loop", &bad);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(report.functions().values().any(|f| f.cfg().obligations().iter().any(|o| !o.obligation().is_proven() && matches!(o.obligation().kind(), nera::ResourceObligationKind::LoopInvariantEstablished {back_edge, ..} if back_edge == edge))));
    }
}

#[test]
fn anonymous_selection_is_unique_bounded_and_never_overrides_an_explicit_name() {
    for source in [
        CALL.replace("using join(", "using ("),
        LOOP.replace("using reverse(", "using ("),
        NODE.replace("using expose(", "using ("),
        include_str!("../spec/cases/verify/auxiliary-concat-apply.nera")
            .replace("using concatenate(", "using ("),
        include_str!("../spec/cases/verify/auxiliary-split-apply.nera")
            .replace("using split_at(", "using ("),
    ] {
        frontend_checks::checked("anonymous", &source, 42);
    }
    let ambiguous =
        format!("{LOOP}\nlemma other(a:u64,b:u64) {{ requires a == b; ensures b == a; }}");
    frontend_checks::checked("explicit", &ambiguous, 42);
    rejected(&ambiguous.replace("using reverse(", "using ("), "ambiguous");
    rejected(
        &LOOP.replace("using reverse(", "using absent("),
        "helper candidate",
    );
    let mut over = LOOP.replace("using reverse(", "using (");
    for i in 0..nera::predicate_logic::auxiliary::MAX_MATCHES {
        over.push_str(&format!(
            "\nlemma h{i}(a:u64,b:u64) {{ requires a == b; ensures true; }}"
        ));
    }
    rejected(&over, "candidate budget");
}

#[test]
fn changed_loop_and_call_evidence_cannot_be_replayed_in_other_slots() {
    for source in [CALL, LOOP] {
        let output = frontend_checks::accepted("replay", source);
        for fault in 0..3 {
            let mut unit = output.vir().unwrap().as_unit().clone();
            let app = &mut unit.specs.helper_applications[0];
            match fault {
                0 => app.parameters.swap(0, 1),
                1 => app.target = nera::predicate_logic::auxiliary::Target::Clause(0),
                _ => app.parameters[0] = u32::MAX,
            }
            assert_eq!(
                unit.validate().unwrap_err().kind(),
                &nera::VirValidationErrorKind::InvalidAuxiliarySpecification
            );
        }
    }
}

#[test]
fn pure_candidate_premises_are_checked_even_for_a_trivial_conclusion() {
    let source = "lemma discard(x:u64,y:u64) {requires x == y; ensures true;}
        fn main()->u64 {return same(42,42);}
        fn same(x:u64,y:u64)->u64 requires true using discard(x,y); {return x;}";
    frontend_checks::checked("pure-premise.nera", source, 42);
    let wrong = source.replace("same(42,42)", "same(42,43)");
    let output = frontend_checks::accepted("wrong-pure-premise.nera", &wrong);
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .any(|f| f.cfg().obligations().iter().any(|o| {
                !o.obligation().is_proven()
                    && matches!(
                        o.obligation().kind(),
                        nera::ResourceObligationKind::CallContractPrecondition { .. }
                    )
            }))
    );
    rejected(&PURE.replace("y:u64", "y:usize"), "auxiliary");
}

#[test]
fn finite_helpers_cannot_duplicate_or_discard_resource_footprints() {
    rejected(
        &NODE.replace("ensures Ready(p);", "ensures true;"),
        "auxiliary",
    );
    let duplicated = NODE.replace(
        "predicate Ready(p:ptr<Node>) { owns(p); initialized(p.value,0usize..1usize); }",
        "predicate Ready(p:ptr<Node>,q:ptr<Node>) { owns(p); owns(q); initialized(p.value,0usize..1usize); initialized(q.value,0usize..1usize); }",
    ).replace("ensures Ready(p);", "ensures Ready(p,p);");
    rejected(&duplicated, "auxiliary");
    let same_resource = NODE.replace("return answer;", "return answer + read(node);");
    let output = nera::analyze(&nera::SourceFile::from_text(
        "duplicate-use.nera",
        &same_resource,
    ));
    if let Some(vir) = output.vir() {
        assert!(
            !nera::verify_program(&vir.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
    } else {
        assert_ne!(output.status(), nera::FrontendStatus::AcceptedProposal);
    }
}
