//! No new authorization path: mutate only the proposed erased action table,
//! run normal unit checking, and keep the source preview as a negative control.
use super::transitions::id;
use super::*;
use VirInstruction as I;
use VirLocation as Site;
use VirPredicateActionKind as Action;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{
        VerificationPreview as Preview,
        costs::measure,
        restoration::{Error as E, Reason as R, Trial, verify},
        verify_source, verify_unit,
    },
    verifier::{
        PredicateError,
        resource_steps::{Rule, propose, replay},
        summary::SummaryState,
    },
};
const EXPLICIT: &str = include_str!("../support/restoration.nera");
const LOOP: &str = include_str!("../../spec/cases/verify/predicate-loop-write.nera");
const STEP: &str = include_str!("../../spec/cases/verify/predicate-loop-call.nera");
const RESET: &str = "unfold Live(p);\n    p.cursor=0usize;\n    fold Live(p);";
fn source(text: &str) -> Preview {
    verify_source(
        &SourceFile::from_text("example.nera", text),
        Default::default(),
    )
}
fn bump(body: &str) -> Preview {
    let lib = BUMP.replace(RESET, body);
    CompilerSession::modules(
        db(&[("bump", &lib), ("app", ARENA)]),
        Default::default(),
        "app::main",
    )
    .unwrap()
    .verify("app")
    .unwrap()
}
fn omit(text: &str, name: &str) -> String {
    let pos = text.find(&format!("fn {name}(")).unwrap();
    format!(
        "{}{}",
        &text[..pos],
        text[pos..]
            .replace("unfold Ready(p);", "")
            .replace("fold Ready(p);", "")
    )
}
fn variant(body: &str) -> String {
    format!(
        "{} {body} return; }}",
        EXPLICIT.split_once("    if stop").unwrap().0
    )
}
fn trial(v: &Preview, name: &str) -> Trial {
    assert!(v.validated_unit().is_some(), "{:?}", v.frontend_issues());
    let f = id(v, name);
    let (t, cost) = measure(|| verify(v, f, &mut LogicBudget::default()).unwrap());
    assert_eq!(cost.programs, 1);
    assert_eq!(t.preview.config(), v.config());
    assert!(t.preview.source_input().is_none());
    let mut copy = t
        .preview
        .validated_unit()
        .unwrap_or_else(|| panic!("{:?}", t.preview.failure()))
        .as_unit()
        .clone();
    let original = v.validated_unit().unwrap().as_unit();
    let base = original.specs.predicate_actions().len();
    for (i, ins) in t.insertions.iter().enumerate() {
        let a = &copy.specs.predicate_actions()[base + i];
        assert_eq!(
            (a.id, a.location, a.location.function()),
            (ins.action, ins.location, f)
        );
        assert_eq!(
            a.origin,
            original.source_map.origin_at(ins.consumer).unwrap().id
        );
        assert!(matches!(
            a.kind,
            Action::Fold { .. } | Action::Unfold { .. }
        ));
    }
    copy.specs.predicate_actions_mut().truncate(base);
    assert_eq!(&copy, original);
    eprintln!(
        "{name} {:?} -> {:?}, {} actions, {} proposal steps",
        v.outcome(),
        t.preview.outcome(),
        t.insertions.len(),
        t.logic_steps
    );
    t
}
fn run(v: &Preview, name: &str, answer: u64) {
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.failure(),
        v.diagnostics().and_then(|d| d.first())
    );
    let pf = &v.verification().unwrap().functions()[&id(v, name)];
    assert!(pf.is_verified() && pf.summary().audit_complete);
    assert_eq!(pf.summary().state, SummaryState::Closed);
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(answer)]
    );
}
fn rejected_fold(t: &Trial, reason: R) {
    assert!(!t.preview.is_checked());
    let u = t.preview.validated_unit().unwrap().as_unit();
    let failed = t.preview.diagnostics().unwrap().iter().any(|d| {
        let DiagnosticCheck::Resource(o) = d.check() else {
            return false;
        };
        let ResourceObligationKind::PredicateActionValid { action } = o.kind() else {
            return false;
        };
        t.insertions.iter().any(|ins| {
            ins.reason == reason
                && ins.action == action
                && matches!(
                    u.specs.predicate_actions()[action as usize].kind,
                    Action::Fold { .. }
                )
                && d.source_span() == u.source_map.source_span(ins.consumer).unwrap().span
                && d.status() == ObligationStatus::Unknown
                && o.failure()
                    == Some(ResourceFailure::Predicate(
                        PredicateError::UnprovedRepresentation,
                    ))
        })
    });
    assert!(
        failed,
        "expected failed fold at {reason:?}: {:?}",
        t.insertions
    );
}

#[test]
fn reset_opens_only_for_the_write_and_both_steps_survive_real_replay() {
    let name = "bump::reset";
    let explicit = bump(RESET);
    let bare = bump("p.cursor=0usize;");
    assert!(!bare.is_checked());
    let t = trial(&bare, name);
    run(&explicit, name, 49);
    run(&t.preview, name, 49);
    let f = id(&bare, name);
    let [opening, closing] = t.insertions.as_slice() else {
        panic!()
    };
    assert_eq!((opening.reason, closing.reason), (R::Access, R::Return));
    assert!(matches!(
        opening.location,
        Site::Instruction { ordinal: 1, .. }
    ));
    assert!(matches!(
        closing.location,
        Site::Instruction { ordinal: 2, .. }
    ));
    assert_eq!(opening.consumer, closing.location);
    let steps = |v: &Preview| {
        let plan = propose(v, f, &mut LogicBudget::default()).unwrap();
        let r = replay(v, f, &plan, &mut LogicBudget::default()).unwrap();
        assert_eq!((r.worlds, r.instructions, r.steps), (1, 3, 4));
        plan.steps
    };
    let old = steps(&explicit);
    let new = steps(&t.preview);
    assert!(matches!(old[0].site.location, Site::BlockEntry { .. }));
    assert_eq!(new[0].site.location, opening.location);
    assert_eq!(new[1].site, new[2].site);
    for i in [0, 2] {
        let Rule::Predicate {
            predicate, kind, ..
        } = &old[i].rule
        else {
            panic!()
        };
        let Rule::Predicate {
            predicate: got,
            kind: actual,
            ..
        } = &new[i].rule
        else {
            panic!()
        };
        assert_eq!((predicate, kind), (got, actual));
    }
    for i in [1, 3] {
        assert_eq!(old[i], new[i]);
    }
    let mut bad = t.preview.validated_unit().unwrap().as_unit().clone();
    bad.specs
        .predicate_actions_mut()
        .last_mut()
        .unwrap()
        .location = opening.location;
    let premature = verify_unit(bad, bare.config());
    let write = bare
        .validated_unit()
        .unwrap()
        .as_unit()
        .source_map
        .source_span(opening.consumer)
        .unwrap()
        .span;
    assert!(premature.diagnostics().unwrap().iter().any(|d| {
        let DiagnosticCheck::Resource(o) = d.check() else {
            return false;
        };
        d.status() == ObligationStatus::Refuted
            && d.source_span() == write
            && matches!(o.kind(), ResourceObligationKind::PermissionAvailable { .. })
    }));
    let mut bad = t.preview.validated_unit().unwrap().as_unit().clone();
    let Action::Fold { bindings, .. } =
        &mut bad.specs.predicate_actions_mut().last_mut().unwrap().kind
    else {
        panic!()
    };
    bindings[0].permission = bindings[0].pointer;
    assert!(verify_unit(bad, bare.config()).validated_unit().is_none());
    assert!(!bare.is_checked());
    rejected_fold(&trial(&bump("p.cursor=9usize;"), name), R::Return);
    // 1 is representable. A successful fold still cannot prove cursor == 0.
    let wrong = trial(&bump("p.cursor=1usize;"), name);
    assert!(!wrong.preview.is_checked());
    let diagnostics = wrong.preview.diagnostics().unwrap();
    assert!(
        diagnostics
            .iter()
            .any(|d| matches!(d.check(), DiagnosticCheck::Postcondition(_)))
    );
    let close = wrong.insertions[1].action;
    let reset = id(&wrong.preview, name);
    let cfg = wrong.preview.verification().unwrap().functions()[&reset].cfg();
    assert!(cfg.obligations().iter().any(|obligation| {
        let o = obligation.obligation();
        o.status() == ObligationStatus::Proven
            && o.kind() == ResourceObligationKind::PredicateActionValid { action: close }
    }));
}

#[test]
fn independent_exit_debts_and_a_closed_call_do_not_force_a_lexical_scope() {
    for (args, answer) in [("true,false", 24), ("false,true", 33), ("false,false", 42)] {
        let text = EXPLICIT.replace("false,false", args);
        run(&source(&text), "revise", answer);
        let bare = source(&omit(&text, "revise"));
        assert!(!bare.is_checked());
        let t = trial(&bare, "revise");
        run(&t.preview, "revise", answer);
        let v = &t.preview;
        let f = id(v, "revise");
        let pf = &v.verification().unwrap().functions()[&f];
        assert_eq!(pf.cfg().returns().len(), 3);
        assert_eq!(t.insertions.len(), 5);
        for (reason, n) in [(R::Access, 2), (R::Call, 1), (R::Return, 2)] {
            assert_eq!(
                t.insertions.iter().filter(|i| i.reason == reason).count(),
                n
            );
        }
        let call = t.insertions.iter().find(|i| i.reason == R::Call).unwrap();
        let Site::Instruction { block, ordinal, .. } = call.location else {
            panic!()
        };
        let b = v
            .validated_unit()
            .unwrap()
            .runtime()
            .functions
            .iter()
            .find(|x| x.id == f)
            .unwrap()
            .blocks
            .iter()
            .find(|x| x.id == block)
            .unwrap();
        let ops = &b.instructions[ordinal as usize..];
        assert!(matches!(ops[0].instruction, I::Store { .. }));
        assert!(matches!(
            ops[1].instruction,
            I::LoanReborrowAuthority { .. }
        ));
        assert!(matches!(ops[2].instruction, I::Call { .. }));
        assert!(matches!(ops[3].instruction, I::LoanEndAuthority { .. }));
        assert_eq!(
            call.consumer,
            Site::Instruction {
                function: f,
                block,
                ordinal: ordinal + 2
            }
        );
    }
    // main takes neither early exit. The other paths must still be checked.
    for (body, reason) in [
        ("p.value=99; if early { return; } p.value=42;", R::Return),
        ("p.value=99; inspect(&mut *p); p.value=42;", R::Call),
    ] {
        rejected_fold(&trial(&source(&variant(body)), "revise"), reason);
    }
}

#[test]
fn mixed_joins_follow_the_next_demand_and_untouched_paths_stay_closed() {
    for (body, answer, expected, join_opens) in [
        ("if stop {return;}", 24, 0, None),
        ("if stop {p.value=99;} p.value=42;", 42, 3, Some(true)),
        (
            "if stop {p.value=22;} inspect(&mut *p);",
            24,
            2,
            Some(false),
        ),
        (
            "if stop {p.value=99;} else {p.value=100;} p.value=42;",
            42,
            3,
            None,
        ),
        ("p.value=99; let unused=true; p.value=42;", 42, 2, None),
    ] {
        let t = trial(&source(&variant(body)), "revise");
        run(&t.preview, "revise", answer);
        assert_eq!(t.insertions.len(), expected);
        let actions = t
            .preview
            .validated_unit()
            .unwrap()
            .as_unit()
            .specs
            .predicate_actions();
        assert_eq!(
            t.insertions
                .iter()
                .find(|a| a.reason == R::Join)
                .map(|a| matches!(actions[a.action as usize].kind, Action::Unfold { .. })),
            join_opens
        );
    }
}

#[test]
fn every_iteration_restores_the_predicate_and_the_real_owner_move_stays_explicit_in_vir() {
    for (text, name, reason) in [(LOOP, "update", R::BackEdge), (STEP, "step", R::Move)] {
        run(&source(text), name, 42);
        let input = source(&omit(text, name));
        let t = trial(&input, name);
        run(&t.preview, name, 42);
        assert_eq!(
            t.insertions.iter().map(|i| i.reason).collect::<Vec<_>>(),
            [R::Access, reason]
        );
        let update = id(&t.preview, "update");
        let cfg = t.preview.verification().unwrap().functions()[&update].cfg();
        assert!(cfg.closure_audited() && !cfg.loop_blocks().is_empty());
    }
    let body = "p.value=22; let mut i=0usize; while i<3usize { invariant i<=3usize; p.value=99; p.value=42; i=i+1usize; }";
    let t = trial(&source(&variant(body)), "revise");
    run(&t.preview, "revise", 42);
    assert_eq!(
        t.insertions.iter().map(|a| a.reason).collect::<Vec<_>>(),
        [R::Access, R::LoopEntry, R::Access, R::BackEdge]
    );
    let bad_entry = body.replace("p.value=22;", "p.value=99;");
    rejected_fold(
        &trial(&source(&variant(&bad_entry)), "revise"),
        R::LoopEntry,
    );
    let bad = body.replace("p.value=42;", "");
    rejected_fold(&trial(&source(&variant(&bad)), "revise"), R::BackEdge);
}

#[test]
fn continue_and_fallthrough_are_independent_restoration_points() {
    let body = "let mut i=0usize; while i<3usize {invariant i<=3usize; i=i+1usize; p.value=99; if stop { p.value=22; continue; } p.value=42; }";
    for (stop, answer) in [("false", 42), ("true", 22)] {
        let v = source(&variant(body).replace("false,false", &format!("{stop},false")));
        let t = trial(&v, "revise");
        run(&t.preview, "revise", answer);
        let f = id(&v, "revise");
        let expected = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .specs
            .loop_invariants()
            .iter()
            .find(|i| i.function == f)
            .unwrap()
            .boundary
            .as_ref()
            .unwrap()
            .back_edges
            .iter()
            .map(|e| Site::Terminator {
                function: f,
                block: e.source,
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(expected.len(), 2);
        assert_eq!(t.insertions.len(), 3);
        assert_eq!(
            t.insertions
                .iter()
                .filter(|a| a.reason == R::BackEdge)
                .map(|a| a.consumer)
                .collect::<std::collections::BTreeSet<_>>(),
            expected
        );
    }
    for skipped in ["p.value=22;", "p.value=42;"] {
        let t = trial(&source(&variant(&body.replace(skipped, ""))), "revise");
        rejected_fold(&t, R::BackEdge);
    }
}

#[test]
fn opening_does_not_preserve_invalidated_facts_or_grant_access_to_foreign_storage() {
    let invalid = variant("p.value=99; assert p.value<=42; p.value=42;");
    let t = trial(&source(&invalid), "revise");
    assert!(!t.preview.is_checked());
    let pos = invalid.find("assert p.value<=42;").unwrap();
    assert!(t.preview.diagnostics().unwrap().iter().any(|d| {
        let DiagnosticCheck::Resource(o) = d.check() else {
            return false;
        };
        d.status() == ObligationStatus::Refuted
            && d.source_span().start() == pos
            && matches!(o.kind(), ResourceObligationKind::CheckTrue { .. })
    }));
    let explicit = include_str!("../../spec/cases/verify/predicate-multi-borrow.nera");
    let pair = source(
        &explicit
            .replace("unfold Ready(left,right);\n    if", "if")
            .replace("fold Ready(left,right);\n    return;", "return;"),
    );
    assert!(matches!(
        verify(&pair, id(&pair, "bump"), &mut LogicBudget::default()),
        Err(E::Ambiguous)
    ));
    let valid = bump(RESET);
    assert!(matches!(
        verify(
            &valid,
            id(&valid, "app::extend"),
            &mut LogicBudget::default()
        ),
        Err(E::Foreign)
    ));
    assert!(matches!(
        verify(
            &valid,
            id(&valid, "bump::reset"),
            &mut LogicBudget::default()
        ),
        Err(E::Explicit)
    ));
}

#[test]
fn partial_hints_missing_interfaces_and_aliases_do_not_enable_repair() {
    let attempt = |v: &Preview| verify(v, id(v, "revise"), &mut LogicBudget::default()).map(|_| ());
    for text in [
        EXPLICIT.to_string(),
        variant("unfold Ready(p); p.value=42;"),
        variant("p.value=42; fold Ready(p);"),
    ] {
        assert_eq!(attempt(&source(&text)), Err(E::Explicit));
    }
    for clause in ["requires Ready(p);", "ensures Ready(p);"] {
        let text = variant("p.value=42;");
        let (a, b) = text.split_once("fn revise").unwrap();
        assert_eq!(
            attempt(&source(&format!("{a}fn revise{}", b.replace(clause, "")))),
            Err(E::Interface)
        );
    }
    let other = variant("p.value=42; inspect(&mut *p);").replace(
        "fn inspect(p:&mut Cell)\nrequires Ready(p);\nensures Ready(p);",
        "fn inspect(p:&mut Cell)",
    );
    assert!(matches!(attempt(&source(&other)), Err(E::Call(_))));
    let alias = source(&variant("let r=&mut *p; p.value=42; let n=r.value;"));
    assert!(!alias.is_checked());
    assert!(matches!(attempt(&alias), Err(E::Loan(_))));
}

#[test]
fn proposal_exhaustion_does_not_run_the_verifier_and_cfg_limits_are_never_increased() {
    let text = omit(EXPLICIT, "revise");
    let v = source(&text);
    let t = trial(&v, "revise");
    for n in [0, t.logic_steps - 1, t.logic_steps] {
        let mut budget = LogicBudget::default();
        budget.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
        let (out, cost) = measure(|| verify(&v, id(&v, "revise"), &mut budget));
        if n < t.logic_steps {
            assert!(matches!(out, Err(E::Budget)));
            assert_eq!(cost.programs, 0);
        } else {
            assert_eq!(cost.programs, 1);
            assert_eq!(out.unwrap().preview, t.preview);
        }
    }
    let limited = verify_source(
        &SourceFile::from_text("example.nera", text),
        CfgAnalysisConfig {
            max_block_visits: 1,
            ..Default::default()
        },
    );
    use nera::verification::PreviewOutcome;
    assert_eq!(limited.outcome(), PreviewOutcome::BudgetAborted);
    assert_eq!(
        trial(&limited, "revise").preview.outcome(),
        PreviewOutcome::BudgetAborted
    );
}
