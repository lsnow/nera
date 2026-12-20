//! Stage 8.7.4: repeated applications can share a runtime location, but not a proof.
use nera::{
    InductivePredicateActionKind as Kind, VirPredicateActionKind as Action,
    predicate_logic::auxiliary::{
        Proof,
        induction::{IhArgument, InductionRule},
    },
    verifier::{
        PredicateError,
        summary::{SummaryState, SummaryValidationError},
    },
    *,
};
const WINDOW: &str = include_str!("../../spec/cases/verify/node-window.nera");
fn window() -> ValidatedVirUnit {
    super::frontend_checks::accepted("window.nera", WINDOW)
        .vir()
        .unwrap()
        .clone()
}

#[test]
fn both_window_declarations_require_structural_descent_before_any_application() {
    let unit = window();
    let specs = &unit.as_unit().specs;
    assert_eq!(specs.helpers.len(), 2);
    for (i, (name, rule)) in [
        ("cut", InductionRule::Split),
        ("join_segments", InductionRule::Concatenate),
    ]
    .into_iter()
    .enumerate()
    {
        let mut raw = unit.as_unit().clone();
        let h = &mut raw.specs.helpers[i];
        assert_eq!(h.definition.name, format!("crate::{name}"));
        let Proof::Induction(proof) = &mut h.proof else {
            panic!()
        };
        assert_eq!(proof.rule, rule);
        assert_eq!(proof.step.substitution[0], IhArgument::ChildRoot);
        proof.step.substitution[0] = IhArgument::Parameter(0);
        assert_eq!(
            raw.validate().unwrap_err().kind(),
            &VirValidationErrorKind::InvalidAuxiliarySpecification
        );
    }
}

fn applications(unit: &VirUnit) -> Vec<u32> {
    let mut ids = Vec::new();
    for action in unit.specs.predicate_actions() {
        let Action::Inductive(request) = &action.kind else {
            panic!()
        };
        let (helper, rule) = match request.kind {
            Kind::Split { helper, .. } => (helper, InductionRule::Split),
            Kind::Concatenate { helper, .. } => (helper, InductionRule::Concatenate),
            _ => continue,
        };
        let decl = &unit.specs.helpers[helper as usize];
        let Proof::Induction(proof) = &decl.proof else {
            panic!()
        };
        assert_eq!(proof.rule, rule);
        let span = unit
            .source_map
            .source_span_for_origin(action.origin)
            .unwrap()
            .span;
        assert!(WINDOW[span.start()..span.end()].contains(&format!(
            "using {}(",
            decl.definition.name.strip_prefix("crate::").unwrap()
        )));
        assert_eq!(
            rule,
            if ids.len().is_multiple_of(2) {
                InductionRule::Split
            } else {
                InductionRule::Concatenate
            }
        );
        ids.push(action.id);
    }
    assert_eq!(ids.len(), 6);
    ids
}

#[test]
fn every_cut_and_join_rechecks_the_predecessor_and_depth_at_its_own_site() {
    let unit = window();
    let raw = unit.as_unit();
    let ids = applications(raw);
    let [main] = raw.runtime.functions.as_slice() else {
        panic!()
    };
    let config = CfgAnalysisConfig::default();
    let report = verify_program(&unit.resolve().unwrap(), config).unwrap();
    assert!(report.is_memory_checked_core0() && report.trust_report().entries().is_empty());
    let body = &report.functions()[&main.id];
    // Local verification does not imply a reusable closed summary.
    assert!(body.is_verified());
    body.summary()
        .validate_structure(&unit.resolve().unwrap(), main.id, config)
        .unwrap();
    let actions = raw.specs.predicate_actions();
    assert_eq!(actions.len(), 38);
    for action in actions {
        let mut checks = body.cfg().obligations().iter().filter(|c| {
            c.obligation().kind()
                == ResourceObligationKind::PredicateActionValid { action: action.id }
        });
        let c = checks.next().unwrap();
        assert!(checks.next().is_none() && c.obligation().is_proven());
        assert_eq!(c.finding().origin(), action.origin);
        assert_eq!(c.location(), action.location);
    }
    // A join followed immediately by a cut shares an instruction, not an origin.
    let join = &actions[ids[1] as usize];
    let cut = &actions[ids[2] as usize];
    assert_eq!(join.location, cut.location);
    assert_ne!(join.origin, cut.origin);
    for id in ids {
        for wrong_depth in [false, true] {
            let mut bad = raw.clone();
            let action = &mut bad.specs.predicate_actions_mut()[id as usize];
            let Action::Inductive(r) = &mut action.kind else {
                panic!()
            };
            let (arguments, steps) = match &mut r.kind {
                Kind::Split {
                    arguments, steps, ..
                }
                | Kind::Concatenate {
                    arguments, steps, ..
                } => (arguments, steps),
                _ => unreachable!(),
            };
            if wrong_depth {
                *steps += 1;
            } else {
                assert_ne!(arguments[4], arguments[3]);
                arguments[4] = arguments[3];
            }
            assert_eq!(raw.runtime, bad.runtime);
            let bad = bad
                .into_validated()
                .expect("typed request, false resource evidence");
            let resolved = bad.resolve().unwrap();
            assert_eq!(
                body.summary()
                    .validate_structure(&resolved, main.id, config),
                Err(SummaryValidationError::Binding)
            );
            let result = verify_program(&resolved, config).unwrap();
            assert!(
                !result.is_memory_checked_core0() && result.trust_report().entries().is_empty()
            );
            let failed = &result.functions()[&main.id];
            assert_ne!(failed.summary().state, SummaryState::Closed);
            let c = failed
                .cfg()
                .obligations()
                .iter()
                .find(|c| !c.obligation().is_proven())
                .unwrap();
            assert_eq!(c.obligation().status(), ObligationStatus::Unknown);
            assert_eq!(
                c.obligation().failure(),
                Some(ResourceFailure::Predicate(PredicateError::InvalidBinding))
            );
            assert_eq!(
                c.obligation().kind(),
                ResourceObligationKind::PredicateActionValid { action: id }
            );
            assert_eq!(c.finding().origin(), actions[id as usize].origin);
            assert_eq!(
                c.finding().source_position(),
                raw.source_map
                    .source_span_for_origin(actions[id as usize].origin)
                    .unwrap()
            );
            assert_eq!(c.location(), actions[id as usize].location);
            assert_eq!(
                interpret(resolved.runtime()).unwrap().values(),
                [VirRuntimeValue::U64(42)]
            );
        }
    }
}
