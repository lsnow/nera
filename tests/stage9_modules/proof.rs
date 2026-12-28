//! III.2: old plans, new candidates and the original linked implementation
//! are three different inputs. None of the observations authorize a call.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::costs::measure,
    verifier::{
        proof::{self, Claim, Failure as E, Input, Phase, Rule, Stage, WriteKind},
        resource_steps as r3,
    },
};
use transitions::{id, linked};

#[test]
fn grouped_repartition_is_not_a_sequence_of_independent_folds() {
    linked(
        (
            "splice",
            include_str!("../../spec/cases/modules/intrusive/splice.nera"),
        ),
        (
            "exchange",
            include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        "insert",
        SealedExit::PackageMerged,
        |v, _| {
            for name in ["splice::remove", "splice::insert"] {
                assert_eq!(
                    proof::goal(v, id(v, name), &mut LogicBudget::default()),
                    Err(E::Unsupported)
                );
            }
        },
    );
}

#[test]
fn reset_projects_the_actual_loan_write_fold_and_exit_without_reissuing() {
    linked(
        ("bump", BUMP),
        ("app", ARENA),
        "reset",
        SealedExit::LiveInput,
        |v, _| {
            let f = id(v, "bump::reset");
            let old = r3::propose(v, f, &mut LogicBudget::default()).unwrap();
            let g = proof::goal(v, f, &mut LogicBudget::default()).unwrap();
            let d = proof::project_r3(&g, &old, &mut LogicBudget::default()).unwrap();
            assert_eq!(d, proof::propose(&g, &mut LogicBudget::default()).unwrap());
            assert_eq!(g.versions(), CompilerVersions::CURRENT);
            let run = |candidate| proof::check(v, f, candidate, &mut LogicBudget::default());
            let (checked, work) = measure(|| run(&d).unwrap());
            assert_eq!(work.programs, 0);
            assert_eq!(
                (
                    checked.instructions(),
                    checked.exits(),
                    checked.terms().len()
                ),
                (3, 1, 4)
            );
            let [open, write, close, exit] = checked.steps() else {
                panic!()
            };
            assert_eq!(open.input, Input::Entry);
            assert_eq!(open.rule, Rule::Open);
            assert_eq!(close.rule, Rule::Close);
            assert_eq!(exit.rule, Rule::Return);
            assert_eq!(write.input, Input::After(0));
            assert_eq!(close.input, Input::After(1));
            assert_eq!(exit.input, Input::After(2));
            let site = write.conclusion.site;
            assert_eq!(site.location, close.conclusion.site.location);
            assert_eq!(site.instance, Some(2));
            assert_eq!(site.phase, Phase::Instruction);
            assert!(matches!(close.conclusion.site.phase, Phase::AfterAction(_)));
            assert_eq!(exit.conclusion.site.phase, Phase::Exit(0));
            assert!(checked.terms().iter().all(|t| t.site == site.before()));
            let Claim::Write(w) = &write.conclusion.claim else {
                panic!()
            };
            assert_eq!((w.kind, w.offset, w.word), (WriteKind::Write, 0, 0));
            let PermissionAuthority::Loan(loan) = w.permission.authority else {
                panic!()
            };
            assert_eq!(w.permission.free, FreeCapability::No);
            let Claim::Return { loans, .. } = &exit.conclusion.claim else {
                panic!()
            };
            assert_eq!(loans.iter().copied().collect::<Vec<_>>(), [loan]);
            let mut bad = d.clone();
            bad.steps.swap(1, 2);
            assert_eq!(
                run(&bad),
                Err(E::Site {
                    step: 1,
                    expected: site
                })
            );
            let mut bad = d.clone();
            let Claim::Write(w) = &mut bad.steps[1].conclusion.claim else {
                panic!()
            };
            w.permission.authority = PermissionAuthority::Owner;
            assert_eq!(run(&bad), Err(E::Conclusion(1)));
            let mut bad = d.clone();
            let Claim::Predicate { bindings, .. } = &mut bad.steps[2].conclusion.claim else {
                panic!()
            };
            bindings.clear();
            assert_eq!(run(&bad), Err(E::Conclusion(2)));
            let mut bad = d.clone();
            let Claim::Return { loans, .. } = &mut bad.steps[3].conclusion.claim else {
                panic!()
            };
            loans.clear();
            assert_eq!(run(&bad), Err(E::Conclusion(3)));
            for n in 0..old.steps.len() {
                let mut p = old.clone();
                p.steps.remove(n);
                assert_eq!(
                    proof::project_r3(&g, &p, &mut LogicBudget::default()),
                    Err(E::Projection(n))
                );
            }
            let mut bad = old.clone();
            let r3::Rule::Use { inputs, .. } = &mut bad.steps[1].rule else {
                panic!()
            };
            inputs[0].range = AbstractByteRange::Unknown;
            assert_eq!(
                proof::project_r3(&g, &bad, &mut LogicBudget::default()),
                Err(E::Projection(1))
            );
            let cost = checked.logic_steps();
            assert_eq!(cost, 48);
            for short in [0, 1] {
                let mut b = LogicBudget::default();
                b.charge(MAX_SUBSTITUTION_NODES - cost + short).unwrap();
                let result = proof::check(v, f, &d, &mut b);
                if short == 0 {
                    assert_eq!(result.as_ref(), Ok(&checked));
                } else {
                    assert_eq!(result, Err(E::Budget(Stage::Finish)));
                }
            }
            assert_eq!(run(&d), Ok(checked));
            assert_eq!(
                proof::goal(v, id(v, "bump::reserve"), &mut LogicBudget::default()),
                Err(E::Unsupported)
            );
        },
    );
}
