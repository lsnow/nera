use super::{CompilerSession, db};
use Action::*;
use nera::{
    VirFieldId, VirFunctionId, VirRuntimeValue, VirValueId, interpret,
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::VerificationPreview,
    verifier::{
        PredicateBinding,
        proof::{self, Input, linear::*},
    },
};
#[path = "linear/indices.rs"]
mod indices;
#[path = "linear/rejections.rs"]
mod rejections;

const SOURCE: &str = include_str!("../support/linear-claim.nera");
const F: VirFunctionId = VirFunctionId::new(1);
const A: Place = Place(10);
const B: Place = Place(11);
const T: Place = Place(12);
const U: Place = Place(13);
const V: Place = Place(14);
type Script = Vec<(Action, Rule)>;
fn preview(s: &str) -> VerificationPreview {
    let v = CompilerSession::new(db(&[("input", s)]), Default::default())
        .unwrap()
        .verify("input")
        .unwrap();
    assert!(v.is_checked(), "{:?}", v.frontend_issues());
    v
}
fn binding(pointer: u32) -> PredicateBinding {
    PredicateBinding {
        pointer: VirValueId::new(pointer),
        permission: VirValueId::new(pointer + 1),
    }
}
fn pack(pointer: u32, into: Place) -> (Action, Rule) {
    let b = binding(pointer);
    (
        Pack {
            allocation: b.pointer,
            into,
        },
        Rule::Seal(b),
    )
}
fn auth(instance: usize, revision: usize) -> Authority {
    Authority { instance, revision }
}
fn held(instance: usize, issued: usize, bound: usize) -> Held {
    Held {
        ticket: Ticket {
            instance,
            index: 0,
            issued,
        },
        bound,
    }
}
fn insert(manager: Place, open: Authority, into: Place) -> (Action, Rule) {
    (
        Issue {
            manager,
            index: 0,
            into,
        },
        Rule::Insert { open, keep: vec![] },
    )
}
fn remove(manager: Place, open: Authority, from: Place, take: Held) -> (Action, Rule) {
    (
        Recall {
            manager,
            index: 0,
            from,
        },
        Rule::Remove {
            open,
            take,
            keep: vec![],
        },
    )
}
fn extract(manager: Place, open: Authority) -> (Action, Rule) {
    (Unpack { manager }, Rule::Extract(open))
}
fn free(pointer: u32) -> (Action, Rule) {
    (Free, Rule::Release(binding(pointer)))
}
fn end() -> (Action, Rule) {
    (Control, Rule::Control)
}
fn script() -> Script {
    vec![
        pack(2, A),
        pack(10, B),
        insert(A, auth(0, 0), T),
        (Pass { from: T, to: U }, Rule::Move(held(0, 2, 2))),
        insert(B, auth(1, 1), V),
        end(),
        // Arm 0: consume, then reuse the SAME place for a fresh issue.
        remove(A, auth(0, 2), U, held(0, 2, 3)),
        insert(A, auth(0, 6), U),
        remove(A, auth(0, 7), U, held(0, 7, 7)),
        remove(B, auth(1, 4), V, held(1, 4, 4)),
        extract(A, auth(0, 8)),
        free(21),
        extract(B, auth(1, 9)),
        free(24),
        end(),
        // Arm 1 starts from the fork, not arm 0's exit.
        remove(B, auth(1, 4), V, held(1, 4, 4)),
        remove(A, auth(0, 2), U, held(0, 2, 3)),
        extract(B, auth(1, 15)),
        free(31),
        extract(A, auth(0, 16)),
        free(28),
        end(),
    ]
}
fn slot(field: u32, empty: u64, full: u64) -> Slot {
    Slot {
        field: VirFieldId::new(field),
        empty,
        full,
    }
}
fn declare(s: &[(Action, Rule)]) -> Spec {
    Spec {
        slots: vec![slot(1, 0, 1)],
        script: s.iter().map(|p| p.0).collect(),
    }
}
fn candidate(g: &Goal, s: Script) -> Derivation {
    assert_eq!(g.objectives().len(), s.len());
    let mut fork = None;
    g.candidate(
        g.objectives()
            .iter()
            .copied()
            .zip(s)
            .enumerate()
            .map(|(i, (objective, (action, rule)))| {
                assert_eq!(objective.action, action);
                let input = if i == 0 {
                    Input::Entry
                } else if let Some(incoming) = objective.site.incoming
                    && objective.site.location.block()
                        != g.objectives()[i - 1].site.location.block()
                {
                    Input::Arm {
                        step: fork.unwrap(),
                        arm: incoming.arm,
                    }
                } else {
                    Input::After(i - 1)
                };
                if objective.site.phase == proof::Phase::Control {
                    fork = Some(i)
                }
                Step {
                    objective,
                    input,
                    rule,
                }
            })
            .collect(),
    )
}
fn build(v: &VerificationPreview, s: Script) -> (Spec, Derivation) {
    let spec = declare(&s);
    let g = goal(v, F, &spec, &mut LogicBudget::default()).unwrap();
    (spec, candidate(&g, s))
}
fn run(v: &VerificationPreview, s: &Spec, d: &Derivation) -> Result<Judgment, Failure> {
    check(v, F, s, d, &mut LogicBudget::default())
}
#[test]
fn erased_places_move_once_and_each_real_arm_releases_both_originals() {
    let v = preview(SOURCE);
    let (spec, mut d) = build(&v, script());
    let j = run(&v, &spec, &d).unwrap();
    assert_eq!(j.logic_steps(), 906);
    assert_eq!((j.steps().len(), j.exits()), (22, 2));
    assert_eq!(j.steps()[15].input, Input::Arm { step: 5, arm: 1 });
    assert_eq!(j.steps()[8].rule, script()[8].1);
    assert!(proof::goal(&v, F, &mut LogicBudget::default()).is_err());
    limits(&v, &spec, &d, &j);
    d.proof.steps.clear();
    assert_eq!(j.steps().len(), 22);
    for x in [
        &v,
        &preview(&SOURCE.replace("handle(true)", "handle(false)")),
    ] {
        let (s, d) = build(x, script());
        run(x, &s, &d).unwrap();
        assert_eq!(
            interpret(x.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}
fn limits(v: &VerificationPreview, spec: &Spec, d: &Derivation, j: &Judgment) {
    for n in [j.logic_steps(), j.logic_steps() - 1] {
        let mut b = LogicBudget::default();
        b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
        assert_eq!(
            check(v, F, spec, d, &mut b),
            if n == j.logic_steps() {
                Ok(j.clone())
            } else {
                Err(Failure::Budget)
            }
        );
    }
}
