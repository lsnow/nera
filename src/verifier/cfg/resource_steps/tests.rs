use super::*;
use crate::{SourceFile, verification::verify_source};

const COMPOSE: &str = include_str!("../../../../spec/cases/verify/intrusive-compose.nera");
fn preview(text: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("program.nera", text),
        Default::default(),
    )
}

#[test]
fn the_checker_owns_the_tape_bounds_and_budget() {
    let v = preview(COMPOSE);
    let f = v.validated_unit().unwrap().runtime().entry;
    let mut b = LogicBudget::default();
    let capacity = b.remaining();
    let original = propose(&v, f, &mut b).unwrap();
    let report = replay(&v, f, &original, &mut LogicBudget::default()).unwrap();
    assert_eq!(report.steps, original.steps.len());
    assert_eq!(report.worlds, 1);
    let budget = |n| {
        let mut b = LogicBudget::default();
        b.charge(capacity - n).unwrap();
        b
    };
    assert_eq!(
        propose(&v, f, &mut budget(capacity - b.remaining() - 1)),
        Err(E::Budget)
    );
    assert_eq!(
        replay(&v, f, &original, &mut budget(report.logic_steps - 1)),
        Err(E::Budget)
    );
    assert_eq!(
        replay(&v, f, &original, &mut budget(report.logic_steps)),
        Ok(report)
    );
    let mut tape = original.clone();
    let last = tape.steps.pop().unwrap();
    assert_eq!(
        replay(&v, f, &tape, &mut LogicBudget::default()),
        Err(E::Missing(last.site))
    );
    tape.steps.extend([last.clone(), last.clone()]);
    assert_eq!(
        replay(&v, f, &tape, &mut LogicBudget::default()),
        Err(E::Unexpected(last.site))
    );
    let another = preview(&COMPOSE.replace("return 42;", "return 43;"));
    assert!(another.is_checked());
    assert_eq!(
        replay(&another, f, &original, &mut LogicBudget::default()),
        Err(E::Binding)
    );
    assert_eq!(
        replay(&v, f, &original, &mut LogicBudget::default()),
        Ok(report)
    );
}
