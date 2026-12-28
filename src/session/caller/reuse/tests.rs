//! Exercise individual invalidation reasons without constructing a forged
//! authorization. Only the old, descriptive side of the comparison is varied.
use super::*;
use crate::{BorrowAccess, HirTrustPolicyKind, InterfaceBinder, SourceFile, source::SourceInput};

fn provider() -> VerifiedProvider {
    let text = include_str!("../../../../spec/cases/modules/arena/arena.nera");
    let source = SourceInput::new("arena", SourceFile::from_text("arena.nera", text));
    CompilerSession::new(
        SourceDatabase::new(vec![source]).unwrap(),
        Default::default(),
    )
    .unwrap()
    .verify_provider("arena")
    .unwrap()
}

#[test]
fn each_visible_effect_and_exit_is_checked_even_for_identical_declarations() {
    use Incompatibility as I;
    let p = provider();
    let new = p.root();
    for reason in [I::Read, I::Write, I::Free, I::Exit] {
        let mut old = ImportAssumption {
            relations: new.relations().clone(),
            computations: new.computations().clone(),
            summary: new.summary().clone(),
            effects: new.effects().clone(),
            exits: new.exits.clone(),
        };
        let key = old
            .effects
            .iter()
            .find_map(|(key, e)| match reason {
                I::Read if !e.may_read.is_empty() => Some(key),
                I::Write if !e.may_write.is_empty() => Some(key),
                I::Free if !e.may_free.is_empty() => Some(key),
                I::Exit if old.exits.contains_key(key) => Some(key),
                _ => None,
            })
            .unwrap()
            .clone();
        let effect = old.effects.get_mut(&key).unwrap();
        match reason {
            I::Read => effect.may_read.clear(),
            I::Write => effect.may_write.clear(),
            I::Free => effect.may_free.clear(),
            I::Exit => {
                old.exits.remove(&key);
            }
            _ => unreachable!(),
        }
        assert_eq!(
            compare("arena", &old, new),
            Err(ReuseError::Incompatible {
                module: "arena".into(),
                function: Some(Box::new(key)),
                reason
            })
        );
    }
}

#[test]
fn loan_predicate_trust_and_frame_are_not_pure_clause_refinements() {
    use Incompatibility as I;
    let p = provider();
    let new = p
        .root()
        .summary()
        .contracts()
        .functions
        .values()
        .find(|c| c.sealed_slice.is_some())
        .unwrap();
    for (index, reason) in [
        I::Borrow,
        I::Borrow,
        I::Borrow,
        I::Predicate,
        I::Predicate,
        I::Trust,
        I::Frame,
        I::Requires,
    ]
    .into_iter()
    .enumerate()
    {
        let mut before = new.clone();
        match index {
            0 => before.sealed_slice = None,
            1 => before.sealed_slice.as_mut().unwrap().restore_parameter = 1,
            2 => before.sealed_slice.as_mut().unwrap().access = BorrowAccess::Shared,
            3 => {
                before.predicates.pop();
            }
            4 => before.predicates[0].resources[0] = InterfaceBinder::Result,
            5 => before.entry_trust.push((
                HirTrustPolicyKind::EntryPointAssumption,
                before.requires[0].clone(),
            )),
            6 => before.writes = Some(Vec::new()),
            _ => {
                let term = before.requires[0]
                    .terms
                    .iter_mut()
                    .find(|(_, t)| matches!(t, Term::Observe(_)))
                    .unwrap();
                term.1 = Term::Observe(Observation::Value(InterfaceBinder::Parameter(0)));
            }
        }
        assert_eq!(refines(&before, new), Err(reason));
        assert_eq!(refines(new, &before), Err(reason));
    }
    let mut prior = new.clone();
    prior.ensures.remove(0);
    assert_eq!(
        refines(&prior, new),
        Err(I::Ensures),
        "a private observation cannot be silently discarded"
    );
}
