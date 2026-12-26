use super::*;
use crate::{
    SourceFile,
    session::{CompilerSession, VerifiedProvider},
    source::{SourceDatabase, SourceInput},
};

fn provider(name: &str, text: &str) -> VerifiedProvider {
    let input = SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text));
    CompilerSession::new(
        SourceDatabase::new(vec![input]).unwrap(),
        Default::default(),
    )
    .unwrap()
    .verify_provider(name)
    .unwrap()
}
fn fixture<'a>(
    p: &'a VerifiedProvider,
    name: &str,
) -> (&'a InterfaceFunction, &'a ObservedEffects, Exit) {
    let view = p.root();
    let f = view
        .summary()
        .module()
        .functions
        .iter()
        .find(|f| matches!(&f.identity,Key::Named{name:local,..} if local==name))
        .unwrap();
    (f, &view.effects()[&f.identity], view.exits[&f.identity])
}

#[test]
fn a_buffer_never_substitutes_for_a_receiver_a_record_argument_or_a_returned_owner() {
    let pool = provider(
        "pool",
        include_str!("../../../../spec/cases/modules/pool/pool.nera"),
    );
    let summary = pool.root().summary();
    for (name, bad) in [("get", Exit::InitializedInput), ("take", Exit::LiveInput)] {
        let (f, e, exit) = fixture(&pool, name);
        let run = |kind, eff: &ObservedEffects| {
            project(summary, f, kind, eff, &mut LogicBudget::default())
        };
        let ok = run(Some(exit), e).unwrap();
        assert_eq!(ok.inputs.len(), 1);
        assert!(matches!(ok.inputs[&0], Loan { .. }));
        for wrong in [
            None,
            Some(bad),
            Some(Exit::TreeReturned),
            Some(Exit::InputView),
        ] {
            assert!(matches!(run(wrong, e), Err(Failure::Projection(_))))
        }
        for target in [
            EffectTarget::ResultBuffer(1),
            EffectTarget::Parameter(8),
            EffectTarget::Fresh,
        ] {
            let mut forged = e.clone();
            forged.may_write.insert(target);
            assert!(matches!(
                run(Some(exit), &forged),
                Err(Failure::Projection(_))
            ));
        }
        let mut forged = e.clone();
        forged.may_free.insert(EffectTarget::Parameter(0));
        assert!(matches!(
            run(Some(exit), &forged),
            Err(Failure::Projection(_))
        ));
        if name == "take" {
            let mut forged = e.clone();
            assert!(forged.may_write.remove(&EffectTarget::ResultBuffer(0)));
            assert!(matches!(
                run(Some(exit), &forged),
                Err(Failure::Projection(_))
            ));
        }
    }
}

#[test]
fn each_original_input_and_destination_must_occur_once_even_for_identical_tree_roles() {
    let p = provider(
        "nursery",
        include_str!("../../../../spec/cases/modules/intrusive/nursery.nera"),
    );
    let (f, e, exit) = fixture(&p, "graft");
    let s = p.root().summary();
    let op = project(s, f, Some(exit), e, &mut LogicBudget::default()).unwrap();
    assert_eq!(op.inputs[&0], op.inputs[&1]);
    for wrong in [
        Exit::PackageMerged,
        Exit::TreePairCreated,
        Exit::SegmentInserted,
    ] {
        assert!(matches!(
            project(s, f, Some(wrong), e, &mut LogicBudget::default()),
            Err(Failure::Projection(_))
        ));
    }
    for i in 0..7 {
        let mut branch = op.branches[0].clone();
        let Deliver { inputs, outputs } = &mut branch.flows[0] else {
            panic!()
        };
        match i {
            0 => inputs[1] = 0,
            1 => {
                inputs.pop();
            }
            2 => outputs[1].root = Some(0),
            3 => outputs[1].slot = outputs[0].slot.clone(),
            4 => outputs[1].root = Some(2),
            5 => outputs.clear(),
            _ => branch.flows.push(Release(1)),
        }
        assert!(!conserved(&op, &branch, e), "mutation {i}");
    }
}
