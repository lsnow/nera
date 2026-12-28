use super::*;
use crate::{
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

fn fixture(
    lib: &str,
    text: &str,
    app: &str,
    source: &str,
    op: &str,
    check: impl FnOnce(&Imports, &InterfaceFunction, &ImportAssumption, &Operation),
) {
    let db = |name: &str, text: &str| {
        SourceDatabase::new(vec![SourceInput::new(
            name,
            SourceFile::from_text(format!("{name}.nera"), text),
        )])
        .unwrap()
    };
    let p = CompilerSession::new(db(lib, text), Default::default())
        .unwrap()
        .verify_provider(lib)
        .unwrap();
    let only =
        CompilerSession::modules(db(app, source), Default::default(), format!("{app}::main"))
            .unwrap();
    let caller = only.verify_caller(app, &[p.root()]).unwrap();
    let input = only.input(app).unwrap();
    let tokens = lex(input.source());
    let ast = parser::parse(input.source(), tokens.tokens(), true)
        .unwrap()
        .ast;
    let mut imports = Imports::resolve(
        &ast,
        caller.assumptions(),
        &mut ModuleDiagnostic::new(ModuleReason::Unsupported),
        false,
    )
    .unwrap();
    let m = &caller.assumptions()[lib];
    let (key, index, action) = imports.actions[op].clone();
    let f = m
        .summary
        .module()
        .functions
        .iter()
        .find(|f| f.identity == key)
        .unwrap();
    let report = caller
        .replay_protocols(&mut LogicBudget::default())
        .unwrap();
    let projected = &report.operations[&key];
    assert!(imports.recipe(projected, f, m) == Some(Recipe::Linear(index, action)));
    check(&imports, f, m, projected);
    // An admitted action is only an equality oracle for the second dispatch.
    // Do not choose either side if they disagree.
    imports.actions.get_mut(op).unwrap().2 = Action::PackageRelease;
    assert_eq!(
        imports.migrate(caller.assumptions(), &mut LogicBudget::default(), true),
        Err(Failure::Disagreement(Box::new(key)))
    );
}

#[test]
fn by_value_imports_start_without_a_legacy_action_and_replay_the_same_public_plan() {
    let db = |name: &str, text: &str| {
        SourceDatabase::new(vec![SourceInput::new(
            name,
            SourceFile::from_text(format!("{name}.nera"), text),
        )])
        .unwrap()
    };
    let p = CompilerSession::new(
        db(
            "splice",
            include_str!("../../../../../spec/cases/modules/intrusive/splice.nera"),
        ),
        Default::default(),
    )
    .unwrap()
    .verify_provider("splice")
    .unwrap();
    let c = CompilerSession::modules(
        db(
            "exchange",
            include_str!("../../../../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    let a = c.verify_caller("exchange", &[p.root()]).unwrap();
    let input = c.input("exchange").unwrap();
    let src = input.source();
    let ast = parser::parse(src, lex(src).tokens(), true).unwrap().ast;
    let imports = |direct| {
        Imports::resolve(
            &ast,
            a.assumptions(),
            &mut ModuleDiagnostic::new(ModuleReason::Unsupported),
            direct,
        )
        .unwrap()
    };
    let mut current = imports(true);
    let old = imports(false);
    assert!(current.actions.is_empty());
    assert_eq!(current.pending.len(), 6);
    let ops = current
        .migrate(a.assumptions(), &mut LogicBudget::default(), true)
        .unwrap();
    assert_eq!(current.actions, old.actions);
    assert_eq!(ops, a.protocols().unwrap().operations);
    assert!(
        imports(true)
            .migrate(a.assumptions(), &mut LogicBudget::default(), false)
            .is_err()
    );
}

#[test]
fn roots_and_product_fields_are_not_exchangeable_even_if_both_are_the_same_type() {
    fixture(
        "nursery",
        include_str!("../../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../../spec/cases/modules/intrusive/garden.nera"),
        "graft",
        |imports, f, m, op| {
            for i in 0..5 {
                let mut bad = op.clone();
                let Flow::Deliver { inputs, outputs } = &mut bad.branches[0].flows[0] else {
                    panic!()
                };
                match i {
                    0 => inputs.reverse(),
                    1 => outputs.reverse(),
                    2 => {
                        outputs[0].root = Some(1);
                        outputs[1].root = Some(0);
                    }
                    3 => {
                        let Slot::Field { name, .. } = &mut outputs[1].slot else {
                            panic!()
                        };
                        name.push('x');
                    }
                    _ => {
                        let Slot::Field { product, .. } = &mut outputs[1].slot else {
                            panic!()
                        };
                        *product = f.identity.clone();
                    }
                }
                assert!(imports.recipe(&bad, f, m).is_none());
            }
        },
    );
}
#[test]
fn the_miss_and_both_parts_of_the_hit_are_mandatory() {
    fixture(
        "relocate",
        include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera"),
        "rehome",
        include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
        "take",
        |imports, f, m, op| {
            for i in 0..7 {
                let mut bad = op.clone();
                let Flow::Deliver { inputs, outputs } = &mut bad.branches[1].flows[0] else {
                    panic!()
                };
                match i {
                    0 => inputs.clear(),
                    1 => outputs.reverse(),
                    2 => {
                        outputs.pop();
                    }
                    3 => outputs[1].resource = outputs[0].resource.clone(),
                    4 => bad.branches[1].case = Case::Miss,
                    5 => {
                        bad.branches.pop();
                    }
                    _ => {
                        bad.branches.remove(0);
                    }
                }
                assert!(imports.recipe(&bad, f, m).is_none());
            }
        },
    );
}
