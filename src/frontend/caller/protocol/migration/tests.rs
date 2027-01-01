use super::*;
use crate::{
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

// Check each installed coordinate against the imported signature, without
// classifying a second set of operations from the public exit tags.
fn check_imports(imports: &Imports, pending: &BTreeMap<Key, String>, m: &ImportAssumption) {
    assert_eq!(
        imports.actions.len() + imports.bindings.len(),
        pending.len()
    );
    for (key, name) in pending {
        let f = m
            .summary
            .module()
            .functions
            .iter()
            .find(|f| &f.identity == key)
            .unwrap();
        if let Some((target, plan)) = imports.bindings.get(name) {
            assert_eq!(target, key);
            assert_eq!(plan.inputs.len(), f.parameters.len());
            for (&index, param) in plan.inputs.iter().zip(&f.parameters) {
                let ty = if let Ty::Own(inner) = param {
                    inner.as_ref()
                } else {
                    param
                };
                assert_eq!(ty, &Ty::Nominal(imports.protocols[index].nominal.clone()));
            }
            match plan.result {
                ResultBinding::Fields(i) => {
                    assert_eq!(f.result, Ty::Nominal(imports.products[i].0.clone()))
                }
                ResultBinding::Single(i) => {
                    assert_eq!(f.result, Ty::Nominal(imports.protocols[i].nominal.clone()))
                }
                ResultBinding::Word => assert_eq!(f.result, Ty::Integer(I::U64)),
            }
        } else {
            let (target, i, action) = &imports.actions[name];
            assert_eq!(target, key);
            let owner = Ty::Own(Box::new(Ty::Nominal(imports.protocols[*i].nominal.clone())));
            if f.parameters.is_empty() {
                assert_eq!(f.result, owner);
            } else {
                assert_eq!(f.parameters[0], owner);
            }
            let expected = match name.as_str() {
                "create" | "empty" => Action::PackageCreate,
                "walk" => Action::TreeReturn,
                "take" => Action::SegmentExtract,
                "insert" => Action::SegmentInsert,
                "destroy" if f.parameters.len() == 3 => Action::SegmentRelease(2),
                "destroy" => Action::PackageRelease,
                _ => panic!("unexpected linear import {name}"),
            };
            assert_eq!(*action, expected);
        }
    }
}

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
    )
    .unwrap();
    let m = &caller.assumptions()[lib];
    let pending = imports.pending.clone();
    assert!(imports.actions.is_empty() && imports.bindings.is_empty());
    let plan = imports
        .migrate(caller.assumptions(), &mut LogicBudget::default())
        .unwrap();
    check_imports(&imports, &pending, m);
    assert_eq!(plan, caller.protocols().unwrap().operations);
    let key = pending
        .iter()
        .find(|(_, name)| *name == op)
        .unwrap()
        .0
        .clone();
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
    let index = match imports.recipe(projected, f, m).unwrap() {
        Recipe::Bind(plan) => {
            assert_eq!(imports.bindings[op].1, plan);
            plan.inputs[0]
        }
        Recipe::Linear(i, action) => {
            assert_eq!(imports.actions[op], (key.clone(), i, action));
            i
        }
        _ => panic!("unexpected recipe for {op}"),
    };
    check(&imports, f, m, projected);
    // An admitted action is only an equality oracle for the second dispatch.
    // Do not choose either side if they disagree.
    imports.bindings.clear();
    imports.actions = BTreeMap::from([(op.into(), (key.clone(), index, Action::PackageRelease))]);
    assert_eq!(
        imports.migrate(caller.assumptions(), &mut LogicBudget::default()),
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
    let mut current = Imports::resolve(
        &ast,
        a.assumptions(),
        &mut ModuleDiagnostic::new(ModuleReason::Unsupported),
    )
    .unwrap();
    let pending = current.pending.clone();
    assert!(current.actions.is_empty());
    assert_eq!(current.pending.len(), 6);
    let ops = current
        .migrate(a.assumptions(), &mut LogicBudget::default())
        .unwrap();
    check_imports(&current, &pending, &a.assumptions()["splice"]);
    assert!(current.actions.is_empty() && current.pending.is_empty());
    assert_eq!(current.bindings.len(), 6);
    assert_eq!(ops, a.protocols().unwrap().operations);
    assert_eq!(
        ops,
        a.replay_protocols(&mut LogicBudget::default())
            .unwrap()
            .operations
    );
    assert!(
        current
            .migrate(a.assumptions(), &mut LogicBudget::default())
            .is_err()
    );
}

#[test]
fn whole_group_bindings_require_exact_inputs_storage_and_result_slots() {
    let splice = include_str!("../../../../../spec/cases/modules/intrusive/splice.nera");
    let exchange = include_str!("../../../../../spec/cases/modules/intrusive/exchange.nera");
    let chain = include_str!("../../../../../spec/cases/modules/intrusive/chain.nera");
    let client = include_str!("../../../../../spec/cases/modules/intrusive/client.nera");
    for (lib, source, app, text, name) in [
        ("splice", splice, "exchange", exchange, "remove"),
        ("splice", splice, "exchange", exchange, "insert"),
        ("chain", chain, "client", client, "rotate"),
    ] {
        fixture(lib, source, app, text, name, |imports, f, m, op| {
            for i in 0..10 {
                let mut bad = op.clone();
                let Flow::Deliver { inputs, outputs } = &mut bad.branches[0].flows[0] else {
                    panic!()
                };
                match i {
                    0 => inputs.clear(),
                    1 => inputs.push(0),
                    2 => {
                        outputs.pop();
                    }
                    3 => outputs[0].root = Some(0),
                    4 => outputs[0].slot = Slot::Member,
                    5 => bad.buffers.reverse(),
                    6 => {
                        bad.buffers.pop();
                    }
                    7 => {
                        bad.inputs.remove(&0);
                    }
                    8 => {
                        let Resource::Package(k) = &outputs[0].resource else {
                            panic!()
                        };
                        outputs[0].resource = Resource::Tree(k.clone());
                    }
                    _ => {
                        let Resource::Package(k) = &bad.inputs[&0] else {
                            panic!()
                        };
                        bad.inputs.insert(0, Resource::Detached(k.clone()));
                    }
                }
                assert!(imports.recipe(&bad, f, m).is_none(), "{name} fault {i}");
            }
        });
    }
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
