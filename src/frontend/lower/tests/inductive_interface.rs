//! Source -> independently checked HIR -> raw VIR boundary metadata. None of
//! these tests bypasses the execution gate or treats a declaration as a proof.
use super::*;
use crate::predicate_logic::{LogicType, WitnessInput};
use crate::{HirLocalId, VirPredicateId, VirValidationErrorKind as Error};

const SOURCE: &str = "struct Node { value:u64,next:ptr<Node>, }
predicate Chain(end:ptr<Node>,limit:u64,root:ptr<Node>,count:usize,flag:bool) {
    if(root==end) { }
    else { exists next:ptr<Node>=root.next; owns(root);
        initialized(root,0usize..1usize); Chain(end,limit,next,count,flag); }
}
fn relay(n:u64,p:Own<Node>,e:ptr<Node>,count:usize,flag:bool)->Own<Node>
    requires Chain(e,n,p,count,flag); ensures Chain(e,n,result,count,flag);
{ return p; }
fn main()->u64 {
    let e=null<Node>(); let n=42; let count=1usize; let flag=true;
    fold Chain(e,n,e,count,flag); unfold Chain(e,n,e,count,flag); finish Chain(e,n,e,count,flag);
    return n;
}";

fn typed(text: &str) -> (SourceFile, HirProgram) {
    let file = SourceFile::from_text("inductive-interface.nera", text);
    let lexed = crate::lex(&file);
    let parsed = crate::frontend::parser::parse(&file, lexed.tokens(), false).unwrap();
    let graph = crate::frontend::modules::ModuleGraph::single(&parsed.ast).unwrap();
    let (concrete, _) = crate::frontend::instantiate::run(&[&parsed.ast], &graph).unwrap();
    let refs: Vec<_> = concrete.iter().collect();
    let hir = crate::frontend::hir::elaborate_modules(&refs, graph).unwrap();
    (file, hir)
}
fn raw() -> crate::VirUnit {
    let (file, hir) = typed(SOURCE);
    super::super::lower_raw_sources(&hir, &[&file], false).unwrap()
}

#[test]
fn inductive_interface_maps_declaration_order_to_owner_raw_and_nominal_scalar_abi() {
    let (file, hir) = typed(SOURCE);
    assert_eq!(hir.specs().predicate_interfaces.len(), 2);
    let pre = &hir.specs().predicate_interfaces[0];
    assert_eq!(pre.parameters, [1]);
    assert_eq!(
        pre.arguments.inputs[2].1,
        WitnessInput::Scalar(HirLocalId::new(1))
    );
    assert_eq!(
        hir.specs().predicate_interfaces[1].arguments.inputs[2].1,
        WitnessInput::Result(HirLocalId::new(0))
    );
    let unit = super::super::lower_raw_sources(&hir, &[&file], false).unwrap();
    let pre = &unit.specs.predicate_interfaces()[0];
    let post = &unit.specs.predicate_interfaces()[1];
    assert_eq!(pre.bindings, [(1, 2)]);
    assert_eq!(post.bindings, [(0, 1)]);
    assert_eq!(
        pre.arguments
            .inputs
            .iter()
            .map(|(_, v)| *v)
            .collect::<Vec<_>>(),
        [
            WitnessInput::Scalar(3),
            WitnessInput::Scalar(0),
            WitnessInput::Scalar(1),
            WitnessInput::Scalar(4),
            WitnessInput::Scalar(5),
        ]
    );
    assert_eq!(post.arguments.inputs[2].1, WitnessInput::Result(0));
    assert_eq!(pre.arguments.inputs[1].0, LogicType::U64);
    assert_eq!(pre.arguments.inputs[3].0, LogicType::Usize);
    assert_eq!(pre.arguments.inputs[4].0, LogicType::Bool);
    assert_eq!(
        unit.validate().unwrap_err().kind(),
        &Error::PredicateBodyFeatureGated(VirPredicateId::new(0))
    );
    assert!(
        super::super::lower(&hir, &file)
            .unwrap_err()
            .message
            .contains("recursive resource validation")
    );
    let output = analyze(&file);
    assert!(output.hir().is_none() && output.vir().is_none());
    assert!(output.issues().iter().any(|i| {
        i.diagnostic()
            .message()
            .contains("recursive resource validation")
    }));
}

#[test]
fn inductive_interface_hir_rejects_forged_types_sources_and_overlapping_owners() {
    let (_, hir) = typed(SOURCE);
    for mutation in 0..16 {
        let mut tables = program_tables(&hir);
        let i = &mut tables.specs.predicate_interfaces[0];
        match mutation {
            0 => i.arguments.inputs.swap(0, 1),
            1 => i.arguments.inputs[2].1 = WitnessInput::Scalar(HirLocalId::new(2)), // raw root
            2 => i.arguments.inputs[0].1 = WitnessInput::Scalar(HirLocalId::new(1)), // extra owner
            3 => i.arguments.inputs[3].0 = LogicType::U64, // same physical word, wrong nominal type
            4 => i.arguments.inputs[2].1 = WitnessInput::Result(HirLocalId::new(0)),
            5 => i.parameters[0] = 2,
            6 => i.in_place = true,
            7 => i.fields[0].push(HirFieldId::new(0)),
            8 => {
                i.arguments.inputs.pop();
            }
            9 => i.arguments.inputs[1].1 = WitnessInput::Scalar(HirLocalId::new(99)),
            10 => {
                let copy = i.clone();
                tables.specs.predicate_interfaces.push(copy);
            }
            11 => {
                tables.specs.predicate_interfaces[1].arguments.inputs[2].1 =
                    WitnessInput::Scalar(HirLocalId::new(1))
            }
            12 => {
                tables.specs.predicate_interfaces[1].arguments.inputs[0].1 =
                    WitnessInput::Result(HirLocalId::new(0))
            }
            13 => i.arguments.inputs[1].1 = WitnessInput::Scalar(HirLocalId::new(3)),
            14 => i
                .arguments
                .arguments
                .push(crate::predicate_logic::LogicExpression {
                    root: 0,
                    nodes: vec![],
                }),
            15 => i.arguments.values.push((
                0,
                crate::predicate_logic::LogicExpression {
                    root: 0,
                    nodes: vec![],
                },
            )),
            _ => unreachable!(),
        }
        assert!(hir_from_tables(tables).is_err(), "mutation {mutation}");
    }
}

#[test]
fn inductive_interface_vir_rechecks_physical_slots_and_resource_pairing_before_gate() {
    let base = raw();
    for mutation in 0..19 {
        let mut unit = base.clone();
        let i = &mut unit.specs.predicate_interfaces_mut()[0];
        match mutation {
            0 => i.arguments.inputs.swap(0, 1),
            1 => i.arguments.inputs[2].1 = WitnessInput::Scalar(3), // raw is not owner
            2 => i.arguments.inputs[0].1 = WitnessInput::Scalar(1), // extra owner
            3 => i.arguments.inputs[3].0 = LogicType::U64,
            4 => i.arguments.inputs[2].1 = WitnessInput::Result(0),
            5 => i.bindings[0].1 = 1, // pointer is not permission
            6 => i.bindings[0].0 = 2, // permission is not address
            7 => i.in_place = true,
            8 => i.fields[0].push(crate::VirFieldId::new(0)),
            9 => {
                i.arguments.inputs.pop();
            }
            10 => i.arguments.inputs[1].1 = WitnessInput::Scalar(99),
            11 => {
                let copy = i.clone();
                unit.specs.predicate_interfaces_mut().push(copy);
            }
            12 => {
                unit.specs.predicate_interfaces_mut()[1].arguments.inputs[2].1 =
                    WitnessInput::Scalar(1)
            }
            13 => {
                unit.specs.predicate_interfaces_mut()[1].arguments.inputs[0].1 =
                    WitnessInput::Result(0)
            }
            14 => {
                i.bindings.push(i.bindings[0]);
                i.fields.push(vec![]);
            }
            15 => i.arguments.inputs[4].1 = WitnessInput::Scalar(4), // usize is not bool
            16 => i.arguments.inputs[1].1 = WitnessInput::Scalar(4), // usize is not u64
            17 => i
                .arguments
                .arguments
                .push(crate::predicate_logic::LogicExpression {
                    root: 0,
                    nodes: vec![],
                }),
            18 => i.arguments.values.push((
                0,
                crate::predicate_logic::LogicExpression {
                    root: 0,
                    nodes: vec![],
                },
            )),
            _ => unreachable!(),
        }
        assert!(
            matches!(
                unit.validate().unwrap_err().kind(),
                Error::InvalidPredicateInterface(_)
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn inductive_interface_metadata_erases_without_new_runtime_slots_or_instructions() {
    let candidate = raw();
    let ordinary = SOURCE.replace(
        "requires Chain(e,n,p,count,flag); ensures Chain(e,n,result,count,flag);",
        "",
    );
    let (file, hir) = typed(&ordinary);
    let baseline = super::super::lower_raw_sources(&hir, &[&file], false).unwrap();
    assert_eq!(candidate.runtime.abis, baseline.runtime.abis);
    for (actual, expected) in candidate
        .runtime
        .functions
        .iter()
        .zip(&baseline.runtime.functions)
    {
        assert_eq!(actual.blocks.len(), expected.blocks.len());
        for (actual, expected) in actual.blocks.iter().zip(&expected.blocks) {
            assert_eq!(actual.parameters, expected.parameters);
            let instructions = |block: &crate::VirBasicBlock| {
                block
                    .instructions
                    .iter()
                    .map(|i| i.instruction.clone())
                    .collect::<Vec<_>>()
            };
            assert_eq!(instructions(actual), instructions(expected));
            assert_eq!(actual.terminator.terminator, expected.terminator.terminator);
        }
    }
}

#[test]
fn finite_and_inductive_contracts_cannot_claim_the_same_owner() {
    let text = SOURCE.replace(
        "fn relay",
        "predicate NodeOwner(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); } fn relay",
    );
    for clauses in [
        "requires NodeOwner(p); requires Chain(e,n,p,count,flag);",
        "requires Chain(e,n,p,count,flag); requires NodeOwner(p);",
    ] {
        let file = SourceFile::from_text(
            "overlap.nera",
            text.replace("requires Chain(e,n,p,count,flag);", clauses),
        );
        let output = analyze(&file);
        assert!(output.hir().is_none() && output.vir().is_none());
        assert!(!output.issues().is_empty());
        assert!(!output.issues().iter().any(|i| {
            i.diagnostic()
                .message()
                .contains("recursive resource validation")
        }));
    }
    // Check the independent VIR overlap ledger in both table orders as well.
    // A second well-typed interface cannot reuse the same owner permission.
    let base = raw();
    for swap in [false, true] {
        let mut unit = base.clone();
        let mut copy = unit.specs.predicate_interfaces()[0].clone();
        copy.holder += 10; // collision must be the owner, not merely the holder
        let interfaces = unit.specs.predicate_interfaces_mut();
        interfaces.push(copy);
        if swap {
            interfaces.swap(0, 2);
        }
        assert!(matches!(
            unit.validate().unwrap_err().kind(),
            Error::InvalidPredicateInterface(_)
        ));
    }
}

#[test]
fn malformed_inductive_source_interfaces_fail_before_execution_admission() {
    for (from, to) in [
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(e,n,e,count,flag)",
        ),
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(p,n,p,count,flag)",
        ),
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(e,count,p,n,flag)",
        ),
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(e,n,p,count)",
        ),
        (
            "ensures Chain(e,n,result,count,flag)",
            "ensures Chain(e,n,p,count,flag)",
        ),
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(e,n+1,p,count,flag)",
        ),
        (
            "requires Chain(e,n,p,count,flag)",
            "requires Chain(e,n,result,count,flag)",
        ),
    ] {
        let file = SourceFile::from_text("bad-interface.nera", SOURCE.replace(from, to));
        let output = analyze(&file);
        assert!(output.hir().is_none() && output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message().contains("inductive interface")),
            "{from} -> {to}: {:?}",
            output.issues()
        );
    }
}

#[test]
fn opaque_input_candidates_bind_wrapping_and_keep_finish_and_broader_profiles_gated() {
    let wrapper = "{ let node=alloc<Node>(1); node.value=n; node.next=&raw mut *p;
        fold Chain(e,n,node,count,flag); unfold Chain(e,n,node,count,flag);
        free(node); finish Chain(e,n,node,count,flag); return p; }";
    let text = SOURCE.replace("{ return p; }", wrapper);
    let (file, hir) = typed(&text);
    let relay = hir.functions().iter().find(|f| f.name == "relay").unwrap();
    let actions: Vec<_> = hir
        .specs()
        .predicate_actions
        .iter()
        .filter(|a| a.function == relay.id)
        .collect();
    assert_eq!(actions.len(), 3);
    let crate::HirPredicateActionKind::Inductive(fold) = &actions[0].kind else {
        panic!()
    };
    assert!(matches!(
        fold.kind,
        crate::InductivePredicateActionKind::Fold {
            carrier: crate::InductivePredicateCarrier::Step { tail: 1, .. },
            ..
        }
    ));
    let unit = super::super::lower_raw_sources(&hir, &[&file], false).unwrap();
    assert!(matches!(
        unit.validate().unwrap_err().kind(),
        Error::PredicateBodyFeatureGated(_)
    ));
    for statement in [
        "unfold Chain(e,n,p,count,flag);",
        "finish Chain(e,n,p,count,flag);",
    ] {
        let file = SourceFile::from_text(
            "opaque-open.nera",
            SOURCE.replace("{ return p; }", &format!("{{ {statement} return p; }}")),
        );
        let output = analyze(&file);
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i
                    .diagnostic()
                    .message()
                    .contains(if statement.starts_with("finish") {
                        "opaque inductive input"
                    } else {
                        "recursive resource validation"
                    })),
            "{:?}",
            output.issues()
        );
    }
}
