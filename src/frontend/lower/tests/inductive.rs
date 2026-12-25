//! Independent definition/action schemas and bounded executable admission.
//! Unused definitions and recursive boundary profiles retain the explicit gate.
use super::*;
use crate::predicate_logic::{inductive::*, *};
use crate::{PredicateBody, VirValidationErrorKind as Error};

const SOURCE: &str = "struct Node { value:u64, next:ptr<Node>, }
    predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
    fn main()->u64 { return 0; }";

#[test]
fn composition_rechecks_descent_order_owner_inputs_and_lexical_uses() {
    let base = accepted_program(include_str!(
        "../../../../spec/cases/verify/intrusive-compose.nera"
    ));
    let valid = program_tables(&base);
    assert!(hir_from_tables(valid).is_ok());
    for case in 0..5 {
        let mut bad = program_tables(&base);
        let crate::HirPredicateActionKind::Compose {
            head,
            arguments,
            positions,
            ..
        } = &mut bad.specs.predicate_actions[2].kind
        else {
            panic!()
        };
        match case {
            0 => positions.reverse(),
            1 => positions[0].0 = 0,
            2 => positions[0].1 = Some(arguments[1]),
            3 => *head = arguments[1],
            _ => positions[0].1 = None,
        }
        assert!(hir_from_tables(bad).is_err(), "case {case}");
    }
}

fn definition(node: HirTypeId, word: HirTypeId) -> InductiveDefinition<HirTypeId> {
    InductiveDefinition {
        parameters: vec![
            InductiveBinder {
                name: "head".into(),
                ty: LogicType::Address(node),
            },
            InductiveBinder {
                name: "end".into(),
                ty: LogicType::Address(node),
            },
        ],
        guard: AddressRelation {
            left: InductiveTerm::Parameter(0),
            right: InductiveTerm::Parameter(1),
            equal: true,
        },
        base: InductiveBranch::default(),
        step: InductiveBranch {
            witnesses: vec![InductiveWitness {
                binder: InductiveBinder {
                    name: "value".into(),
                    ty: LogicType::U64,
                },
                default: Some(InductiveTerm::Scalar {
                    branch: BranchId::Step,
                    expression: LogicExpression {
                        root: 0,
                        nodes: vec![LogicNode {
                            ty: LogicType::U64,
                            kind: LogicNodeKind::Observe {
                                resource: 0,
                                offset: 0,
                                access: word,
                                time: ObservationTime::Current,
                            },
                        }],
                    },
                }),
            }],
            owns: vec![InductiveTerm::Parameter(0)],
            initialized: vec![InductiveTerm::Parameter(0)],
            children: vec![vec![
                InductiveTerm::Field { root: 0, field: 1 },
                InductiveTerm::Parameter(1),
            ]],
            ..Default::default()
        },
    }
}
fn tables() -> HirProgramTables {
    let base = accepted_program(SOURCE);
    let mut tables = program_tables(&base);
    let node = base.predicates()[0]
        .representation
        .as_ref()
        .unwrap()
        .as_finite()
        .unwrap()
        .resources[0]
        .pointee;
    let word = base
        .types()
        .iter()
        .find(|t| matches!(t.kind, HirTypeKind::Integer(HirIntegerType::U64)))
        .unwrap()
        .id;
    tables.predicates[0].representation =
        Some(PredicateBody::Inductive(Box::new(definition(node, word))));
    tables
}
fn raw() -> crate::VirUnit {
    let hir = hir_from_tables(tables()).expect("independent HIR definition check");
    super::super::lower_raw_sources(
        &hir,
        &[&SourceFile::from_text("inductive.nera", SOURCE)],
        false,
    )
    .unwrap()
}

#[test]
fn inductive_hir_lowers_all_types_but_vir_execution_stays_gated() {
    let hir = hir_from_tables(tables()).unwrap();
    let failure = lower_test(&hir).unwrap_err();
    assert_eq!(failure.kind, crate::FrontendIssueKind::Unsupported);
    assert!(failure.message.contains("recursive resource validation"));
    let unit = raw();
    let Some(PredicateBody::Inductive(body)) = &unit.specs.predicates()[0].representation else {
        panic!()
    };
    let LogicType::Address(node) = body.parameters[0].ty else {
        panic!()
    };
    assert!(matches!(
        unit.memory.kind(node.ty),
        Some(crate::VirMemoryTypeKind::Struct { .. })
    ));
    let Some(InductiveTerm::Scalar { expression, .. }) = &body.step.witnesses[0].default else {
        panic!()
    };
    let LogicNodeKind::Observe { access, .. } = expression.nodes[0].kind else {
        panic!()
    };
    assert!(matches!(
        unit.memory.kind(access.ty),
        Some(crate::VirMemoryTypeKind::Integer(
            crate::VirIntegerType::U64
        ))
    ));
    assert_eq!(
        unit.validate().unwrap_err().kind(),
        &Error::PredicateBodyFeatureGated(crate::VirPredicateId::new(0))
    );
    assert!(
        unit.specs.predicates()[0]
            .representation
            .as_ref()
            .unwrap()
            .as_finite()
            .is_none()
    );
}

#[test]
fn hir_rechecks_constructors_and_scalar_accesses_from_untrusted_tables() {
    for mutation in 0..9 {
        let mut tables = tables();
        let Some(PredicateBody::Inductive(body)) = &mut tables.predicates[0].representation else {
            panic!()
        };
        match mutation {
            0 => body.step.owns.clear(),
            1 => body.step.initialized.clear(),
            2 => body.guard.equal = false,
            3 => body.step.children[0][0] = InductiveTerm::Field { root: 0, field: 0 },
            4 => body.step.children[0][1] = InductiveTerm::Parameter(0),
            5 => body.parameters[0].ty = LogicType::Address(HirTypeId::new(u32::MAX)),
            6 => {
                let Some(InductiveTerm::Scalar { expression, .. }) =
                    &mut body.step.witnesses[0].default
                else {
                    panic!()
                };
                let LogicNodeKind::Observe { offset, .. } = &mut expression.nodes[0].kind else {
                    panic!()
                };
                *offset = 1;
            }
            7 => {
                let Some(InductiveTerm::Scalar { branch, .. }) =
                    &mut body.step.witnesses[0].default
                else {
                    panic!()
                };
                *branch = BranchId::Base;
            }
            _ => body.base.children = body.step.children.clone(),
        }
        assert!(hir_from_tables(tables).is_err(), "mutation {mutation}");
    }
}

#[test]
fn vir_rechecks_definition_before_reporting_the_execution_gate() {
    let original = raw();
    for mutation in 0..8 {
        let mut unit = original.clone();
        let Some(PredicateBody::Inductive(body)) =
            &mut unit.specs.predicates_mut()[0].representation
        else {
            panic!()
        };
        match mutation {
            0 => body.step.initialized.clear(),
            1 => body.step.children[0][0] = InductiveTerm::Field { root: 0, field: 0 },
            2 => {
                body.parameters[0].ty = LogicType::Address(crate::VirMemoryAccess::new(
                    crate::VirTypeId::new(u32::MAX),
                    crate::VirLayoutId::new(u32::MAX),
                ))
            }
            3 => {
                let LogicType::Address(mut access) = body.parameters[0].ty else {
                    panic!()
                };
                access.layout = crate::VirLayoutId::new(u32::MAX);
                body.parameters[0].ty = LogicType::Address(access);
            }
            4..=6 => {
                let Some(InductiveTerm::Scalar { expression, .. }) =
                    &mut body.step.witnesses[0].default
                else {
                    panic!()
                };
                let LogicNodeKind::Observe {
                    offset,
                    access,
                    time,
                    ..
                } = &mut expression.nodes[0].kind
                else {
                    panic!()
                };
                match mutation {
                    4 => *offset = 1,
                    5 => access.layout = crate::VirLayoutId::new(u32::MAX),
                    _ => *time = ObservationTime::Entry,
                }
            }
            _ => body.step.children.push(body.step.children[0].clone()),
        }
        assert_eq!(
            unit.validate().unwrap_err().kind(),
            &Error::InvalidPredicate(crate::VirPredicateId::new(0)),
            "mutation {mutation}"
        );
    }
}

#[test]
fn finite_actions_cannot_use_an_inductive_definition() {
    let source = "struct Node { value:u64, next:ptr<Node>, }
        predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
        fn main()->u64 { let p = alloc<Node>(1); *p = Node {value:1,next:null<Node>()};
            fold Seed(p); unfold Seed(p); free(p); finish Seed(p); return 0; }";
    let base = accepted_program(source);
    let mut tables = program_tables(&base);
    let node = base.predicates()[0]
        .representation
        .as_ref()
        .unwrap()
        .as_finite()
        .unwrap()
        .resources[0]
        .pointee;
    let word = base
        .types()
        .iter()
        .find(|t| matches!(t.kind, HirTypeKind::Integer(HirIntegerType::U64)))
        .unwrap()
        .id;
    tables.predicates[0].representation =
        Some(PredicateBody::Inductive(Box::new(definition(node, word))));
    assert!(hir_from_tables(tables).is_err());
}

mod actions {
    use super::*;
    use crate::{
        InductivePredicateAction as Request, InductivePredicateActionKind as Kind,
        InductivePredicateCarrier as Carrier,
    };
    const ACTION_SOURCE: &str = "struct Node { value:u64, next:ptr<Node>, }
        predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
        fn main()->u64 { let p=alloc<Node>(1); let end=null<Node>(); let value=1;
            *p=Node {value:1,next:end}; fold Seed(p); unfold Seed(p); free(p); finish Seed(p); return 0; }";

    fn action_tables() -> HirProgramTables {
        let base = accepted_program(ACTION_SOURCE);
        let mut tables = program_tables(&base);
        let node = base.predicates()[0]
            .representation
            .as_ref()
            .unwrap()
            .as_finite()
            .unwrap()
            .resources[0]
            .pointee;
        let body = tables.functions[0].body.as_mut().unwrap();
        let local = |name: &str| body.locals.iter().find(|l| l.name == name).unwrap().id;
        let (p, end, value) = (local("p"), local("end"), local("value"));
        let word = body.locals[value.index()].ty;
        tables.predicates[0].representation =
            Some(PredicateBody::Inductive(Box::new(definition(node, word))));
        for action in &mut tables.specs.predicate_actions {
            let carrier = Carrier::Step { head: p, tail: 9 };
            let kind = match action.kind {
                crate::HirPredicateActionKind::Fold { .. } => Kind::Fold {
                    carrier,
                    witnesses: vec![Some(value)],
                },
                crate::HirPredicateActionKind::Unfold { .. } => Kind::Unfold {
                    carrier,
                    witnesses: vec![None],
                },
                crate::HirPredicateActionKind::Finish { .. } => Kind::Finish {
                    head: Some(p),
                    tail: Some(9),
                },
                _ => panic!(),
            };
            let request = Request {
                opened: vec![],
                holder: 1,
                parameters: vec![p, end],
                kind,
            };
            let mut locals = request.values();
            locals.extend(request.head());
            let mut seen = std::collections::BTreeSet::new();
            locals.retain(|id| seen.insert(*id));
            let statement = body.root.statements.iter_mut().find(|s| matches!(s.kind,crate::HirStatementKind::Predicate {action:id,..} if id == action.id)).unwrap();
            statement.kind = crate::HirStatementKind::Predicate {
                action: action.id,
                locals,
            };
            action.kind = crate::HirPredicateActionKind::Inductive(request);
            action.witnesses = Default::default();
        }
        tables
    }
    fn refresh_used_locals(tables: &mut HirProgramTables) {
        for action in &tables.specs.predicate_actions {
            let crate::HirPredicateActionKind::Inductive(request) = &action.kind else {
                panic!()
            };
            let mut used = request.values();
            used.extend(request.head());
            let mut seen = std::collections::BTreeSet::new();
            used.retain(|id| seen.insert(*id));
            for statement in &mut tables.functions[0].body.as_mut().unwrap().root.statements {
                if let crate::HirStatementKind::Predicate { action: id, locals } =
                    &mut statement.kind
                    && *id == action.id
                {
                    *locals = used.clone();
                }
            }
        }
    }
    #[test]
    fn base_action_tables_have_no_head_and_erasure_preserves_runtime_and_abi() {
        let mut tables = action_tables();
        for action in &mut tables.specs.predicate_actions {
            let crate::HirPredicateActionKind::Inductive(request) = &mut action.kind else {
                panic!()
            };
            request.parameters[0] = request.parameters[1];
            request.kind = match request.kind {
                Kind::Concatenate { .. } | Kind::Split { .. } => {
                    panic!("fixture has no helper application")
                }
                Kind::Fold { .. } => Kind::Fold {
                    carrier: Carrier::Base,
                    witnesses: vec![],
                },
                Kind::Unfold { .. } => Kind::Unfold {
                    carrier: Carrier::Base,
                    witnesses: vec![],
                },
                Kind::Finish { .. } => Kind::Finish {
                    head: None,
                    tail: None,
                },
            };
        }
        refresh_used_locals(&mut tables);
        let hir = hir_from_tables(tables).unwrap();
        let source = SourceFile::from_text("inductive-action.nera", ACTION_SOURCE);
        let raw = super::super::super::lower_raw_sources(&hir, &[&source], false).unwrap();
        raw.validate().unwrap();
        for action in raw.specs.predicate_actions() {
            let crate::VirPredicateActionKind::Inductive(request) = &action.kind else {
                panic!()
            };
            assert!(request.head().is_none());
        }
        let baseline = super::super::super::lower_raw_sources(
            &accepted_program(ACTION_SOURCE),
            &[&source],
            false,
        )
        .unwrap();
        assert_eq!(
            baseline.runtime, raw.runtime,
            "specs do not add runtime values or ABI slots"
        );
        assert_eq!(baseline.memory, raw.memory);
        assert_eq!(unit().runtime, baseline.runtime);
    }
    #[test]
    fn opened_refold_lowering_preserves_provenance_and_adds_no_runtime_values() {
        let mut tables = action_tables();
        let crate::HirPredicateActionKind::Inductive(mut request) =
            tables.specs.predicate_actions[0].kind.clone()
        else {
            panic!()
        };
        let Kind::Fold { witnesses, .. } = &mut request.kind else {
            panic!()
        };
        witnesses[0] = None;
        request.opened = vec![crate::InductiveOpenedInput {
            action: 1,
            holder: request.holder,
            branch: BranchId::Step,
            binder: 0,
        }];
        let expected = request.opened.clone();
        tables.specs.predicate_actions[2].kind = crate::HirPredicateActionKind::Inductive(request);
        refresh_used_locals(&mut tables);
        let hir = hir_from_tables(tables).unwrap();
        let raw = super::super::super::lower_raw_sources(
            &hir,
            &[&SourceFile::from_text(
                "inductive-action.nera",
                ACTION_SOURCE,
            )],
            false,
        )
        .unwrap();
        let crate::VirPredicateActionKind::Inductive(request) =
            &raw.specs.predicate_actions()[2].kind
        else {
            panic!()
        };
        assert_eq!(request.opened, expected);
        assert_eq!(request.values(), request.parameters);
        assert_eq!(raw.runtime, unit().runtime);
        raw.validate().unwrap();
    }

    fn unit() -> crate::VirUnit {
        let hir = hir_from_tables(action_tables()).unwrap();
        super::super::super::lower_raw_sources(
            &hir,
            &[&SourceFile::from_text(
                "inductive-action.nera",
                ACTION_SOURCE,
            )],
            false,
        )
        .unwrap()
    }
    #[test]
    fn local_recursive_action_tables_lower_real_values_permissions_and_locations() {
        let unit = unit();
        assert_eq!(unit.specs.predicate_actions().len(), 3);
        for action in unit.specs.predicate_actions() {
            let crate::VirPredicateActionKind::Inductive(request) = &action.kind else {
                panic!()
            };
            assert_eq!(request.parameters.len(), 2);
            assert_eq!(request.head().unwrap().pointer, request.parameters[0]);
            assert_ne!(
                request.head().unwrap().pointer,
                request.head().unwrap().permission
            );
            assert!(
                unit.source_map
                    .source_span_for_origin(action.origin)
                    .is_some()
            );
        }
        unit.validate().unwrap();
    }
    #[test]
    fn hir_rejects_mistyped_or_unbound_recursive_action_sources() {
        for mutation in 0..8 {
            let mut tables = action_tables();
            let action = &mut tables.specs.predicate_actions[0];
            let crate::HirPredicateActionKind::Inductive(request) = &mut action.kind else {
                panic!()
            };
            match mutation {
                0 => {
                    request.parameters.pop();
                }
                1 => request.parameters[0] = crate::HirLocalId::new(u32::MAX),
                2 => request.parameters.swap(0, 1),
                3 => {
                    let Kind::Fold { witnesses, .. } = &mut request.kind else {
                        panic!()
                    };
                    witnesses[0] = Some(request.parameters[0]);
                }
                4 => {
                    let Kind::Fold { witnesses, .. } = &mut request.kind else {
                        panic!()
                    };
                    witnesses.clear();
                }
                5 => action.scope = crate::HirScopeId::new(u32::MAX),
                6 => action.id = 9,
                _ => {
                    let Kind::Fold { carrier, .. } = &mut request.kind else {
                        panic!()
                    };
                    *carrier = Carrier::Step {
                        head: request.parameters[1],
                        tail: 1,
                    };
                }
            }
            refresh_used_locals(&mut tables);
            assert!(hir_from_tables(tables).is_err(), "mutation {mutation}");
        }
    }
    #[test]
    fn vir_rechecks_recursive_action_inputs_before_local_admission() {
        let original = unit();
        for mutation in 0..9 {
            let mut unit = original.clone();
            let action = &mut unit.specs.predicate_actions_mut()[0];
            let original_origin = action.origin;
            let crate::VirPredicateActionKind::Inductive(request) = &mut action.kind else {
                panic!()
            };
            match mutation {
                0 => {
                    request.parameters.pop();
                }
                1 => request.parameters[0] = crate::VirValueId::new(u32::MAX),
                2 => request.parameters.swap(0, 1),
                3 => {
                    let Kind::Fold { witnesses, .. } = &mut request.kind else {
                        panic!()
                    };
                    witnesses[0] = Some(request.parameters[0]);
                }
                4 => {
                    let Kind::Fold {
                        carrier: Carrier::Step { head, .. },
                        ..
                    } = &mut request.kind
                    else {
                        panic!()
                    };
                    head.permission = head.pointer;
                }
                5 => {
                    action.location = crate::VirLocation::BlockEntry {
                        function: action.location.function(),
                        block: action.location.block().unwrap(),
                    }
                }
                6 => action.origin = crate::VirOriginId::new(u32::MAX),
                7 => action.id = 9,
                _ => {
                    let Kind::Fold {
                        carrier: Carrier::Step { tail, .. },
                        ..
                    } = &mut request.kind
                    else {
                        panic!()
                    };
                    *tail = request.holder;
                }
            }
            if mutation == 6 {
                assert_eq!(
                    unit.validate().unwrap_err().kind(),
                    &Error::InvalidSourceMap(crate::VirSourceMapErrorKind::UnusedOrigin(
                        original_origin
                    ))
                );
                continue;
            }
            assert_eq!(
                unit.validate().unwrap_err().kind(),
                &Error::InvalidPredicateAction(if mutation == 7 { 9 } else { 0 }),
                "mutation {mutation}"
            );
        }
    }
}
