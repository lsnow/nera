use nera::predicate_logic::address::AddressValue;
use nera::predicate_logic::inductive::evaluation::*;
use nera::predicate_logic::{inductive::*, *};

struct Schema;
impl InductiveSchema<u32> for Schema {
    fn address_type_valid(&self, ty: u32) -> bool {
        matches!(ty, 1 | 2)
    }
    fn node_supported(&self, ty: u32) -> bool {
        ty == 1
    }
    fn scalar_field(&self, ty: u32, offset: u64, access: u32) -> Option<LogicType<u32>> {
        (ty == 1 && offset == 16 && access == 2).then_some(LogicType::U64)
    }
    fn raw_field(&self, ty: u32, field: u32) -> Option<u32> {
        match (ty, field) {
            (1, 0 | 1) => Some(1),
            (1, 2) => Some(2),
            _ => None,
        }
    }
}
fn parameter(i: u32) -> InductiveTerm<u32> {
    InductiveTerm::Parameter(i)
}
fn field(i: u32) -> InductiveTerm<u32> {
    InductiveTerm::Field { root: 0, field: i }
}
fn witness(i: u32) -> InductiveTerm<u32> {
    InductiveTerm::Witness {
        branch: BranchId::Step,
        index: i,
    }
}
fn relation(left: InductiveTerm<u32>, right: InductiveTerm<u32>) -> AddressRelation<u32> {
    AddressRelation {
        left,
        right,
        equal: true,
    }
}
fn definition() -> InductiveDefinition<u32> {
    InductiveDefinition {
        parameters: ["root", "end", "before", "last"]
            .into_iter()
            .map(|name| InductiveBinder {
                name: name.into(),
                ty: LogicType::Address(1),
            })
            .collect(),
        guard: relation(parameter(0), parameter(1)),
        base: InductiveBranch {
            relations: vec![relation(parameter(2), parameter(3))],
            ..Default::default()
        },
        step: InductiveBranch {
            witnesses: vec![InductiveWitness {
                binder: InductiveBinder {
                    name: "next".into(),
                    ty: LogicType::Address(1),
                },
                default: Some(field(0)),
            }],
            relations: vec![relation(field(1), parameter(2))],
            constraints: vec![],
            owns: vec![parameter(0)],
            initialized: vec![parameter(0)],
            children: vec![vec![witness(0), parameter(1), parameter(0), parameter(3)]],
        },
    }
}
fn valid(d: &InductiveDefinition<u32>) -> Result<ConstructorShape<u32>, DefinitionError> {
    d.validate(&Schema, &mut LogicBudget::default())
}

#[test]
fn constructor_shape_is_derived_from_typed_terms_and_null_has_no_resource_position() {
    let mut d = definition();
    let shape = valid(&d).unwrap();
    assert_eq!((shape.root, shape.pointee, shape.child_field), (0, 1, 0));
    assert_eq!(shape.endpoint, parameter(1));
    d.guard.right = InductiveTerm::Null(1);
    assert_eq!(valid(&d).unwrap().endpoint, InductiveTerm::Null(1));
    d.guard.right = InductiveTerm::Null(2);
    assert_eq!(valid(&d), Err(DefinitionError::AddressType));
    d.guard.right = InductiveTerm::Null(99);
    assert_eq!(valid(&d), Err(DefinitionError::AddressType));
}

#[test]
fn independent_checker_rejects_corrupted_constructors() {
    for mutation in 0..16 {
        let mut d = definition();
        let error = match mutation {
            0 => {
                d.parameters[0].ty = LogicType::Resource(1);
                DefinitionError::AddressType
            }
            1 => {
                d.parameters[0].name = "end".into();
                DefinitionError::DuplicateBinder
            }
            2 => {
                d.guard.equal = false;
                DefinitionError::Guard
            }
            3 => {
                d.guard.right = parameter(0);
                DefinitionError::Guard
            }
            4 => {
                d.base.owns.push(parameter(0));
                DefinitionError::BaseResources
            }
            5 => {
                d.step.owns.clear();
                DefinitionError::HeadOwnership
            }
            6 => {
                d.step.initialized.clear();
                DefinitionError::Initialization
            }
            7 => {
                d.step.children.clear();
                DefinitionError::ChildCount
            }
            8 => {
                d.step.children[0].pop();
                DefinitionError::ChildArity
            }
            9 => {
                d.step.children[0][0] = parameter(0);
                DefinitionError::Descent
            }
            10 => {
                d.step.children[0][1] = parameter(0);
                DefinitionError::Endpoint
            }
            11 => {
                d.step.children[0][2] = parameter(2);
                DefinitionError::Predecessor
            }
            12 => {
                d.step.witnesses[0].default = Some(field(99));
                DefinitionError::Field
            }
            13 => {
                d.step.witnesses[0].default = Some(field(2));
                DefinitionError::AddressType
            }
            14 => {
                d.step.children[0][3] = parameter(99);
                DefinitionError::Unbound
            }
            _ => {
                d.step.children.push(d.step.children[0].clone());
                DefinitionError::ChildCount
            }
        };
        assert_eq!(valid(&d), Err(error), "mutation {mutation}");
    }
}

#[test]
fn branch_identity_forward_defaults_and_unowned_fields_are_checked_independently() {
    let mut d = definition();
    d.base.relations.push(relation(witness(0), parameter(1)));
    assert_eq!(valid(&d), Err(DefinitionError::BranchScope));
    d = definition();
    d.base.relations.push(relation(field(0), parameter(1)));
    assert_eq!(valid(&d), Err(DefinitionError::Field));
    d = definition();
    d.step.witnesses[0].default = Some(witness(0));
    assert_eq!(valid(&d), Err(DefinitionError::Unbound));
    d = definition();
    d.step.witnesses[0].default = Some(InductiveTerm::Field { root: 1, field: 0 });
    assert_eq!(valid(&d), Err(DefinitionError::Field));
    d = definition();
    d.step.witnesses[0].default = None;
    assert_eq!(valid(&d), Err(DefinitionError::Descent));
}

#[test]
fn defaults_are_ordered_bindings_and_never_replace_explicit_initialization() {
    let mut d = definition();
    d.step.witnesses.push(InductiveWitness {
        binder: InductiveBinder {
            name: "alias".into(),
            ty: LogicType::Address(1),
        },
        default: Some(witness(0)),
    });
    d.step.children[0][0] = witness(1);
    assert_eq!(valid(&d).unwrap().child_field, 0);
    d.step.witnesses.push(InductiveWitness {
        binder: InductiveBinder {
            name: "back".into(),
            ty: LogicType::Address(1),
        },
        default: Some(field(1)),
    });
    d.step.relations[0].left = witness(2);
    assert!(valid(&d).is_ok());
    d.step.children[0][2] = parameter(2);
    assert_eq!(valid(&d), Err(DefinitionError::Predecessor));
    d.step.children[0][2] = parameter(0);
    d.step.initialized.clear();
    assert_eq!(valid(&d), Err(DefinitionError::Initialization));
}

#[test]
fn definition_budgets_are_shared_and_never_turn_exhaustion_into_success() {
    let mut d = definition();
    for i in 4..64 {
        d.parameters.push(InductiveBinder {
            name: format!("p{i}"),
            ty: LogicType::Address(1),
        });
        d.step.children[0].push(parameter(i));
    }
    assert!(valid(&d).is_ok());
    d.parameters.push(InductiveBinder {
        name: "overflow".into(),
        ty: LogicType::Address(1),
    });
    assert_eq!(valid(&d), Err(DefinitionError::Budget));
    let mut d = definition();
    for _ in 0..91 {
        d.base.relations.push(relation(parameter(2), parameter(3)));
    }
    assert!(valid(&d).is_ok());
    d.base.relations.push(relation(parameter(2), parameter(3)));
    assert_eq!(valid(&d), Err(DefinitionError::Budget));
    let mut d = definition();
    for i in 0..16 {
        d.base.witnesses.push(InductiveWitness {
            binder: InductiveBinder {
                name: format!("w{i}"),
                ty: LogicType::Address(1),
            },
            default: Some(InductiveTerm::Null(1)),
        });
    }
    for i in 0..15 {
        d.step.witnesses.push(d.base.witnesses[i].clone());
    }
    assert!(valid(&d).is_ok());
    d.step.witnesses.push(d.base.witnesses[15].clone());
    assert_eq!(valid(&d), Err(DefinitionError::Budget));
    let mut budget = LogicBudget::default();
    budget.charge(MAX_SUBSTITUTION_NODES).unwrap();
    assert_eq!(
        definition().validate(&Schema, &mut budget),
        Err(DefinitionError::Budget)
    );
}

#[test]
fn address_terms_cannot_enter_finite_logic_or_become_resource_witnesses() {
    let expression = LogicExpression {
        nodes: vec![LogicNode {
            ty: LogicType::Address(1u32),
            kind: LogicNodeKind::Binder(LogicBinder::Parameter(0)),
        }],
        root: 0,
    };
    assert_eq!(
        expression.validate(
            &[LogicType::Address(1)],
            &[],
            &|_, _, _, _| None,
            &|_, _| None,
            &mut LogicBudget::default()
        ),
        Err(LogicError::TypeMismatch)
    );
    let mapped = expression.map_access(&mut |ty| Ok(ty + 10)).unwrap();
    assert_eq!(mapped.nodes[0].ty, LogicType::Address(11));
    let logic = PredicateLogic {
        existentials: vec![Existential {
            name: "address".into(),
            ty: LogicType::Address(1u32),
            default: None,
        }],
        ..Default::default()
    };
    assert_eq!(
        logic.validate(&[], &|_, _, _, _| None, &|_, _| None),
        Err(LogicError::TypeMismatch)
    );
    let arguments = WitnessArguments {
        inputs: vec![(
            LogicType::Address(1u32),
            WitnessInput::<u32, u32>::Opened {
                action: 0,
                holder: 0,
                binder: 0,
            },
        )],
        ..Default::default()
    };
    assert_eq!(
        arguments.validate_arguments(&PredicateLogic::default(), &mut LogicBudget::default()),
        Err(LogicError::TypeMismatch)
    );
}

fn scalar(branch: BranchId, ty: LogicType<u32>, kind: LogicNodeKind<u32>) -> InductiveTerm<u32> {
    InductiveTerm::Scalar {
        branch,
        expression: LogicExpression {
            nodes: vec![LogicNode { ty, kind }],
            root: 0,
        },
    }
}
fn mixed_definition() -> InductiveDefinition<u32> {
    let mut d = definition();
    d.parameters.push(InductiveBinder {
        name: "limit".into(),
        ty: LogicType::U64,
    });
    d.step.children[0].push(scalar(
        BranchId::Step,
        LogicType::U64,
        LogicNodeKind::Binder(LogicBinder::Parameter(4)),
    ));
    d.base.constraints.push(scalar(
        BranchId::Base,
        LogicType::Bool,
        LogicNodeKind::Bool(true),
    ));
    d.step.witnesses.push(InductiveWitness {
        binder: InductiveBinder {
            name: "value".into(),
            ty: LogicType::U64,
        },
        default: Some(scalar(
            BranchId::Step,
            LogicType::U64,
            LogicNodeKind::Observe {
                resource: 0,
                offset: 16,
                access: 2,
                time: ObservationTime::Current,
            },
        )),
    });
    d
}

#[test]
fn scalar_dags_reuse_type_checks_without_importing_resource_or_address_authority() {
    let original = mixed_definition();
    assert!(valid(&original).is_ok());
    for mutation in 0..12 {
        let mut d = original.clone();
        let mut term = scalar(BranchId::Step, LogicType::U64, LogicNodeKind::Word(1));
        let InductiveTerm::Scalar { branch, expression } = &mut term else {
            unreachable!()
        };
        match mutation {
            0 => *branch = BranchId::Base,
            1 => expression.nodes[0].ty = LogicType::Usize,
            2 => expression.nodes[0].kind = LogicNodeKind::Binder(LogicBinder::Parameter(0)),
            3 => expression.nodes[0].kind = LogicNodeKind::Binder(LogicBinder::Existential(1)), // own forward default
            4 => expression.nodes[0].kind = LogicNodeKind::Binder(LogicBinder::Existential(99)),
            5 => {
                expression.nodes[0].kind = LogicNodeKind::Resource {
                    resource: 0,
                    path: vec![],
                }
            }
            6 => {
                expression.nodes[0] = LogicNode {
                    ty: LogicType::Address(1),
                    kind: LogicNodeKind::Binder(LogicBinder::Parameter(0)),
                }
            }
            7 => expression.nodes[0].kind = LogicNodeKind::Add(0, 0),
            8 => expression.root = 99,
            9 => {
                expression.nodes.push(expression.nodes[0].clone());
                expression.root = 1;
            }
            10 => expression.nodes[0].kind = LogicNodeKind::Bool(true),
            _ => {
                expression.nodes[0] = LogicNode {
                    ty: LogicType::Resource(1),
                    kind: LogicNodeKind::Resource {
                        resource: 0,
                        path: vec![],
                    },
                }
            }
        }
        d.step.witnesses[1].default = Some(term);
        assert!(valid(&d).is_err(), "mutation {mutation}");
    }
    let mut d = original;
    d.step.children[0][4] = parameter(0);
    assert_eq!(valid(&d), Err(DefinitionError::AddressType));
    d.step.children[0][4] = scalar(BranchId::Base, LogicType::U64, LogicNodeKind::Word(1));
    assert_eq!(valid(&d), Err(DefinitionError::BranchScope));
}

#[test]
fn scalar_field_schema_scope_and_time_are_checked_independently() {
    for (base, offset, access, time) in [
        (1, 16, 2, ObservationTime::Current),
        (0, 17, 2, ObservationTime::Current),
        (0, 16, 1, ObservationTime::Current),
        (0, 16, 2, ObservationTime::Entry),
        (99, 16, 2, ObservationTime::Current),
    ] {
        let mut d = mixed_definition();
        d.step.witnesses[1].default = Some(scalar(
            BranchId::Step,
            LogicType::U64,
            LogicNodeKind::Observe {
                resource: base,
                offset,
                access,
                time,
            },
        ));
        assert_eq!(valid(&d), Err(DefinitionError::ScalarExpression));
    }
    let mut d = mixed_definition();
    let mut w = d.step.witnesses[1].clone();
    let Some(InductiveTerm::Scalar { branch, .. }) = &mut w.default else {
        unreachable!()
    };
    *branch = BranchId::Base;
    d.base.witnesses.push(w);
    assert_eq!(valid(&d), Err(DefinitionError::ScalarExpression));
    d.base.witnesses.clear();
    d.step.initialized.clear();
    assert_eq!(valid(&d), Err(DefinitionError::Initialization));
}

#[test]
fn scalar_constraints_use_the_combined_clause_and_shared_expression_budgets() {
    let mut d = mixed_definition();
    // One base address relation, one step address relation, owns/init/child.
    d.base.constraints =
        vec![scalar(BranchId::Base, LogicType::Bool, LogicNodeKind::Bool(true)); 91];
    assert!(valid(&d).is_ok());
    d.base.constraints.push(d.base.constraints[0].clone());
    assert_eq!(valid(&d), Err(DefinitionError::Budget));
    let mut d = mixed_definition();
    let expression = LogicExpression {
        nodes: (0..31)
            .map(|i| LogicNode {
                ty: LogicType::Bool,
                kind: if i == 0 {
                    LogicNodeKind::Bool(true)
                } else {
                    LogicNodeKind::Not(i - 1)
                },
            })
            .collect(),
        root: 30,
    };
    d.base.constraints = vec![
        InductiveTerm::Scalar {
            branch: BranchId::Base,
            expression
        };
        90
    ];
    assert!(valid(&d).is_ok());
    let mut budget = LogicBudget::default();
    budget.charge(2000).unwrap();
    assert_eq!(
        d.validate(&Schema, &mut budget),
        Err(DefinitionError::Budget)
    );
    d.step.constraints.push(scalar(
        BranchId::Step,
        LogicType::U64,
        LogicNodeKind::Word(1),
    ));
    assert_eq!(valid(&d), Err(DefinitionError::ScalarExpression));
}

#[test]
fn mapping_preserves_branch_identity_and_maps_null_and_observation_types() {
    let mut original = mixed_definition();
    original.guard.right = InductiveTerm::Null(1);
    original.base.witnesses.push(InductiveWitness {
        binder: InductiveBinder {
            name: "absent".into(),
            ty: LogicType::Address(2),
        },
        default: Some(InductiveTerm::Null(2)),
    });
    assert!(valid(&original).is_ok());
    let mapped = original
        .try_map_types(&mut |t| Ok::<_, &'static str>(t + 100))
        .unwrap();
    assert_eq!(mapped.guard.right, InductiveTerm::Null(101));
    assert_eq!(
        mapped.base.witnesses[0].default,
        Some(InductiveTerm::Null(102))
    );
    let unmapped = mapped
        .try_map_types(&mut |t| Ok::<_, &'static str>(t - 100))
        .unwrap();
    assert_eq!(unmapped, original);
    assert!(
        valid(&mapped).is_err(),
        "mapping is not a validation certificate"
    );
    assert_eq!(
        original.try_map_types(&mut |t| if t == 2 { Err("missing access") } else { Ok(t) }),
        Err("missing access")
    );
}

struct Observations {
    fields: std::cell::Cell<usize>,
    next_type: u32,
}
type Value = BranchValue<u32, u32, AddressValue<u32>>;
impl BranchObservations<u32, u32, AddressValue<u32>> for Observations {
    fn null(&self, _: u32) -> AddressValue<u32> {
        AddressValue::Null
    }
    fn address_equal(&self, a: &AddressValue<u32>, b: &AddressValue<u32>) -> Option<bool> {
        a.equality(*b)
    }
    fn address_field(&self, _: u32, field: u32) -> Result<Value, LogicError> {
        self.fields.set(self.fields.get() + 1);
        Ok(BranchValue::Address {
            pointee: if field == 0 { self.next_type } else { 1 },
            value: AddressValue::Null,
        })
    }
    fn scalar_field(
        &self,
        _: u32,
        _: u64,
        _: u32,
        _: ObservationTime,
    ) -> Result<TypedLogicValue<u32, u32, ()>, LogicError> {
        panic!("address-only fixture must never read a scalar field")
    }
}
fn address(value: AddressValue<u32>) -> Value {
    BranchValue::Address { pointee: 1, value }
}

#[test]
fn branch_guard_is_checked_before_observations_and_unknown_is_not_an_identity() {
    let d = definition();
    let observations = Observations {
        fields: 0.into(),
        next_type: 1,
    };
    let values = vec![address(AddressValue::Unknown); 4];
    assert_eq!(
        d.evaluate_branch(
            &Schema,
            BranchId::Step,
            &values,
            &[None],
            &observations,
            &mut LogicBudget::default()
        ),
        Err(BranchError::Guard)
    );
    assert_eq!(observations.fields.get(), 0);
    let values = vec![address(AddressValue::Null); 4];
    let base = d
        .evaluate_branch(
            &Schema,
            BranchId::Base,
            &values,
            &[],
            &observations,
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert!(base.child_arguments.is_none());
    assert_eq!(observations.fields.get(), 0);
}

#[test]
fn observation_types_and_supplied_defaults_cannot_be_forged() {
    let d = definition();
    let location = |offset| {
        address(AddressValue::Location {
            allocation: 1,
            offset,
        })
    };
    // Same allocation at different offsets proves the nonempty guard without
    // adding a rule that distinct allocation IDs imply distinct addresses.
    let values = vec![
        location(0),
        location(8),
        address(AddressValue::Null),
        location(0),
    ];
    let observations = Observations {
        fields: 0.into(),
        next_type: 2,
    };
    assert_eq!(
        d.evaluate_branch(
            &Schema,
            BranchId::Step,
            &values,
            &[None],
            &observations,
            &mut LogicBudget::default()
        ),
        Err(BranchError::Logic(LogicError::TypeMismatch))
    );
    let observations = Observations {
        fields: 0.into(),
        next_type: 1,
    };
    assert_eq!(
        d.evaluate_branch(
            &Schema,
            BranchId::Step,
            &values,
            &[Some(location(0))],
            &observations,
            &mut LogicBudget::default()
        ),
        Err(BranchError::Witness(0))
    );
    let result = d
        .evaluate_branch(
            &Schema,
            BranchId::Step,
            &values,
            &[None],
            &observations,
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(
        result.child_arguments.unwrap(),
        vec![
            address(AddressValue::Null),
            location(8),
            location(0),
            location(0)
        ]
    );
}

#[test]
fn branch_evaluation_spends_the_callers_budget_without_resetting_it() {
    let d = definition();
    let values = vec![address(AddressValue::Null); 4];
    let observations = Observations {
        fields: 0.into(),
        next_type: 1,
    };
    let mut budget = LogicBudget::default();
    let mut successes = 0;
    loop {
        match d.evaluate_branch(
            &Schema,
            BranchId::Base,
            &values,
            &[],
            &observations,
            &mut budget,
        ) {
            Ok(_) => successes += 1,
            Err(
                BranchError::Definition(DefinitionError::Budget)
                | BranchError::Logic(LogicError::Budget),
            ) => break,
            result => panic!("unexpected {result:?}"),
        }
        assert!(successes < MAX_SUBSTITUTION_NODES);
    }
    assert!(successes > 0);
    assert_eq!(observations.fields.get(), 0);
}

#[test]
fn held_step_observation_returns_values_without_proving_introduction_or_authority() {
    let d = definition();
    let observations = Observations {
        fields: 0.into(),
        next_type: 1,
    };
    let root = address(AddressValue::Location {
        allocation: 1,
        offset: 0,
    });
    let values = vec![
        root.clone(),
        address(AddressValue::Location {
            allocation: 1,
            offset: 8,
        }),
        address(AddressValue::Location {
            allocation: 2,
            offset: 0,
        }),
        address(AddressValue::Null),
    ];
    assert_eq!(
        d.observe_step_child(&Schema, &values, &observations, &mut LogicBudget::default())
            .unwrap(),
        vec![
            address(AddressValue::Null),
            values[1].clone(),
            root,
            address(AddressValue::Null)
        ]
    );
    // Field values alone cannot establish the predicate: this fixture's prev
    // relation is unproved. Elimination is authorized only by the resource layer.
    assert!(matches!(
        d.evaluate_branch(
            &Schema,
            BranchId::Step,
            &values,
            &[None],
            &observations,
            &mut LogicBudget::default()
        ),
        Err(BranchError::Relation(0))
    ));
    for root in [
        AddressValue::Location {
            allocation: 1,
            offset: 8,
        },
        AddressValue::Unknown,
    ] {
        let mut bad = values.clone();
        bad[0] = address(root);
        observations.fields.set(0);
        assert_eq!(
            d.observe_step_child(&Schema, &bad, &observations, &mut LogicBudget::default()),
            Err(BranchError::Guard)
        );
        assert_eq!(observations.fields.get(), 0);
    }
    let mut budget = LogicBudget::default();
    budget.charge(MAX_SUBSTITUTION_NODES).unwrap();
    assert!(
        d.observe_step_child(&Schema, &values, &observations, &mut budget)
            .is_err()
    );
    assert!(
        d.observe_step_child(
            &Schema,
            &values,
            &Observations {
                fields: 0.into(),
                next_type: 2
            },
            &mut LogicBudget::default()
        )
        .is_err()
    );
}
