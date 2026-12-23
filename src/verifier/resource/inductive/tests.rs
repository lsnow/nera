use super::*;
use crate::predicate_logic::{LogicBinder, LogicExpression, LogicNode, LogicNodeKind};
mod acceptance;
mod consume;
mod drain;
mod handoff;
mod membership;
mod recovery;
mod segment_drain;

pub(super) struct Fixture {
    pub(super) memory: VirMemorySchema,
    pub(super) definition: InductiveDefinition<VirMemoryAccess>,
    pub(super) state: ResourceState,
    pub(super) parameters: Vec<VirValue>,
    pub(super) head: PredicateBinding,
    pub(super) node: VirMemoryAccess,
    pub(super) raw: VirMemoryAccess,
}
fn p(i: u32) -> InductiveTerm<VirMemoryAccess> {
    InductiveTerm::Parameter(i)
}

fn relation(
    a: InductiveTerm<VirMemoryAccess>,
    b: InductiveTerm<VirMemoryAccess>,
) -> AddressRelation<VirMemoryAccess> {
    AddressRelation {
        left: a,
        right: b,
        equal: true,
    }
}
fn scalar_term(nodes: Vec<LogicNode<VirMemoryAccess>>) -> InductiveTerm<VirMemoryAccess> {
    InductiveTerm::Scalar {
        branch: BranchId::Step,
        expression: LogicExpression {
            root: nodes.len() as u32 - 1,
            nodes,
        },
    }
}
pub(super) fn fixture() -> Fixture {
    fixture_with_suffix("")
}
pub(super) fn fixture_with_suffix(suffix: &str) -> Fixture {
    let source = format!(
        "{}{}",
        "
        struct Node { value:u64, prev:ptr<Node>, next:ptr<Node>, }
        struct Carrier { item:Own<Node>, }
        predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
        fn main()->u64 { let carrier=alloc<Carrier>(1); free(carrier); return 0; }",
        suffix
    );
    let output = crate::analyze(&crate::SourceFile::from_text("branch.nera", source));
    let unit = output.vir().expect("finite fixture is admitted").as_unit();
    let memory = unit.memory.clone();
    let node = unit.specs.predicates()[0]
        .representation
        .as_ref()
        .unwrap()
        .as_finite()
        .unwrap()
        .resources[0]
        .pointee;
    let VirMemoryTypeKind::Struct { fields } = memory.kind(node.ty).unwrap() else {
        panic!()
    };
    let access = |i: usize| {
        let ty = memory.field(fields[i]).unwrap().ty;
        VirMemoryAccess::new(ty, memory.types[ty.index()].layout)
    };
    let word = access(0);
    let raw = access(1);
    let definition = InductiveDefinition {
        parameters: ["root", "end", "before", "last", "limit"]
            .into_iter()
            .enumerate()
            .map(|(i, name)| InductiveBinder {
                name: name.into(),
                ty: if i == 4 {
                    LogicType::U64
                } else {
                    LogicType::Address(node)
                },
            })
            .collect(),
        guard: relation(p(0), p(1)),
        base: InductiveBranch {
            relations: vec![relation(p(2), p(3))],
            ..Default::default()
        },
        step: InductiveBranch {
            witnesses: vec![
                InductiveWitness {
                    binder: InductiveBinder {
                        name: "next".into(),
                        ty: LogicType::Address(node),
                    },
                    default: Some(InductiveTerm::Field { root: 0, field: 2 }),
                },
                InductiveWitness {
                    binder: InductiveBinder {
                        name: "value".into(),
                        ty: LogicType::U64,
                    },
                    default: Some(scalar_term(vec![LogicNode {
                        ty: LogicType::U64,
                        kind: LogicNodeKind::Observe {
                            resource: 0,
                            offset: 0,
                            access: word,
                            time: ObservationTime::Current,
                        },
                    }])),
                },
            ],
            relations: vec![relation(InductiveTerm::Field { root: 0, field: 1 }, p(2))],
            constraints: vec![scalar_term(vec![
                LogicNode {
                    ty: LogicType::U64,
                    kind: LogicNodeKind::Binder(LogicBinder::Existential(1)),
                },
                LogicNode {
                    ty: LogicType::U64,
                    kind: LogicNodeKind::Binder(LogicBinder::Parameter(4)),
                },
                LogicNode {
                    ty: LogicType::Bool,
                    kind: LogicNodeKind::LessEqual(0, 1),
                },
            ])],
            owns: vec![p(0)],
            initialized: vec![p(0)],
            children: vec![vec![
                InductiveTerm::Witness {
                    branch: BranchId::Step,
                    index: 0,
                },
                p(1),
                p(0),
                p(3),
                p(4),
            ]],
        },
    };
    let id = AbstractAllocationId::new(0);
    let whole = ByteRange::new(0, 24).unwrap();
    let mut allocation = AbstractAllocation::new(crate::VirRegionId::new(0), 24, 8).unwrap();
    allocation.mark_initialized(whole).unwrap();
    allocation.mark_valid(whole).unwrap();
    allocation.record_scalar_content(
        ByteRange::new(0, 8).unwrap(),
        word,
        AbstractValue::U64(U64Interval::exact(42)),
    );
    for offset in [8, 16] {
        allocation.record_address_content(
            ByteRange::new(offset, offset + 8).unwrap(),
            raw,
            AbstractPointer::null(),
        );
    }
    let mut state = ResourceState::new();
    state.define_allocation(id, allocation).unwrap();
    let root = VirValue {
        id: VirValueId::new(0),
        ty: VirType::Pointer { access: node },
    };
    let head = PredicateBinding {
        pointer: root.id,
        permission: VirValueId::new(1),
    };
    let null = VirValue {
        id: VirValueId::new(2),
        ty: root.ty,
    };
    let word = VirValue {
        id: VirValueId::new(3),
        ty: VirType::U64,
    };
    state
        .define_value(
            root.id,
            AbstractValue::Pointer(
                AbstractPointer::new(
                    AbstractProvenance::Known(id),
                    U64Interval::exact(0),
                    GuaranteedAlignment::new(8).unwrap(),
                )
                .with_memory_access(Some(node)),
            ),
        )
        .unwrap();
    state
        .define_value(
            head.permission,
            AbstractValue::Permission(AbstractPermission::new(
                AbstractProvenance::Known(id),
                AbstractByteRange::Exact(whole),
                AccessPermission::Write,
                FreeCapability::Yes,
            )),
        )
        .unwrap();
    state
        .define_value(null.id, AbstractValue::Pointer(AbstractPointer::null()))
        .unwrap();
    state
        .define_value(word.id, AbstractValue::U64(U64Interval::exact(42)))
        .unwrap();
    Fixture {
        memory,
        definition,
        state,
        parameters: vec![root, null, null, root, word],
        head,
        node,
        raw,
    }
}
impl Fixture {
    fn check(
        &self,
        branch: BranchId,
        witnesses: &[Option<VirValue>],
        budget: &mut LogicBudget,
    ) -> Result<ActualBranchEvaluation, InductiveCheckError> {
        let before = self.state.clone();
        let result = check_branch(
            &self.state,
            &self.memory,
            &BranchRequest {
                definition: &self.definition,
                branch,
                parameters: &self.parameters,
                witnesses,
                head: (branch == BranchId::Step).then_some(self.head),
            },
            budget,
        );
        assert_eq!(
            self.state, before,
            "success and failure both leave the ledger intact"
        );
        result
    }
    fn step(&self) -> Result<ActualBranchEvaluation, InductiveCheckError> {
        self.check(BranchId::Step, &[None, None], &mut LogicBudget::default())
    }
}

#[test]
fn base_checks_guard_and_all_constraints_without_memory_or_authority() {
    let mut f = fixture();
    f.parameters[0] = f.parameters[1];
    f.parameters[3] = f.parameters[1];
    f.state.allocations.clear();
    f.state.values.remove(&f.head.permission);
    let result = f
        .check(BranchId::Base, &[], &mut LogicBudget::default())
        .unwrap();
    assert!(result.witnesses.is_empty());
    assert!(result.child_arguments.is_none());
    assert!(f.state.predicate_instances().is_empty());
    f.parameters[3] = VirValue {
        id: f.head.pointer,
        ty: VirType::Pointer { access: f.node },
    };
    assert_eq!(
        f.check(BranchId::Base, &[], &mut LogicBudget::default()),
        Err(InductiveCheckError::Branch(BranchError::Relation(0)))
    );
}

#[test]
fn base_request_does_not_establish_a_false_or_unknown_guard() {
    let mut f = fixture();
    f.parameters[3] = f.parameters[2];
    assert_eq!(
        f.check(BranchId::Base, &[], &mut LogicBudget::default()),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
    *f.state.value_mut(f.parameters[0].id).unwrap() = AbstractValue::Pointer(AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    ));
    assert_eq!(
        f.check(BranchId::Base, &[], &mut LogicBudget::default()),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
}

#[test]
fn step_observes_current_head_and_returns_ordered_typed_child_actuals_only() {
    let f = fixture();
    let result = f.step().unwrap();
    let child = result.child_arguments.unwrap();
    assert_eq!(child.len(), 5);
    assert!(matches!(child[0], BranchValue::Address { value, .. } if value.is_exact_null()));
    assert_eq!(child[0], child[1]);
    assert_eq!(child[2], child[3]);
    assert_eq!(
        child[4],
        actual(&f.state, f.parameters[4], LogicType::U64).unwrap()
    );
    assert_eq!(result.witnesses[1], child[4]);
    assert!(f.state.predicate_instances().is_empty());
    assert!(
        matches!(f.state.value(f.head.permission), Some(AbstractValue::Permission(p)) if p.availability() == PermissionAvailability::Available)
    );
}

#[test]
fn defaults_are_checked_and_do_not_override_explicit_or_missing_witnesses() {
    let mut f = fixture();
    assert_eq!(
        f.check(
            BranchId::Step,
            &[Some(f.parameters[0]), None],
            &mut LogicBudget::default()
        ),
        Err(InductiveCheckError::Branch(BranchError::Witness(0)))
    );
    assert!(
        f.check(
            BranchId::Step,
            &[Some(f.parameters[1]), Some(f.parameters[4])],
            &mut LogicBudget::default()
        )
        .is_ok()
    );
    // A non-projected scalar has no automatic value without an explicit input.
    f.definition.step.witnesses[1].default = None;
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Branch(BranchError::Witness(1)))
    );
    assert!(
        f.check(
            BranchId::Step,
            &[None, Some(f.parameters[4])],
            &mut LogicBudget::default()
        )
        .is_ok()
    );
    assert_eq!(
        f.check(
            BranchId::Step,
            &[None, Some(f.parameters[0])],
            &mut LogicBudget::default()
        ),
        Err(InductiveCheckError::Arguments)
    );
}

#[test]
fn scalar_relations_and_guard_reject_false_or_unknown_premises() {
    let mut f = fixture();
    for value in [U64Interval::exact(41), U64Interval::unknown()] {
        *f.state.value_mut(f.parameters[4].id).unwrap() = AbstractValue::U64(value);
        assert_eq!(
            f.step(),
            Err(InductiveCheckError::Branch(BranchError::Constraint(0)))
        );
    }
    *f.state.value_mut(f.parameters[1].id).unwrap() = AbstractValue::Pointer(AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    ));
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
    f.parameters[1] = f.parameters[0];
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
}

#[test]
fn head_preflight_rejects_missing_consumed_aliased_or_uninitialized_resources() {
    for mutation in 0..10 {
        let mut f = fixture();
        let id = AbstractAllocationId::new(0);
        let expected = match mutation {
            0 => {
                f.state.values.remove(&f.head.permission);
                PredicateError::MissingAuthority
            }
            1 => {
                let Some(AbstractValue::Permission(p)) = f.state.value_mut(f.head.permission)
                else {
                    panic!()
                };
                p.mark_consumed();
                PredicateError::MissingAuthority
            }
            2 => {
                f.state
                    .define_value(
                        VirValueId::new(9),
                        *f.state.value(f.head.permission).unwrap(),
                    )
                    .unwrap();
                PredicateError::AliasedAuthority
            }
            3 => {
                f.state.allocation_mut(id).unwrap().mark_dead();
                PredicateError::UnprovedRepresentation
            }
            4 => {
                f.state
                    .allocation_mut(id)
                    .unwrap()
                    .forget_initialization(ByteRange::new(0, 1).unwrap())
                    .unwrap();
                PredicateError::UnprovedRepresentation
            }
            5 => {
                f.state
                    .allocation_mut(id)
                    .unwrap()
                    .forget_validity(ByteRange::new(16, 24).unwrap())
                    .unwrap();
                PredicateError::UnprovedRepresentation
            }
            6 => {
                f.state
                    .loan_precision_losses
                    .insert(LoanPrecisionLoss::ActiveLoanBudget);
                PredicateError::Borrowed
            }
            7 => {
                *f.state.value_mut(f.head.pointer).unwrap() =
                    AbstractValue::Pointer(AbstractPointer::null());
                PredicateError::MissingAuthority
            }
            8 => {
                let Some(AbstractValue::Permission(p)) = f.state.value(f.head.permission).copied()
                else {
                    panic!()
                };
                *f.state.value_mut(f.head.permission).unwrap() = AbstractValue::Permission(
                    p.with_authority(PermissionAuthority::Loan(crate::VirLoanId::new(0))),
                );
                PredicateError::MissingAuthority
            }
            _ => {
                let Some(AbstractValue::Pointer(p)) = f.state.value_mut(f.head.pointer) else {
                    panic!()
                };
                p.alignment = GuaranteedAlignment::one();
                PredicateError::UnprovedRepresentation
            }
        };
        assert_eq!(
            f.step(),
            Err(InductiveCheckError::Resource(expected)),
            "mutation {mutation}"
        );
    }
}

#[test]
fn field_changes_invalidate_old_links_and_unknown_contents_do_not_become_defaults() {
    let mut f = fixture();
    assert!(f.step().is_ok());
    let Some(AbstractValue::Pointer(root)) = f.state.value(f.head.pointer).copied() else {
        panic!()
    };
    f.state
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .record_address_content(ByteRange::new(8, 16).unwrap(), f.raw, root);
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Branch(BranchError::Relation(0)))
    );
    let mut f = fixture();
    f.state
        .allocation_mut(AbstractAllocationId::new(0))
        .unwrap()
        .clear_address_contents();
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Branch(BranchError::Logic(
            LogicError::Unproved
        )))
    );
}

#[test]
fn independent_definition_types_arity_and_shared_budget_are_rechecked() {
    let mut f = fixture();
    f.parameters[0].ty = VirType::Pointer {
        access: VirMemoryAccess::core_u64(),
    };
    assert_eq!(f.step(), Err(InductiveCheckError::Arguments));
    let mut f = fixture();
    f.parameters.pop();
    assert_eq!(f.step(), Err(InductiveCheckError::Arguments));
    let mut f = fixture();
    f.definition
        .step
        .children
        .push(f.definition.step.children[0].clone());
    assert_eq!(
        f.step(),
        Err(InductiveCheckError::Definition(DefinitionError::ChildCount))
    );
    let f = fixture();
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert_eq!(
        f.check(BranchId::Step, &[None, None], &mut budget),
        Err(InductiveCheckError::Definition(DefinitionError::Budget))
    );
}
