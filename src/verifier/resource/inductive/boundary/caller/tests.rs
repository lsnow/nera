use super::*;

fn empty_input() -> (
    ResourceState,
    InductiveResourceDefinition,
    Vec<VirValue>,
    PredicateBinding,
) {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-empty-call.nera"
    ));
    let output = crate::analyze(&crate::SourceFile::from_text("empty-call.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let report = crate::verify_program(&program, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = &program.runtime().functions[0];
    let cfg = report.functions()[&main.id].cfg();
    let (block, index, args) = main
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .enumerate()
                .filter_map(move |(i, s)| match &s.instruction {
                    crate::VirInstruction::Call { arguments, .. } => Some((b, i, arguments)),
                    _ => None,
                })
        })
        .last()
        .unwrap();
    let state = cfg.blocks()[&block.id].instruction_states().unwrap()[index - 1].clone();
    let package = state.predicates.inductive.values().next().unwrap();
    assert!(matches!(package.construction, Construction::Base));
    let definition = package.definition.clone();
    let access = match definition.body.parameters[0].ty {
        LogicType::Address(a) => a,
        _ => panic!(),
    };
    let parameters = vec![
        VirValue {
            id: args[0],
            ty: VirType::Pointer { access },
        },
        VirValue {
            id: args[2],
            ty: VirType::Pointer { access },
        },
        VirValue {
            id: args[3],
            ty: VirType::U64,
        },
    ];
    (
        state,
        definition,
        parameters,
        PredicateBinding {
            pointer: args[0],
            permission: args[1],
        },
    )
}

#[test]
fn exhausted_call_snapshot_stays_unknown_and_leaves_the_ledger_intact() {
    let (state, definition, parameters, head) = empty_input();
    let before = state.clone();
    let memory = &state.predicates.inductive.values().next().unwrap().memory;
    let mut budget = LogicBudget::default();
    budget.charge(budget.remaining()).unwrap();
    let error =
        prepare_call(&state, memory, &definition, &parameters, head, &mut budget).unwrap_err();
    let obligation = crate::ResourceObligation::predicate(
        crate::ResourceObligationKind::PredicateInterfaceValid {
            predicate: definition.declaration,
            ensures: false,
        },
        Err(error.into()),
        crate::ByteSpan::new(0, 1).unwrap(),
    );
    assert_eq!(obligation.status(), crate::ObligationStatus::Unknown);
    assert_eq!(
        obligation.failure(),
        Some(crate::ResourceFailure::Predicate(PredicateError::Budget))
    );
    assert!(
        obligation
            .describe(String::new())
            .contains("budget exhausted")
    );
    assert_eq!(state, before);
}

#[test]
fn empty_call_transfers_only_the_existing_endpoint_owner_once() {
    let (state, definition, parameters, head) = empty_input();
    let (&holder, package) = state.predicates.inductive.iter().next().unwrap();
    let snapshot = state.clone();
    let prepared = prepare_call(
        &state,
        &package.memory,
        &definition,
        &parameters,
        head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    assert_eq!(state, snapshot);
    assert!(prepared.hidden.is_empty());
    assert_eq!(prepared.abi_view().predicates.len(), 0);
    let endpoint = prepared.head.clone();
    let result = PredicateBinding {
        pointer: VirValueId::new(9000),
        permission: VirValueId::new(9001),
    };
    let returned = prepared
        .return_unchanged(result, &mut LogicBudget::default())
        .unwrap();
    assert_eq!(returned.predicates.inductive[&holder], *package);
    assert_eq!(returned.allocations, state.allocations);
    assert_eq!(
        returned.value(head.permission),
        Some(&AbstractValue::Permission(
            endpoint
                .permission
                .with_availability(PermissionAvailability::Consumed)
        ))
    );
    assert_eq!(
        returned.value(result.permission),
        Some(&AbstractValue::Permission(endpoint.permission))
    );
    assert!(
        prepare_call(
            &returned,
            &package.memory,
            &definition,
            &parameters,
            head,
            &mut LogicBudget::default()
        )
        .is_err(),
        "old ABI carrier cannot be reused"
    );
}

#[test]
fn empty_call_rejects_missing_or_conflicting_owner_and_ambiguous_package() {
    let (state, definition, parameters, head) = empty_input();
    let (&holder, package) = state.predicates.inductive.iter().next().unwrap();
    let Some(AbstractValue::Permission(permission)) = state.value(head.permission).copied() else {
        panic!()
    };
    for fault in 0..7 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.values.remove(&head.permission);
            }
            1 => {
                bad.values.insert(
                    head.permission,
                    AbstractValue::Permission(
                        permission.with_availability(PermissionAvailability::Consumed),
                    ),
                );
            }
            2 => {
                bad.values
                    .insert(VirValueId::new(9000), AbstractValue::Permission(permission));
            }
            3 => {
                bad.predicates.inductive.get_mut(&holder).unwrap().stale = true;
            }
            4 => {
                bad.predicates.inductive.remove(&holder);
            }
            5 => {
                let mut duplicate = package.clone();
                duplicate.id = InductiveInstanceId(bad.next_predicate_scope);
                bad.next_predicate_scope += 1;
                bad.predicates
                    .inductive
                    .insert(PredicateHolder(9000), duplicate);
            }
            6 => {
                bad.values.insert(
                    head.pointer,
                    AbstractValue::Pointer(AbstractPointer::null()),
                );
            }
            _ => unreachable!(),
        }
        let snapshot = bad.clone();
        assert!(
            prepare_call(
                &bad,
                &package.memory,
                &definition,
                &parameters,
                head,
                &mut LogicBudget::default()
            )
            .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, snapshot);
    }
}
