use super::*;
const SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/inductive-open.nera"
));

pub(super) fn opened() -> (ResourceState, InductiveResourceDefinition, InductiveAction) {
    opened_branch(SOURCE, BranchId::Step)
}

fn opened_branch(
    source: &str,
    branch: BranchId,
) -> (ResourceState, InductiveResourceDefinition, InductiveAction) {
    let output = crate::analyze(&crate::SourceFile::from_text("opaque.nera", source));
    let program = output.vir().unwrap().resolve().unwrap();
    let cfg = crate::analyze_function_cfg(&program, crate::VirFunctionId::new(1)).unwrap();
    assert!(cfg.all_obligations_proven());
    let state = cfg
        .blocks()
        .values()
        .flat_map(|b| b.instruction_states().unwrap())
        .find(|s| {
            s.predicates.inductive.values().any(
                |p| matches!(&p.construction, Construction::OpaqueOpen(o) if o.branch == branch),
            )
        })
        .unwrap()
        .clone();
    let (holder, parent) = state.predicates.inductive.iter().next().unwrap();
    let head = parent.construction.carrier().unwrap().binding.unwrap();
    let request = output
        .vir()
        .unwrap()
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .find_map(|a| {
            if a.location.function() != crate::VirFunctionId::new(1) {
                return None;
            }
            let crate::VirPredicateActionKind::Inductive(r) = &a.kind else {
                return None;
            };
            if r.head()
                .is_none_or(|h| h.pointer != head.pointer || h.permission != head.permission)
            {
                return None;
            }
            matches!(
                r.kind,
                crate::InductivePredicateActionKind::Fold {
                    carrier: crate::InductivePredicateCarrier::Opaque { .. },
                    ..
                }
            )
            .then_some(r)
        })
        .unwrap();
    let parameters = request
        .parameters
        .iter()
        .zip(&parent.definition.body.parameters)
        .map(|(id, p)| VirValue {
            id: *id,
            ty: match p.ty {
                LogicType::Address(access) => VirType::Pointer { access },
                LogicType::Bool => VirType::Bool,
                _ => VirType::U64,
            },
        })
        .collect();
    let action = InductiveAction {
        holder: *holder,
        parameters,
        kind: InductiveActionKind::Fold {
            carrier: ActionCarrier::Opaque {
                head: parent.construction.carrier().unwrap().binding.unwrap(),
                tail: match request.kind {
                    crate::InductivePredicateActionKind::Fold {
                        carrier: crate::InductivePredicateCarrier::Opaque { tail, .. },
                        ..
                    } => tail.map(PredicateHolder),
                    _ => unreachable!(),
                },
            },
            witnesses: vec![],
        },
    };
    let definition = parent.definition.clone();
    (state, definition, action)
}

#[test]
fn empty_opening_preserves_uninitialized_heap_and_consumed_permission() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/verify/inductive-empty-call.nera"
    ));
    let (state, definition, action) = opened_branch(source, BranchId::Base);
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::OpaqueOpen(opening) = &parent.construction else {
        panic!()
    };
    let head = opening.carrier.binding.unwrap();
    assert_eq!(opening.original, opening.exposed);
    assert_eq!(
        state.allocation(opening.carrier.allocation),
        Some(&opening.original)
    );
    assert_eq!(
        state.value(head.permission),
        Some(&AbstractValue::Permission(
            opening
                .carrier
                .permission
                .with_availability(PermissionAvailability::Consumed)
        ))
    );
    assert_eq!(state.predicates.inductive.len(), 1);
    assert!(state.predicates.sealed_inductive.is_empty());
    let restored = transfer_action(
        &state,
        &parent.memory,
        &definition,
        definition.module,
        &action,
    )
    .unwrap();
    assert_eq!(
        restored.allocation(opening.carrier.allocation),
        Some(&opening.original)
    );
    assert_eq!(restored.predicates.inductive[&action.holder].id, parent.id);
    closed::check(
        &restored,
        &restored.predicates.inductive[&action.holder],
        &mut LogicBudget::default(),
    )
    .unwrap();
    for permission in [
        read_permission(&opening.carrier),
        opening.carrier.permission,
    ] {
        let mut forged = state.clone();
        forged
            .values
            .insert(head.permission, AbstractValue::Permission(permission));
        let snapshot = forged.clone();
        assert!(
            transfer_action(
                &forged,
                &parent.memory,
                &definition,
                definition.module,
                &action
            )
            .is_err()
        );
        assert_eq!(forged, snapshot);
    }
}

#[test]
fn opaque_refold_restores_original_heap_identity_without_materializing_a_tail() {
    let (state, definition, action) = opened();
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::OpaqueOpen(opening) = &parent.construction else {
        panic!()
    };
    let head = opening.carrier.binding.unwrap();
    assert_eq!(
        state.value(head.permission),
        Some(&AbstractValue::Permission(opening.permission()))
    );
    assert!(opening.writable);
    assert_eq!(state.predicates.inductive.len(), 2);
    assert!(state.predicates.sealed_inductive.is_empty());
    assert!(
        state.join(&state).is_err(),
        "open views cannot cross package joins"
    );
    let snapshot = state.clone();
    let restored = transfer_action(
        &state,
        &parent.memory,
        &definition,
        definition.module,
        &action,
    )
    .unwrap();
    assert_eq!(state, snapshot);
    assert_eq!(
        restored.allocation(opening.carrier.allocation),
        Some(&opening.original)
    );
    let returned = &restored.predicates.inductive[&action.holder];
    assert_eq!(returned.id, parent.id);
    assert_eq!(returned.arguments, parent.arguments);
    assert!(returned.folded && returned.opening.is_none());
    assert!(matches!(returned.construction, Construction::Opaque(_)));
    closed::check(&restored, returned, &mut LogicBudget::default()).unwrap();
    assert!(
        transfer_action(
            &restored,
            &parent.memory,
            &definition,
            definition.module,
            &action
        )
        .is_err()
    );
}

#[test]
fn opaque_opening_budget_failures_do_not_restore_authority() {
    let (opened, definition, action) = opened();
    let parent = &opened.predicates.inductive[&action.holder];
    let closed = transfer_action(
        &opened,
        &parent.memory,
        &definition,
        definition.module,
        &action,
    )
    .unwrap();
    for exhausted_ids in [false, true] {
        let mut state = closed.clone();
        let mut budget = LogicBudget::default();
        if exhausted_ids {
            state.next_predicate_scope = u64::MAX;
        } else {
            budget
                .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
                .unwrap();
        }
        let parent = &state.predicates.inductive[&action.holder];
        let head = parent.construction.carrier().unwrap().binding.unwrap();
        let snapshot = state.clone();
        let result = transfer(
            &state,
            parent,
            action.holder,
            head,
            match action.kind {
                InductiveActionKind::Fold {
                    carrier: ActionCarrier::Opaque { tail, .. },
                    ..
                } => tail,
                _ => unreachable!(),
            },
            &action.parameters,
            true,
            &mut budget,
        );
        if exhausted_ids {
            assert_eq!(
                result,
                Err(InductiveCheckError::Resource(PredicateError::Budget))
            );
        } else {
            assert!(result.is_err());
        }
        assert_eq!(state, snapshot);
    }
}

#[test]
fn opaque_refold_rejects_changed_heap_authority_and_extra_aliases_atomically() {
    let (state, definition, action) = opened();
    let parent = &state.predicates.inductive[&action.holder];
    let head = parent.construction.carrier().unwrap();
    let binding = head.binding.unwrap();
    for fault in 0..7 {
        let mut bad = state.clone();
        match fault {
            0 => {
                bad.values.remove(&binding.permission);
            }
            1 => {
                bad.values.insert(
                    binding.permission,
                    AbstractValue::Permission(head.permission),
                );
            }
            2 => {
                bad.values.insert(
                    binding.permission,
                    AbstractValue::Permission(
                        read_permission(head).with_availability(PermissionAvailability::Consumed),
                    ),
                );
            }
            3 => {
                bad.values.insert(
                    VirValueId::new(999),
                    AbstractValue::Permission(read_permission(head)),
                );
            }
            4 => {
                bad.allocation_mut(head.allocation)
                    .unwrap()
                    .mark_uninitialized(ByteRange::new(0, 8).unwrap())
                    .unwrap();
            }
            5 => {
                bad.predicates
                    .inductive
                    .get_mut(&action.holder)
                    .unwrap()
                    .stale = true;
            }
            6 => {
                bad.predicates
                    .inductive
                    .get_mut(&action.holder)
                    .unwrap()
                    .opening
                    .as_mut()
                    .unwrap()
                    .tail = cleanup::TailReceipt::Finished;
            }
            _ => unreachable!(),
        }
        let snapshot = bad.clone();
        assert!(
            transfer_action(
                &bad,
                &parent.memory,
                &definition,
                definition.module,
                &action
            )
            .is_err(),
            "fault {fault}"
        );
        assert_eq!(bad, snapshot);
    }
}

#[test]
fn writable_restoration_checks_every_heap_fact_and_snapshot_atomically() {
    let (state, definition, action) = opened();
    let parent = &state.predicates.inductive[&action.holder];
    let Construction::OpaqueOpen(opening) = &parent.construction else {
        panic!()
    };
    let mut actual = opening.exposed.clone();
    actual.initialization_revision = actual.initialization_revision.map(|r| r + 1);
    assert!(opening.restored(&actual));
    for fault in 0..6 {
        let mut bad = actual.clone();
        match fault {
            0 => bad.initialization_revision = None,
            1 => bad.initialization_revision = Some(0),
            2 => bad.clear_address_contents(),
            3 => bad.set_liveness(LivenessState::Dead),
            4 => bad.forget_validity(ByteRange::new(0, 8).unwrap()).unwrap(),
            _ => bad
                .mark_uninitialized(ByteRange::new(0, 8).unwrap())
                .unwrap(),
        }
        assert!(!opening.restored(&bad), "fault {fault}");
    }
    let shape = definition
        .body
        .validate(
            &crate::vir::inductive_schema::Schema(&parent.memory),
            &mut LogicBudget::default(),
        )
        .unwrap();
    // Exhaust after preflight and the first captured field. No partly seeded
    // allocation may survive, even though the first cell was valid.
    let mut allocation = opening.original.clone();
    let whole = ByteRange::new(0, allocation.size_bytes()).unwrap();
    allocation.mark_initialized(whole).unwrap();
    allocation.mark_valid(whole).unwrap();
    let before = allocation.clone();
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - 3)
        .unwrap();
    assert!(
        contents::capture(
            &mut allocation,
            &parent.memory,
            shape.pointee,
            opening.carrier.allocation,
            10,
            &mut budget
        )
        .is_err()
    );
    assert_eq!(allocation, before);
}
