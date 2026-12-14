use super::super::tests::{Fixture, fixture};
use super::*;

fn setup() -> (Fixture, InductiveResourceDefinition, EmptyEffect) {
    let mut f = fixture();
    f.parameters[0] = f.parameters[1];
    f.parameters[3] = f.parameters[1];
    let definition = InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    };
    let fold = EmptyEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![],
    };
    (f, definition, fold)
}
fn run(
    state: &ResourceState,
    f: &Fixture,
    d: &InductiveResourceDefinition,
    effect: EmptyEffect,
) -> Result<ResourceState, InductiveCheckError> {
    let before = state.clone();
    let result = transfer_empty(state, &f.memory, d, 0, &effect);
    assert_eq!(*state, before, "input and counters must be atomic");
    if let Ok(output) = &result {
        assert_eq!(output.allocations(), state.allocations());
        assert_eq!(output.values(), state.values());
        assert_eq!(output.loans, state.loans);
    }
    result
}
fn token(state: &ResourceState, holder: u32) -> InductiveInstanceId {
    state
        .empty_predicate_instance(PredicateHolder(holder))
        .unwrap()
        .id()
}
fn error(error: PredicateError) -> Result<ResourceState, InductiveCheckError> {
    Err(InductiveCheckError::Resource(error))
}

#[test]
fn empty_lifecycle_is_linear_and_creates_no_endpoint_authority() {
    let (f, d, fold) = setup();
    let closed = run(&f.state, &f, &d, fold.clone()).unwrap();
    let id = token(&closed, 0);
    assert_eq!(closed.predicate_instance_count(), 1);
    assert!(closed.predicate_instances().is_empty());
    assert_eq!(
        run(&closed, &f, &d, fold),
        error(PredicateError::HolderOccupied)
    );
    assert_eq!(
        run(
            &closed,
            &f,
            &d,
            EmptyEffect::Finish {
                holder: PredicateHolder(0),
                instance: id
            }
        ),
        error(PredicateError::OutstandingCleanup)
    );
    let moved = run(
        &closed,
        &f,
        &d,
        EmptyEffect::Move {
            source: PredicateHolder(0),
            destination: PredicateHolder(9),
            instance: id,
        },
    )
    .unwrap();
    assert!(moved.empty_predicate_instance(PredicateHolder(0)).is_none());
    assert_eq!(token(&moved, 9), id);
    assert_eq!(
        run(
            &moved,
            &f,
            &d,
            EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: id
            }
        ),
        error(PredicateError::MissingHolder)
    );
    let opened = run(
        &moved,
        &f,
        &d,
        EmptyEffect::Unfold {
            holder: PredicateHolder(9),
            instance: id,
        },
    )
    .unwrap();
    assert!(
        !opened
            .empty_predicate_instance(PredicateHolder(9))
            .unwrap()
            .is_folded()
    );
    assert_eq!(
        run(
            &opened,
            &f,
            &d,
            EmptyEffect::Unfold {
                holder: PredicateHolder(9),
                instance: id
            }
        ),
        error(PredicateError::AlreadyUnfolded)
    );
    assert_eq!(
        run(
            &opened,
            &f,
            &d,
            EmptyEffect::Move {
                source: PredicateHolder(9),
                destination: PredicateHolder(0),
                instance: id
            }
        ),
        error(PredicateError::OpenBoundary)
    );
    let refolded = run(
        &opened,
        &f,
        &d,
        EmptyEffect::Refold {
            holder: PredicateHolder(9),
            instance: id,
            parameters: f.parameters.clone(),
            witnesses: vec![],
        },
    )
    .unwrap();
    assert!(
        refolded
            .empty_predicate_instance(PredicateHolder(9))
            .unwrap()
            .is_folded()
    );
    let opened = run(
        &refolded,
        &f,
        &d,
        EmptyEffect::Unfold {
            holder: PredicateHolder(9),
            instance: id,
        },
    )
    .unwrap();
    let finished = run(
        &opened,
        &f,
        &d,
        EmptyEffect::Finish {
            holder: PredicateHolder(9),
            instance: id,
        },
    )
    .unwrap();
    assert_eq!(finished.predicate_instance_count(), 0);
    assert!(finished.check_predicate_boundary(&[]).is_ok());
    assert_eq!(
        run(
            &finished,
            &f,
            &d,
            EmptyEffect::Finish {
                holder: PredicateHolder(9),
                instance: id
            }
        ),
        error(PredicateError::MissingHolder)
    );
}

#[test]
fn equal_arguments_do_not_identify_tokens_and_reused_holders_reject_old_handles() {
    let (f, d, fold) = setup();
    let closed = run(&f.state, &f, &d, fold.clone()).unwrap();
    let old = token(&closed, 0);
    let second = run(
        &closed,
        &f,
        &d,
        EmptyEffect::Fold {
            holder: PredicateHolder(1),
            parameters: f.parameters.clone(),
            witnesses: vec![],
        },
    )
    .unwrap();
    assert_ne!(old, token(&second, 1));
    assert_eq!(
        run(
            &second,
            &f,
            &d,
            EmptyEffect::Unfold {
                holder: PredicateHolder(1),
                instance: old
            }
        ),
        error(PredicateError::InvalidBinding)
    );
    assert_eq!(
        run(
            &second,
            &f,
            &d,
            EmptyEffect::Move {
                source: PredicateHolder(0),
                destination: PredicateHolder(1),
                instance: old
            }
        ),
        error(PredicateError::HolderOccupied)
    );
    let opened = run(
        &closed,
        &f,
        &d,
        EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: old,
        },
    )
    .unwrap();
    let retired = run(
        &opened,
        &f,
        &d,
        EmptyEffect::Finish {
            holder: PredicateHolder(0),
            instance: old,
        },
    )
    .unwrap();
    let replacement = run(&retired, &f, &d, fold).unwrap();
    assert_ne!(token(&replacement, 0), old);
    assert_eq!(
        run(
            &replacement,
            &f,
            &d,
            EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: old
            }
        ),
        error(PredicateError::InvalidBinding)
    );
}

#[test]
fn refold_rechecks_frozen_actuals_definition_and_module() {
    let (f, d, fold) = setup();
    let closed = run(&f.state, &f, &d, fold.clone()).unwrap();
    let id = token(&closed, 0);
    let effect = EmptyEffect::Unfold {
        holder: PredicateHolder(0),
        instance: id,
    };
    assert_eq!(
        transfer_empty(&closed, &f.memory, &d, 1, &effect),
        error(PredicateError::PrivateRepresentation)
    );
    let mut wrong = d.clone();
    wrong.declaration = crate::VirPredicateId::new(8);
    assert_eq!(
        run(&closed, &f, &wrong, effect.clone()),
        error(PredicateError::WrongDeclaration)
    );
    let mut opened = run(&closed, &f, &d, effect).unwrap();
    *opened.value_mut(f.parameters[4].id).unwrap() = AbstractValue::U64(U64Interval::exact(43));
    assert_eq!(
        run(
            &opened,
            &f,
            &d,
            EmptyEffect::Refold {
                holder: PredicateHolder(0),
                instance: id,
                parameters: f.parameters.clone(),
                witnesses: vec![]
            }
        ),
        error(PredicateError::InvalidBinding)
    );
    let mut exhausted = f.state.clone();
    exhausted.next_predicate_scope = u64::MAX;
    assert_eq!(run(&exhausted, &f, &d, fold), error(PredicateError::Budget));
}

#[test]
fn finite_and_empty_instances_share_holder_space_and_budget() {
    let (f, d, fold) = setup();
    let finite = PredicateDefinition::new(
        crate::VirPredicateId::new(2),
        0,
        vec![PredicateResourceShape {
            size_bytes: 24,
            initialized: vec![ByteRange::new(0, 24).unwrap()],
        }],
    )
    .unwrap();
    let finite_fold = PredicateEffect::Fold {
        holder: PredicateHolder(0),
        bindings: vec![f.head],
    };
    let empty = run(&f.state, &f, &d, fold.clone()).unwrap();
    assert_eq!(
        transfer_predicate(&empty, &finite, 0, &finite_fold),
        Err(PredicateError::HolderOccupied)
    );
    let mut state = transfer_predicate(&f.state, &finite, 0, &finite_fold)
        .unwrap()
        .output;
    assert_eq!(
        run(&state, &f, &d, fold),
        error(PredicateError::HolderOccupied)
    );
    for holder in 1..MAX_PREDICATE_INSTANCES {
        state = run(
            &state,
            &f,
            &d,
            EmptyEffect::Fold {
                holder: PredicateHolder(holder as u32),
                parameters: f.parameters.clone(),
                witnesses: vec![],
            },
        )
        .unwrap();
    }
    assert_eq!(state.predicate_instance_count(), MAX_PREDICATE_INSTANCES);
    assert_eq!(
        run(
            &state,
            &f,
            &d,
            EmptyEffect::Fold {
                holder: PredicateHolder(999),
                parameters: f.parameters.clone(),
                witnesses: vec![]
            }
        ),
        error(PredicateError::Budget)
    );
    // A relabel at full capacity needs no new instance. Neither partition
    // may overwrite the other, even as part of a larger transaction.
    let before = state.clone();
    let destination = PredicateHolder(999);
    let move_finite = PredicateEffect::Move {
        source: PredicateHolder(0),
        destination,
    };
    let move_empty = EmptyEffect::Move {
        source: PredicateHolder(1),
        destination,
        instance: token(&state, 1),
    };
    let rejected = state.try_update(|candidate| {
        let evidence = transfer_predicate(candidate, &finite, 0, &move_finite)?;
        check_predicate_evidence(candidate, &evidence)?;
        *candidate = evidence.output;
        candidate
            .try_replace(|s| run(s, &f, &d, move_empty.clone()))
            .map_err(PredicateError::from)
    });
    assert_eq!(rejected, Err(PredicateError::HolderOccupied));
    assert_eq!(state, before);
    let relocated = run(&state, &f, &d, move_empty).unwrap();
    assert_eq!(token(&relocated, 999), token(&state, 1));
    assert_eq!(relocated.next_predicate_scope, state.next_predicate_scope);
    assert_eq!(relocated.predicates.finite, state.predicates.finite);
    assert_eq!(
        transfer_predicate(&relocated, &finite, 0, &move_finite),
        Err(PredicateError::HolderOccupied)
    );
    // The finite path uses the same total before inspecting the new binding.
    assert_eq!(
        transfer_predicate(
            &state,
            &finite,
            0,
            &PredicateEffect::Fold {
                holder: PredicateHolder(999),
                bindings: vec![]
            }
        ),
        Err(PredicateError::Budget)
    );
}

#[test]
fn cfg_projection_keeps_obligations_and_unsupported_boundaries_fail_closed() {
    let (f, d, fold) = setup();
    let closed = run(&f.state, &f, &d, fold).unwrap();
    let projected = closed.project_cfg_edge(&[]);
    assert_eq!(
        projected.empty_predicate_instance(PredicateHolder(0)),
        closed.empty_predicate_instance(PredicateHolder(0))
    );
    assert_eq!(
        projected.check_predicate_boundary(&[]),
        Err(PredicateError::OutstandingCleanup)
    );
    assert_eq!(
        projected.check_predicate_boundary(&[PredicateHolder(0)]),
        Err(PredicateError::OutstandingCleanup)
    );
    assert!(matches!(
        enter_predicate_call(&closed, &[]),
        Err(PredicateError::UnsupportedStorage)
    ));
    assert_eq!(closed.join(&closed).unwrap(), closed);
    assert!(closed.widen(&closed).is_err());
    assert!(!ResourceState::new().inherit_loop_predicate_frame(
        &closed,
        &BTreeSet::new(),
        &BTreeSet::new()
    ));
}

#[test]
fn allocation_slot_reuse_cannot_rebind_empty_snapshots_but_cleanup_survives() {
    let (mut f, d, _) = setup();
    let root = VirValue {
        id: f.head.pointer,
        ty: VirType::Pointer { access: f.node },
    };
    f.parameters[0] = root;
    f.parameters[1] = root;
    let fold = EmptyEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![],
    };
    let closed = run(&f.state, &f, &d, fold).unwrap();
    for direct in [false, true] {
        let mut state = closed.clone();
        let id = token(&state, 0);
        let allocation = AbstractAllocationId::new(0);
        state.allocation_mut(allocation).unwrap().mark_dead();
        if direct {
            state.allocations.remove(&allocation);
            state
                .define_allocation(allocation, AbstractAllocation::new_local(24, 8).unwrap())
                .unwrap();
        } else {
            state
                .introduce_allocation_instance(
                    allocation,
                    AbstractAllocation::new_local(24, 8).unwrap(),
                )
                .unwrap();
        }
        *state.value_mut(root.id).unwrap() = *f.state.value(root.id).unwrap();
        let opened = run(
            &state,
            &f,
            &d,
            EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: id,
            },
        )
        .unwrap();
        assert_eq!(
            run(
                &opened,
                &f,
                &d,
                EmptyEffect::Refold {
                    holder: PredicateHolder(0),
                    instance: id,
                    parameters: f.parameters.clone(),
                    witnesses: vec![]
                }
            ),
            error(PredicateError::InvalidBinding)
        );
        let finished = run(
            &opened,
            &f,
            &d,
            EmptyEffect::Finish {
                holder: PredicateHolder(0),
                instance: id,
            },
        )
        .unwrap();
        assert_eq!(finished.predicate_instance_count(), 0);
    }
}

#[test]
fn actual_cfg_calls_and_returns_report_empty_package_obligations() {
    let (f, d, fold) = setup();
    let closed = run(&f.state, &f, &d, fold).unwrap();
    let input = closed.project_cfg_edge(&[]);
    // A refuted call stops that path; inspect return on a separate program.
    for (function_exit, text) in [
        (
            false,
            "fn main()->u64 { return answer(); } fn answer()->u64 { return 42; }",
        ),
        (true, "fn main()->u64 { return 42; }"),
    ] {
        let source = crate::SourceFile::from_text("empty-exit.nera", text);
        let output = crate::analyze(&source);
        let unit = output.vir().unwrap().resolve().unwrap();
        let report = crate::analyze_function_cfg_with_entry(
            &unit,
            crate::VirFunctionId::new(0),
            &input,
            Default::default(),
        )
        .unwrap();
        assert!(report.obligations().iter().any(|o| {
            matches!(o.obligation().kind(), crate::ResourceObligationKind::PredicateBoundaryRestored { holder: 0, function_exit: found } if found == function_exit)
                && o.obligation().status() == crate::ObligationStatus::Refuted
        }), "missing boundary {function_exit}: {:?}", report.obligations());
        assert!(
            report.returns().is_empty(),
            "a refuted boundary must not publish a successful return"
        );
        assert_eq!(
            report
                .function_entry_state()
                .empty_predicate_instance(PredicateHolder(0)),
            input.empty_predicate_instance(PredicateHolder(0))
        );
    }
}

#[test]
fn false_guards_unknown_captures_and_schema_corruption_do_not_create_instances() {
    let (mut f, d, _) = setup();
    f.parameters[0] = VirValue {
        id: f.head.pointer,
        ty: VirType::Pointer { access: f.node },
    };
    let fold = EmptyEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![],
    };
    assert_eq!(
        run(&f.state, &f, &d, fold),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
    let (mut f, d, fold) = setup();
    *f.state.value_mut(f.parameters[4].id).unwrap() = AbstractValue::U64(U64Interval::unknown());
    // A base guard can be true while a public argument has no stable snapshot.
    assert_eq!(
        run(&f.state, &f, &d, fold.clone()),
        Err(InductiveCheckError::Arguments)
    );
    let mut bad = d.clone();
    bad.body.base.owns.push(InductiveTerm::Parameter(0));
    assert_eq!(
        run(&f.state, &f, &bad, fold),
        Err(InductiveCheckError::Definition(
            DefinitionError::BaseResources
        ))
    );
    assert_eq!(f.state.predicate_instance_count(), 0);
}

#[test]
fn symbolic_empty_endpoints_require_the_same_history_and_keep_no_authority() {
    let (mut f, d, _) = setup();
    let end = f.parameters[1];
    *f.state.value_mut(end.id).unwrap() = AbstractValue::Pointer(AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    ));
    f.state
        .seed_address_origins(crate::VirFunctionId::new(0), &[end.id]);
    let alias = VirValue {
        id: VirValueId::new(30),
        ty: end.ty,
    };
    f.state
        .define_value(alias.id, *f.state.value(end.id).unwrap())
        .unwrap();
    f.parameters[0] = alias;
    let fold = EmptyEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![],
    };
    let closed = run(&f.state, &f, &d, fold).unwrap();
    let id = token(&closed, 0);
    let opened = run(
        &closed,
        &f,
        &d,
        EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: id,
        },
    )
    .unwrap();
    let refold = EmptyEffect::Refold {
        holder: PredicateHolder(0),
        instance: id,
        parameters: f.parameters.clone(),
        witnesses: vec![],
    };
    run(&opened, &f, &d, refold.clone()).unwrap();
    let mut changed = opened.clone();
    *changed.value_mut(alias.id).unwrap() = AbstractValue::Pointer(AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    ));
    assert_eq!(
        run(&changed, &f, &d, refold),
        Err(InductiveCheckError::Branch(BranchError::Guard))
    );
    // The same shape with a different history may prove its own base, but
    // cannot refold the old package using new endpoint arguments.
    changed.seed_address_origins(crate::VirFunctionId::new(0), &[alias.id]);
    let parameters = f
        .parameters
        .iter()
        .map(|p| if p.ty == alias.ty { alias } else { *p })
        .collect();
    assert_eq!(
        run(
            &changed,
            &f,
            &d,
            EmptyEffect::Refold {
                holder: PredicateHolder(0),
                instance: id,
                parameters,
                witnesses: vec![],
            }
        ),
        error(PredicateError::InvalidBinding)
    );
    run(
        &opened,
        &f,
        &d,
        EmptyEffect::Finish {
            holder: PredicateHolder(0),
            instance: id,
        },
    )
    .unwrap();
}
