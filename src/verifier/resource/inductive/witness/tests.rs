use super::super::tests::{Fixture, fixture};
use super::*;

fn definition(f: &Fixture) -> InductiveResourceDefinition {
    InductiveResourceDefinition {
        declaration: crate::VirPredicateId::new(7),
        module: 0,
        body: f.definition.clone(),
    }
}
fn token(state: &ResourceState, holder: u32) -> InductiveInstanceId {
    state
        .inductive_predicate_instance(PredicateHolder(holder))
        .unwrap()
        .id()
}
fn tail(f: &Fixture, d: &InductiveResourceDefinition) -> ResourceState {
    let mut parameters = f.parameters.clone();
    parameters[0] = parameters[1];
    parameters[2] = parameters[3];
    transfer_empty(
        &f.state,
        &f.memory,
        d,
        0,
        &EmptyEffect::Fold {
            holder: PredicateHolder(0),
            parameters,
            witnesses: vec![],
        },
    )
    .unwrap()
}
fn fold(
    f: &Fixture,
    d: &InductiveResourceDefinition,
    s: &ResourceState,
    witnesses: Vec<Option<VirValue>>,
) -> ResourceState {
    transfer_step(
        s,
        &f.memory,
        d,
        0,
        &StepEffect::Fold {
            holder: PredicateHolder(1),
            parameters: f.parameters.clone(),
            witnesses,
            head: f.head,
            tail: PredicateHolder(0),
            tail_instance: token(s, 0),
        },
    )
    .unwrap()
}
fn open_effect(f: &Fixture, s: &ResourceState) -> StepEffect {
    StepEffect::Unfold {
        holder: PredicateHolder(1),
        instance: token(s, 1),
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    }
}
fn reference(state: &ResourceState, holder: u32, binder: u32) -> InductiveWitnessReference {
    let instance = state
        .inductive_predicate_instance(PredicateHolder(holder))
        .unwrap();
    let branch = instance.branch().unwrap();
    let body = match branch {
        BranchId::Base => &instance.definition.body.base,
        BranchId::Step => &instance.definition.body.step,
    };
    InductiveWitnessReference {
        holder: PredicateHolder(holder),
        instance: instance.id(),
        opening: state.inductive_opening(PredicateHolder(holder)).unwrap(),
        branch,
        binder,
        ty: body.witnesses[binder as usize].binder.ty,
    }
}
fn read(
    s: &ResourceState,
    f: &Fixture,
    d: &InductiveResourceDefinition,
    r: InductiveWitnessReference,
) -> Result<ActualBranchValue, InductiveCheckError> {
    let before = s.clone();
    let result = s.opened_inductive_witness(&f.memory, d, 0, r, &mut LogicBudget::default());
    assert_eq!(
        *s, before,
        "reading ghost values cannot change permissions, holders or heap"
    );
    result
}
fn word(value: ActualBranchValue) -> u64 {
    let BranchValue::Scalar(TypedLogicValue {
        value: LogicValue::Word(word),
        ..
    }) = value
    else {
        panic!()
    };
    assert_eq!(word.lower, word.upper);
    word.lower
}
fn set_field(s: &mut ResourceState, f: &Fixture, value: u64) {
    let VirMemoryTypeKind::Struct { fields } = f.memory.kind(f.node.ty).unwrap() else {
        panic!()
    };
    let ty = f.memory.field(fields[0]).unwrap().ty;
    let access = VirMemoryAccess::new(ty, f.memory.types[ty.index()].layout);
    s.allocations
        .get_mut(&AbstractAllocationId::new(0))
        .unwrap()
        .record_scalar_content(
            ByteRange::new(0, 8).unwrap(),
            access,
            AbstractValue::U64(U64Interval::exact(value)),
        );
}

#[test]
fn unfold_rechecks_frozen_witnesses_instead_of_silently_refreshing_defaults() {
    let f = fixture();
    let d = definition(&f);
    let closed = fold(&f, &d, &tail(&f, &d), vec![None, None]);
    let opened = transfer_step(&closed, &f.memory, &d, 0, &open_effect(&f, &closed)).unwrap();
    let r = reference(&opened, 1, 1);
    assert_eq!(word(read(&opened, &f, &d, r).unwrap()), 42);
    let mut changed = closed.clone();
    set_field(&mut changed, &f, 41); // Still <= limit, but not the stored witness.
    let before = changed.clone();
    assert_eq!(
        transfer_step(&changed, &f.memory, &d, 0, &open_effect(&f, &changed)),
        Err(InductiveCheckError::Branch(BranchError::Witness(1)))
    );
    assert_eq!(
        changed, before,
        "failed opening must preserve both head and hidden tail"
    );
    let mut live = opened.clone();
    set_field(&mut live, &f, 41);
    assert_eq!(
        word(read(&live, &f, &d, r).unwrap()),
        42,
        "an opened value is historical, not a current field observation"
    );
    let refold = StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(&live, 1),
        opening: r.opening,
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    let closed_again = transfer_step(&live, &f.memory, &d, 0, &refold).unwrap();
    assert!(read(&closed_again, &f, &d, r).is_err());
    let reopened = transfer_step(
        &closed_again,
        &f.memory,
        &d,
        0,
        &open_effect(&f, &closed_again),
    )
    .unwrap();
    assert!(read(&reopened, &f, &d, r).is_err());
    let fresh = reference(&reopened, 1, 1);
    assert_ne!(fresh.opening, r.opening);
    assert_eq!(word(read(&reopened, &f, &d, fresh).unwrap()), 41);
}

#[test]
fn nondefault_witness_is_restored_without_reading_its_old_ssa_input() {
    let mut f = fixture();
    f.definition.step.witnesses[1].default = None;
    let source = VirValue {
        id: VirValueId::new(10),
        ty: VirType::U64,
    };
    f.state
        .define_value(source.id, AbstractValue::U64(U64Interval::exact(41)))
        .unwrap();
    let d = definition(&f);
    let mut closed = fold(&f, &d, &tail(&f, &d), vec![None, Some(source)]);
    *closed.value_mut(source.id).unwrap() = AbstractValue::U64(U64Interval::exact(40));
    let opened = transfer_step(&closed, &f.memory, &d, 0, &open_effect(&f, &closed)).unwrap();
    assert_eq!(
        word(read(&opened, &f, &d, reference(&opened, 1, 1)).unwrap()),
        41
    );
    let mut override_effect = open_effect(&f, &closed);
    let StepEffect::Unfold { witnesses, .. } = &mut override_effect else {
        panic!()
    };
    witnesses[1] = Some(source);
    let before = closed.clone();
    assert_eq!(
        transfer_step(&closed, &f.memory, &d, 0, &override_effect),
        Err(InductiveCheckError::Branch(BranchError::Witness(1)))
    );
    assert_eq!(closed, before);
}

#[test]
fn witness_read_checks_definition_module_branch_type_holder_instance_and_opening() {
    let f = fixture();
    let d = definition(&f);
    let closed = fold(&f, &d, &tail(&f, &d), vec![None, None]);
    let opened = transfer_step(&closed, &f.memory, &d, 0, &open_effect(&f, &closed)).unwrap();
    let r = reference(&opened, 1, 1);
    for wrong in [
        InductiveWitnessReference {
            holder: PredicateHolder(2),
            ..r
        },
        InductiveWitnessReference {
            instance: token(&opened, 2),
            ..r
        },
        InductiveWitnessReference {
            opening: InductiveOpeningId(r.opening.0 + 1),
            ..r
        },
        InductiveWitnessReference {
            branch: BranchId::Base,
            ..r
        },
        InductiveWitnessReference { binder: 9, ..r },
        InductiveWitnessReference {
            ty: LogicType::Usize,
            ..r
        },
    ] {
        assert!(read(&opened, &f, &d, wrong).is_err());
    }
    assert!(read(&closed, &f, &d, r).is_err());
    let mut wrong = d.clone();
    wrong.declaration = crate::VirPredicateId::new(8);
    assert_eq!(
        read(&opened, &f, &wrong, r),
        Err(InductiveCheckError::Resource(
            PredicateError::WrongDeclaration
        ))
    );
    assert_eq!(
        opened.opened_inductive_witness(&f.memory, &d, 1, r, &mut LogicBudget::default()),
        Err(InductiveCheckError::Resource(
            PredicateError::PrivateRepresentation
        ))
    );
    let mut budget = LogicBudget::default();
    budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(
        opened
            .opened_inductive_witness(&f.memory, &d, 0, r, &mut budget)
            .is_err()
    );
}

fn empty_fixture() -> (Fixture, InductiveResourceDefinition, EmptyEffect) {
    let mut f = fixture();
    f.parameters[0] = f.parameters[1];
    f.parameters[3] = f.parameters[1];
    f.definition.base.witnesses = [
        LogicType::Address(f.node),
        LogicType::U64,
        LogicType::Usize,
        LogicType::Bool,
    ]
    .into_iter()
    .enumerate()
    .map(|(i, ty)| InductiveWitness {
        binder: InductiveBinder {
            name: format!("w{i}"),
            ty,
        },
        default: None,
    })
    .collect();
    let boolean = VirValue {
        id: VirValueId::new(10),
        ty: VirType::Bool,
    };
    f.state
        .define_value(boolean.id, AbstractValue::Bool(AbstractBool::True))
        .unwrap();
    let d = definition(&f);
    let effect = EmptyEffect::Fold {
        holder: PredicateHolder(0),
        parameters: f.parameters.clone(),
        witnesses: vec![
            Some(VirValue {
                id: f.head.pointer,
                ty: VirType::Pointer { access: f.node },
            }),
            Some(f.parameters[4]),
            Some(f.parameters[4]),
            Some(boolean),
        ],
    };
    (f, d, effect)
}

#[test]
fn empty_opening_exports_typed_frozen_values_without_endpoint_authority() {
    let (f, d, fold) = empty_fixture();
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &fold).unwrap();
    let opened = transfer_empty(
        &closed,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&closed, 0),
        },
    )
    .unwrap();
    assert_eq!(opened.values, f.state.values);
    assert_eq!(opened.allocations, f.state.allocations);
    for (i, ty) in [
        LogicType::Address(f.node),
        LogicType::U64,
        LogicType::Usize,
        LogicType::Bool,
    ]
    .into_iter()
    .enumerate()
    {
        let result = read(&opened, &f, &d, reference(&opened, 0, i as u32)).unwrap();
        assert_eq!(result.ty(), ty);
        match result {
            BranchValue::Address { value, .. } => {
                assert_eq!(
                    value.provenance(),
                    AbstractProvenance::Known(AbstractAllocationId::new(0))
                );
                assert_eq!(value.domain(), crate::VirPointerDomain::Unknown);
            }
            BranchValue::Scalar(value) if i == 3 => {
                assert_eq!(value.value.known_boolean(), Some(true))
            }
            value => assert_eq!(word(value), 42),
        }
    }
}

#[test]
fn empty_reopen_finish_and_replacement_cannot_reuse_old_witness_references() {
    let (f, d, fold) = empty_fixture();
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &fold).unwrap();
    let open = |s: &ResourceState| {
        transfer_empty(
            s,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: token(s, 0),
            },
        )
        .unwrap()
    };
    let opened = open(&closed);
    let old = reference(&opened, 0, 1);
    let EmptyEffect::Fold {
        parameters,
        witnesses,
        ..
    } = fold.clone()
    else {
        panic!()
    };
    let reclosed = transfer_empty(
        &opened,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Refold {
            holder: PredicateHolder(0),
            instance: old.instance,
            parameters,
            witnesses,
        },
    )
    .unwrap();
    assert!(read(&reclosed, &f, &d, old).is_err());
    let reopened = open(&reclosed);
    let fresh = reference(&reopened, 0, 1);
    assert_ne!(fresh.opening, old.opening);
    assert!(read(&reopened, &f, &d, old).is_err());
    let finished = transfer_empty(
        &reopened,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Finish {
            holder: PredicateHolder(0),
            instance: fresh.instance,
        },
    )
    .unwrap();
    assert!(read(&finished, &f, &d, fresh).is_err());
    let replaced = transfer_empty(&finished, &f.memory, &d, 0, &fold).unwrap();
    let replacement_open = open(&replaced);
    assert_ne!(token(&replacement_open, 0), fresh.instance);
    assert!(read(&replacement_open, &f, &d, fresh).is_err());
}

#[test]
fn forgetting_an_allocation_referenced_only_by_a_witness_invalidates_reads() {
    let (f, d, fold) = empty_fixture();
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &fold).unwrap();
    let mut opened = transfer_empty(
        &closed,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&closed, 0),
        },
    )
    .unwrap();
    let r = reference(&opened, 0, 0);
    assert!(read(&opened, &f, &d, r).is_ok());
    assert!(
        !opened.predicates.inductive[&PredicateHolder(0)]
            .arguments
            .iter()
            .any(|a| matches!(a, Argument::Address(_, AddressValue::Location { .. })))
    );
    opened.forget_inductive_predicate_addresses(AbstractAllocationId::new(0));
    assert_eq!(
        read(&opened, &f, &d, r),
        Err(InductiveCheckError::Resource(
            PredicateError::InvalidBinding
        ))
    );
}

#[test]
fn unknown_witnesses_and_exhausted_opening_ids_fail_without_partial_commit() {
    let (mut f, d, effect) = empty_fixture();
    *f.state.value_mut(VirValueId::new(10)).unwrap() = AbstractValue::Bool(AbstractBool::Unknown);
    let before = f.state.clone();
    assert_eq!(
        transfer_empty(&f.state, &f.memory, &d, 0, &effect),
        Err(InductiveCheckError::Arguments)
    );
    assert_eq!(f.state, before);
    *f.state.value_mut(VirValueId::new(10)).unwrap() = AbstractValue::Bool(AbstractBool::True);
    let mut closed = transfer_empty(&f.state, &f.memory, &d, 0, &effect).unwrap();
    closed.next_predicate_scope = u64::MAX;
    let before = closed.clone();
    assert_eq!(
        transfer_empty(
            &closed,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Unfold {
                holder: PredicateHolder(0),
                instance: token(&closed, 0)
            }
        ),
        Err(InductiveCheckError::Resource(PredicateError::Budget))
    );
    assert_eq!(closed, before);
}

#[test]
fn located_base_refold_restores_all_nominal_types_and_requires_a_located_opening() {
    let (f, d, effect) = empty_fixture();
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &effect).unwrap();
    let EmptyEffect::Fold {
        holder, parameters, ..
    } = effect
    else {
        panic!()
    };
    let open = InductiveAction {
        holder,
        parameters: parameters.clone(),
        kind: InductiveActionKind::Unfold {
            carrier: ActionCarrier::Base,
            witnesses: vec![],
        },
    };
    let fold = InductiveAction {
        holder,
        parameters,
        kind: InductiveActionKind::Fold {
            carrier: ActionCarrier::Base,
            witnesses: vec![None; 4],
        },
    };
    let sources: Vec<_> = (0..4)
        .map(|binder| crate::InductiveOpenedInput {
            action: 1,
            holder: holder.0,
            branch: BranchId::Base,
            binder,
        })
        .collect();
    let unlocated = transfer_action(&closed, &f.memory, &d, 0, &open).unwrap();
    assert!(transfer_located_action(&unlocated, &f.memory, &d, 0, 2, &fold, &sources).is_err());
    let opened = transfer_located_action(&closed, &f.memory, &d, 0, 1, &open, &[]).unwrap();
    let folded = transfer_located_action(&opened, &f.memory, &d, 0, 2, &fold, &sources).unwrap();
    assert_eq!(folded.values, opened.values);
    assert_eq!(folded.allocations, opened.allocations);
    let reopened = transfer_located_action(&folded, &f.memory, &d, 0, 3, &open, &[]).unwrap();
    assert!(transfer_located_action(&reopened, &f.memory, &d, 0, 4, &fold, &sources).is_err());
    assert_eq!(
        read(&reopened, &f, &d, reference(&reopened, holder.0, 1))
            .unwrap()
            .ty(),
        LogicType::U64
    );
}

#[test]
fn symbolic_witnesses_keep_history_after_source_replacement_and_accept_only_real_aliases() {
    let (mut f, d, fold) = empty_fixture();
    let word = f.parameters[4];
    let boolean = VirValue {
        id: VirValueId::new(10),
        ty: VirType::Bool,
    };
    *f.state.value_mut(word.id).unwrap() = AbstractValue::U64(U64Interval::new(1, 10).unwrap());
    *f.state.value_mut(boolean.id).unwrap() = AbstractValue::Bool(AbstractBool::Unknown);
    f.state
        .seed_parameter_origins(crate::VirFunctionId::new(0), &[word.id, boolean.id]);
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &fold).unwrap();
    let mut opened = transfer_empty(
        &closed,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&closed, 0),
        },
    )
    .unwrap();
    let word_ref = reference(&opened, 0, 1);
    let bool_ref = reference(&opened, 0, 3);
    let saved_word = read(&opened, &f, &d, word_ref).unwrap();
    let saved_bool = read(&opened, &f, &d, bool_ref).unwrap();
    let alias = VirValue {
        id: VirValueId::new(20),
        ty: VirType::U64,
    };
    opened
        .define_value(alias.id, *opened.value(word.id).unwrap())
        .unwrap();
    opened.set_word_origin(alias.id, opened.word_origin(word.id).unwrap());
    let bool_alias = VirValue {
        id: VirValueId::new(21),
        ty: VirType::Bool,
    };
    opened
        .define_value(bool_alias.id, *opened.value(boolean.id).unwrap())
        .unwrap();
    opened.set_bool_origin(bool_alias.id, opened.bool_origin(boolean.id).unwrap());
    // Replace both original slots with the same ranges, but without their histories.
    *opened.value_mut(word.id).unwrap() = AbstractValue::U64(U64Interval::new(1, 10).unwrap());
    *opened.value_mut(boolean.id).unwrap() = AbstractValue::Bool(AbstractBool::Unknown);
    assert_eq!(read(&opened, &f, &d, word_ref).unwrap(), saved_word);
    assert_eq!(read(&opened, &f, &d, bool_ref).unwrap(), saved_bool);
    let mut parameters = f.parameters.clone();
    parameters[4] = alias;
    let witnesses = vec![
        Some(f.parameters[0]),
        Some(alias),
        Some(alias),
        Some(bool_alias),
    ];
    let refold = EmptyEffect::Refold {
        holder: PredicateHolder(0),
        instance: token(&opened, 0),
        parameters: parameters.clone(),
        witnesses: witnesses.clone(),
    };
    let reclosed = transfer_empty(&opened, &f.memory, &d, 0, &refold).unwrap();
    assert!(read(&reclosed, &f, &d, word_ref).is_err());
    for (replace_parameter, position) in [(true, 0), (false, 1), (false, 3)] {
        let mut parameters = parameters.clone();
        let mut witnesses = witnesses.clone();
        if replace_parameter {
            parameters[4] = word;
        } else {
            witnesses[position] = Some(if position == 3 { boolean } else { word });
        }
        let before = opened.clone();
        assert!(
            transfer_empty(
                &opened,
                &f.memory,
                &d,
                0,
                &EmptyEffect::Refold {
                    holder: PredicateHolder(0),
                    instance: token(&opened, 0),
                    parameters,
                    witnesses,
                }
            )
            .is_err()
        );
        assert_eq!(opened, before);
    }
}

#[test]
fn symbolic_field_witnesses_recheck_current_origins_instead_of_equal_intervals() {
    let mut f = fixture();
    let VirMemoryTypeKind::Struct { fields } = f.memory.kind(f.node.ty).unwrap() else {
        panic!()
    };
    let ty = f.memory.field(fields[0]).unwrap().ty;
    let access = VirMemoryAccess::new(ty, f.memory.types[ty.index()].layout);
    let cell = ByteRange::new(0, 8).unwrap();
    let allocation = AbstractAllocationId::new(0);
    f.state
        .allocation_mut(allocation)
        .unwrap()
        .record_scalar_content(
            cell,
            access,
            AbstractValue::U64(U64Interval::new(1, 10).unwrap()),
        );
    f.state.seed_scalar_origins();
    let d = definition(&f);
    let closed = fold(&f, &d, &tail(&f, &d), vec![None, None]);
    let opened = transfer_step(&closed, &f.memory, &d, 0, &open_effect(&f, &closed)).unwrap();
    let r = reference(&opened, 1, 1);
    let saved = read(&opened, &f, &d, r).unwrap();
    assert!(
        matches!(&saved, BranchValue::Scalar(TypedLogicValue { value: LogicValue::Word(w), .. }) if w.lower == 1 && w.upper == 10 && !w.terms.is_empty())
    );
    // A new observation at the same address, with the same range, is not history.
    let mut changed = closed.clone();
    changed
        .allocation_mut(allocation)
        .unwrap()
        .record_scalar_content(
            cell,
            access,
            AbstractValue::U64(U64Interval::new(1, 10).unwrap()),
        );
    let before = changed.clone();
    assert!(transfer_step(&changed, &f.memory, &d, 0, &open_effect(&f, &changed)).is_err());
    assert_eq!(changed, before);
    let mut live = opened.clone();
    live.allocation_mut(allocation)
        .unwrap()
        .record_scalar_content(cell, access, AbstractValue::U64(U64Interval::exact(7)));
    assert_eq!(read(&live, &f, &d, r).unwrap(), saved);
    let refold = StepEffect::Refold {
        holder: PredicateHolder(1),
        instance: token(&opened, 1),
        opening: r.opening,
        parameters: f.parameters.clone(),
        witnesses: vec![None, None],
        tail: PredicateHolder(2),
    };
    assert!(transfer_step(&opened, &f.memory, &d, 0, &refold).is_ok());
}

#[test]
fn symbolic_address_witness_is_historical_and_rejects_replacement() {
    let (mut f, d, fold) = empty_fixture();
    let value = f.head.pointer;
    *f.state.value_mut(value).unwrap() = AbstractValue::Pointer(AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    ));
    f.state
        .seed_address_origins(crate::VirFunctionId::new(0), &[value]);
    let closed = transfer_empty(&f.state, &f.memory, &d, 0, &fold).unwrap();
    let mut opened = transfer_empty(
        &closed,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&closed, 0),
        },
    )
    .unwrap();
    let r = reference(&opened, 0, 0);
    let historical = read(&opened, &f, &d, r).unwrap();
    let BranchValue::Address { value: pointer, .. } = historical else {
        panic!()
    };
    assert_eq!(pointer.provenance(), AbstractProvenance::Unknown);
    let alias = VirValue {
        id: VirValueId::new(30),
        ty: f.parameters[0].ty,
    };
    opened
        .define_value(alias.id, *opened.value(value).unwrap())
        .unwrap();
    *opened.value_mut(value).unwrap() = AbstractValue::Pointer(AbstractPointer::null());
    assert_eq!(read(&opened, &f, &d, r).unwrap(), historical);
    let EmptyEffect::Fold {
        parameters,
        mut witnesses,
        ..
    } = fold
    else {
        panic!()
    };
    // Base refold can choose a new existential; explicit restoration of an old
    // witness must still match its frozen value, not its reused source slot.
    let actual = actual(&opened, witnesses[0].unwrap(), LogicType::Address(f.node)).unwrap();
    assert!(
        restore(
            &[instance::snapshot_value(historical.clone(), &mut LogicBudget::default()).unwrap()],
            vec![Some(actual)],
            &mut LogicBudget::default()
        )
        .is_err()
    );
    witnesses[0] = Some(alias);
    let reclosed = transfer_empty(
        &opened,
        &f.memory,
        &d,
        0,
        &EmptyEffect::Refold {
            holder: PredicateHolder(0),
            instance: token(&opened, 0),
            parameters,
            witnesses,
        },
    )
    .unwrap();
    assert!(read(&reclosed, &f, &d, r).is_err());
}
