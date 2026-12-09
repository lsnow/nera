use super::*;
fn unknown() -> AbstractPointer {
    AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    )
    .with_domain(crate::VirPointerDomain::Unknown)
}
fn input() -> (ResourceState, AbstractPointer, AbstractPointer) {
    let mut state = ResourceState::new();
    for id in [0, 1] {
        state
            .define_value(VirValueId::new(id), AbstractValue::Pointer(unknown()))
            .unwrap();
    }
    state.seed_address_origins(
        crate::VirFunctionId::new(7),
        &[VirValueId::new(0), VirValueId::new(1)],
    );
    let pointer = |id| match state.value(VirValueId::new(id)).unwrap() {
        AbstractValue::Pointer(p) => *p,
        _ => panic!(),
    };
    let (a, b) = (pointer(0), pointer(1));
    (state, a, b)
}

#[test]
fn address_guards_survive_only_current_exact_aliases_and_common_paths() {
    let (mut guarded, a, b) = input();
    let baseline = guarded.clone();
    let fact = PathFact::comparison(
        crate::VirIntegerPredicate::NotEqual,
        VirValueId::new(0),
        VirValueId::new(1),
    );
    guarded.conjoin_path_fact(fact);
    assert_eq!(guarded.observed_address_equality(a, b), Some(false));
    assert_eq!(guarded.observed_address_equality(b, a), Some(false));
    assert_eq!(guarded.observed_address_equality(a, unknown()), None);
    assert_eq!(
        guarded
            .join(&baseline)
            .unwrap()
            .observed_address_equality(a, b),
        None
    );
    let mut opposite = baseline.clone();
    opposite.conjoin_path_fact(fact.negated());
    assert_eq!(opposite.observed_address_equality(a, b), Some(true));
    assert_eq!(
        guarded
            .join(&opposite)
            .unwrap()
            .observed_address_equality(a, b),
        None
    );
    guarded
        .define_value(VirValueId::new(2), AbstractValue::Pointer(a))
        .unwrap();
    let projected = guarded
        .project_cfg_case(&[
            (VirValueId::new(2), VirValueId::new(10)),
            (VirValueId::new(1), VirValueId::new(11)),
        ])
        .unwrap();
    assert_eq!(projected.observed_address_equality(a, b), Some(false));
    let forgotten = guarded
        .project_cfg_case(&[(VirValueId::new(2), VirValueId::new(10))])
        .unwrap();
    assert_eq!(forgotten.observed_address_equality(a, b), None);
    assert!(projected.allocations().is_empty());
    assert!(
        projected
            .values()
            .values()
            .all(|v| matches!(v, AbstractValue::Pointer(_)))
    );
}

#[test]
fn pointer_guards_do_not_alias_unidentified_values_or_new_input_histories() {
    let (mut state, a, b) = input();
    state.conjoin_path_fact(PathFact::comparison(
        crate::VirIntegerPredicate::Equal,
        VirValueId::new(0),
        VirValueId::new(1),
    ));
    let mut foreign = state.clone();
    foreign.seed_address_origins(crate::VirFunctionId::new(99), &[VirValueId::new(0)]);
    let AbstractValue::Pointer(new) = *foreign.value(VirValueId::new(0)).unwrap() else {
        panic!()
    };
    assert_eq!(state.observed_address_equality(new, b), None);
    assert_eq!(state.observed_address_equality(unknown(), unknown()), None);
    assert_eq!(state.observed_address_equality(a, new), None);
}
#[test]
fn only_the_same_input_history_proves_equality_without_authority() {
    let (s, a, b) = input();
    assert_eq!(s.observed_address_equality(a, a), Some(true));
    for (a, b) in [(a, b), (unknown(), unknown()), (a, AbstractPointer::null())] {
        assert_eq!(s.observed_address_equality(a, b), None);
        assert_eq!(s.observed_address_equality(b, a), None);
    }
    assert_eq!(a.provenance(), AbstractProvenance::Unknown);
    assert!(s.allocations().is_empty());
    assert!(
        s.values()
            .values()
            .all(|v| matches!(v, AbstractValue::Pointer(_)))
    );
    let mut foreign = s.clone();
    foreign.seed_address_origins(crate::VirFunctionId::new(8), &[VirValueId::new(0)]);
    let AbstractValue::Pointer(foreign) = *foreign.value(VirValueId::new(0)).unwrap() else {
        panic!()
    };
    assert_eq!(s.observed_address_equality(a, foreign), None);
}
#[test]
fn join_widen_replacement_and_changed_offset_never_invent_history() {
    let (mut s, a, b) = input();
    assert_eq!(s.observed_address_equality(a.join(a), a), Some(true));
    assert_eq!(s.observed_address_equality(a.widen(a), a), Some(true));
    for p in [
        a.join(b),
        a.widen(b),
        a.join(unknown()),
        a.with_offset_expression(Some(AffineExpression::identity(VirValueId::new(9)))),
    ] {
        assert_eq!(s.observed_address_equality(p, a), None);
    }
    let copy = VirValueId::new(2);
    s.define_value(copy, AbstractValue::Pointer(a)).unwrap();
    let destination = VirValueId::new(40);
    let projected = s.project_cfg_case(&[(copy, destination)]).unwrap();
    let AbstractValue::Pointer(projected) = *projected.value(destination).unwrap() else {
        panic!()
    };
    assert_eq!(s.observed_address_equality(projected, a), Some(true));
    *s.value_mut(VirValueId::new(0)).unwrap() = AbstractValue::Pointer(unknown());
    let AbstractValue::Pointer(saved) = *s.value(copy).unwrap() else {
        panic!()
    };
    assert_eq!(s.observed_address_equality(saved, a), Some(true));
    let AbstractValue::Pointer(new) = *s.value(VirValueId::new(0)).unwrap() else {
        panic!()
    };
    assert_eq!(s.observed_address_equality(saved, new), None);
}
#[test]
fn field_storage_preserves_values_but_writes_and_boundary_forgetting_remove_them() {
    let (s, a, b) = input();
    let access = VirMemoryAccess::core_u64();
    let cell = ByteRange::new(0, 8).unwrap();
    let mut storage = AbstractAllocation::new_local(16, 8).unwrap();
    storage
        .mark_initialized(ByteRange::new(0, 16).unwrap())
        .unwrap();
    storage.mark_valid(ByteRange::new(0, 16).unwrap()).unwrap();
    storage.record_address_content(cell, access, a);
    let read = storage.address_content(cell, access).unwrap();
    assert_eq!(s.observed_address_equality(a, read), Some(true));
    assert_eq!(read.provenance(), AbstractProvenance::Unknown);
    assert_eq!(read.offset_expression(), None);
    assert_eq!(read.domain(), crate::VirPointerDomain::Unknown);
    let mut copied = storage.clone();
    copied.copy_address_contents(&storage, cell, 8);
    assert_eq!(
        s.observed_address_equality(
            a,
            copied
                .address_content(ByteRange::new(8, 16).unwrap(), access)
                .unwrap()
        ),
        Some(true)
    );
    storage.record_address_content(cell, access, b);
    assert_eq!(
        s.observed_address_equality(read, storage.address_content(cell, access).unwrap()),
        None
    );
    assert!(copied.scalar_contents().is_empty());
    copied.clear_address_contents();
    assert!(copied.address_content(cell, access).is_none());
    storage.record_address_content(cell, access, unknown());
    assert!(storage.address_content(cell, access).is_none());
}

#[test]
fn normal_cfg_entry_seeds_raw_inputs_without_importing_permissions() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "address-input.nera",
        "fn boundary(a:ptr<u64>, b:ptr<u64>)->u64 { return 42; } fn main()->u64 { return 42; }",
    ));
    let unit = output.vir().unwrap();
    let resolved = unit.resolve().unwrap();
    let function = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.signature.parameters.len() == 2)
        .unwrap();
    let analysis = crate::analyze_function_cfg(&resolved, function.id).unwrap();
    let state = analysis.function_entry_state();
    let pointers = state
        .values()
        .values()
        .filter_map(|v| match v {
            AbstractValue::Pointer(p) => Some(*p),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(pointers.len(), 2);
    assert!(
        pointers
            .iter()
            .all(|p| p.address_origin.is_some() && p.provenance() == AbstractProvenance::Unknown)
    );
    assert_eq!(
        state.observed_address_equality(pointers[0], pointers[1]),
        None
    );
    assert_eq!(
        state.observed_address_equality(pointers[0], pointers[0]),
        Some(true)
    );
    assert!(state.allocations().is_empty());
    assert_eq!(
        analysis,
        crate::analyze_function_cfg(&resolved, function.id).unwrap()
    );
}

#[test]
fn field_snapshots_require_valid_storage_and_keep_distinct_histories() {
    let id = AbstractAllocationId::new(8);
    let access = VirMemoryAccess::core_u64();
    let first = ByteRange::new(0, 8).unwrap();
    let second = ByteRange::new(8, 16).unwrap();
    let whole = ByteRange::new(0, 16).unwrap();
    let mut storage = AbstractAllocation::new_local(16, 8).unwrap();
    assert!(!storage.seed_address_snapshot(1, id, first, access));
    storage.mark_initialized(whole).unwrap();
    assert!(!storage.seed_address_snapshot(1, id, first, access));
    storage.mark_valid(whole).unwrap();
    assert!(storage.seed_address_snapshot(1, id, first, access));
    let saved = storage.address_content(first, access).unwrap();
    assert!(storage.seed_address_snapshot(2, id, first, access));
    assert_eq!(storage.address_content(first, access), Some(saved));
    assert!(storage.seed_address_snapshot(1, id, second, access));
    let other = storage.address_content(second, access).unwrap();
    let state = ResourceState::new();
    assert_eq!(state.observed_address_equality(saved, saved), Some(true));
    for candidate in [unknown(), other, AbstractPointer::null()] {
        assert_eq!(state.observed_address_equality(saved, candidate), None);
    }
    assert_eq!(saved.provenance(), AbstractProvenance::Unknown);
    assert_eq!(saved.domain(), crate::VirPointerDomain::Unknown);
    assert_eq!(saved.memory_access(), None);
    storage.record_address_content(first, access, unknown());
    assert!(storage.seed_address_snapshot(2, id, first, access));
    let later = storage.address_content(first, access).unwrap();
    assert_eq!(state.observed_address_equality(saved, later), None);
    storage.record_address_content(first, access, saved);
    assert_eq!(storage.address_content(first, access), Some(saved));
    storage.copy_address_contents(&storage.clone(), first, 8);
    assert_eq!(storage.address_content(second, access), Some(saved));
    storage.set_liveness(LivenessState::Dead);
    assert!(!storage.seed_address_snapshot(3, id, first, access));
}

#[test]
fn null_guards_survive_dead_constants_but_not_changed_values_or_disagreeing_paths() {
    let (mut state, a, b) = input();
    let nil = VirValueId::new(2);
    state
        .define_value(nil, AbstractValue::Pointer(AbstractPointer::null()))
        .unwrap();
    let before = state.clone();
    state.conjoin_path_fact(PathFact::comparison(
        VirIntegerPredicate::NotEqual,
        VirValueId::new(0),
        nil,
    ));
    let projected = state
        .project_cfg_case(&[(VirValueId::new(0), VirValueId::new(10))])
        .unwrap();
    assert_eq!(
        projected.observed_address_equality(a, AbstractPointer::null()),
        Some(false)
    );
    assert_eq!(
        projected.observed_address_equality(b, AbstractPointer::null()),
        None
    );
    assert_eq!(
        state
            .join(&before)
            .unwrap()
            .observed_address_equality(a, AbstractPointer::null()),
        None
    );
    let mut changed = projected;
    *changed.value_mut(VirValueId::new(10)).unwrap() = AbstractValue::Pointer(a);
    assert_eq!(
        changed.observed_address_equality(a, AbstractPointer::null()),
        None
    );
    assert_eq!(
        state
            .project_cfg_case(&[])
            .unwrap()
            .observed_address_equality(a, AbstractPointer::null()),
        None
    );
    let mut equal = before;
    equal.conjoin_path_fact(PathFact::comparison(
        VirIntegerPredicate::Equal,
        nil,
        VirValueId::new(0),
    ));
    let equal = equal
        .project_cfg_case(&[(VirValueId::new(0), VirValueId::new(10))])
        .unwrap();
    assert_eq!(
        equal.observed_address_equality(AbstractPointer::null(), a),
        Some(true)
    );
}
