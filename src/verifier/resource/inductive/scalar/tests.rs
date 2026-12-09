use super::*;
fn origin(value: u32) -> ScalarOrigin {
    ScalarOrigin {
        first: ScalarOriginCell {
            root: ScalarOriginRoot::Parameter {
                function: crate::VirFunctionId::new(0),
                value: VirValueId::new(value),
            },
            initial_lower: 1,
            initial_upper: 10,
        },
        scale: 1,
        second: None,
        addend: 0,
    }
}
fn observed(
    source: Option<ScalarOrigin>,
    slot: u32,
) -> TypedLogicValue<VirMemoryAccess, BranchAtom, ()> {
    observe(
        LogicType::U64,
        AbstractValue::U64(U64Interval::new(1, 100).unwrap()),
        source,
        None,
        BranchAtom::Value(VirValueId::new(slot)),
    )
    .unwrap()
}
#[test]
fn affine_histories_are_canonical_and_use_the_operation_budget() {
    let a = origin(0)
        .scale(2)
        .unwrap()
        .sum(origin(1))
        .unwrap()
        .add(3)
        .unwrap();
    let b = origin(1)
        .sum(origin(0).scale(2).unwrap())
        .unwrap()
        .add(3)
        .unwrap();
    let first = observed(Some(a), 2);
    assert_eq!(first, observed(Some(b), 3));
    let captured = freeze(first.clone(), &mut LogicBudget::default()).unwrap();
    let instance::Argument::Symbolic(ref value) = captured else {
        panic!()
    };
    assert_eq!(
        thaw(value, &mut LogicBudget::default()).unwrap(),
        BranchValue::Scalar(first.clone())
    );
    let mut read_budget = LogicBudget::default();
    read_budget
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(thaw(value, &mut read_budget).is_err());
    assert_ne!(
        captured,
        freeze(observed(Some(origin(2)), 2), &mut LogicBudget::default()).unwrap()
    );
    let mut exhausted = LogicBudget::default();
    exhausted
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(freeze(first, &mut exhausted).is_err());
    assert!(freeze(observed(None, 0), &mut LogicBudget::default()).is_err());
}
#[test]
fn malformed_or_inconsistent_historical_domains_are_rejected() {
    let mut bad = origin(0);
    bad.first.initial_lower = 11;
    bad.first.initial_upper = 10;
    assert!(
        observe(
            LogicType::U64,
            AbstractValue::U64(U64Interval::unknown()),
            Some(bad),
            None,
            BranchAtom::Value(VirValueId::new(0))
        )
        .is_err()
    );
    assert!(
        observe(
            LogicType::U64,
            AbstractValue::U64(U64Interval::new(20, 30).unwrap()),
            Some(origin(0)),
            None,
            BranchAtom::Value(VirValueId::new(0))
        )
        .is_err()
    );
}
#[test]
fn compound_boolean_capture_cannot_hide_an_ephemeral_leaf() {
    let make = |historical: bool| {
        observe(
            LogicType::Bool,
            AbstractValue::Bool(AbstractBool::Unknown),
            None,
            historical.then_some(BoolOrigin::Parameter {
                function: crate::VirFunctionId::new(0),
                value: VirValueId::new(0),
            }),
            BranchAtom::Value(VirValueId::new(0)),
        )
        .unwrap()
        .value
    };
    let combine = |right| TypedLogicValue {
        ty: LogicType::Bool,
        value: LogicValue::BoolBinary {
            operation: crate::predicate_logic::BooleanOperation::And,
            left: Box::new(make(true)),
            right: Box::new(right),
            negated: false,
        },
    };
    assert!(freeze(combine(make(true)), &mut LogicBudget::default()).is_ok());
    assert!(freeze(combine(make(false)), &mut LogicBudget::default()).is_err());
}
