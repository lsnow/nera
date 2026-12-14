use super::*;
use crate::{AffineExpression, ByteSpan};

#[test]
fn closed_slice_length_refinement_preserves_body_identity_and_precision() {
    let output = crate::analyze(&crate::SourceFile::from_text(
        "projected-length-snapshot.nera",
        "fn main()->u64 {return 0;}
             fn cut(values:&[u64],end:usize)->&[u64] {return &values[0usize..end];}",
    ));
    let unit = output.vir().expect("slice projection source").as_unit();
    let abi = &unit
        .runtime
        .abis
        .functions
        .iter()
        .find(|f| f.signature.borrow_result().is_some())
        .unwrap()
        .signature;
    let arguments = (0..abi.physical().parameters.len())
        .map(|index| VirValueId::new(index as u32))
        .collect::<Vec<_>>();
    let results = abi
        .physical()
        .results
        .iter()
        .enumerate()
        .map(|(index, ty)| VirValue {
            id: VirValueId::new(100 + index as u32),
            ty: *ty,
        })
        .collect::<Vec<_>>();
    let end = arguments[abi.parameters()[1].parameter_slots()[0] as usize];
    let length = results[abi.results()[0].result_slots()[1] as usize].id;
    let mut state = ResourceState::new();
    state
        .define_value(end, AbstractValue::U64(U64Interval::new(2, 6).unwrap()))
        .unwrap();
    state.seed_parameter_origins(crate::VirFunctionId::new(1), &[end]);
    let origin = state.word_origin(end).unwrap();
    state
        .define_value(length, AbstractValue::U64(U64Interval::new(3, 5).unwrap()))
        .unwrap();
    state.set_word_origin(length, origin);
    state.set_word_expression(length, AffineExpression::identity(end));
    let mut transfer = TransferBuilder::new(
        state,
        ByteSpan::new(0, 1).unwrap(),
        &unit.memory,
        None,
        None,
    );
    let before = transfer.state.clone();
    transfer
        .refine_projected_result_length(abi, &arguments, &results)
        .unwrap();
    assert_eq!(transfer.state.value(length), before.value(length));
    assert_eq!(
        transfer.state.word_origin(length),
        before.word_origin(length)
    );
    assert_eq!(
        transfer.state.word_expression(length),
        before.word_expression(length)
    );
    // A narrower result also refines the actual equal entry coordinate;
    // this is a fact about the same immutable value, not a reassignment.
    assert_eq!(transfer.state.value(end), before.value(length));
    assert_eq!(transfer.state.word_origin(end), before.word_origin(end));

    let mut narrower = before.clone();
    *narrower.value_mut(length).unwrap() = AbstractValue::U64(U64Interval::new(0, 9).unwrap());
    narrower.set_word_origin(length, origin);
    narrower.set_word_expression(length, AffineExpression::identity(end));
    transfer.state = narrower;
    transfer
        .refine_projected_result_length(abi, &arguments, &results)
        .unwrap();
    assert_eq!(
        transfer.state.value(length),
        Some(&AbstractValue::U64(U64Interval::new(2, 6).unwrap()))
    );
    assert_eq!(transfer.state.word_origin(length), Some(origin));
    assert_eq!(
        transfer.state.word_expression(length),
        Some(AffineExpression::identity(end))
    );

    for value in [
        AbstractValue::U64(U64Interval::new(8, 9).unwrap()),
        AbstractValue::Bool(super::super::AbstractBool::Unknown),
    ] {
        transfer.state = before.clone();
        *transfer.state.value_mut(length).unwrap() = value;
        let inconsistent = transfer.state.clone();
        assert!(matches!(
            transfer.refine_projected_result_length(abi, &arguments, &results),
            Err(TransferError::InvalidDerivedRange)
        ));
        assert_eq!(
            transfer.state, inconsistent,
            "failed refinement must not repair a contradictory summary"
        );
    }
}
