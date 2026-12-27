use super::*;
use crate::predicate_logic::models::sequence::Piece;

#[test]
fn checked_concatenation_uses_the_original_opaque_or_concrete_suffix_and_exact_frame() {
    for opaque in [false, true] {
        let (f, d, state, suffix, _) = nested_with(
            setup_fixture(super::super::decomposition::profile()),
            opaque,
        );
        let args = arguments(&f, &suffix);
        let mut empty = f.parameters.clone();
        empty[0] = empty[1];
        empty[2] = empty[3];
        let frame = PredicateHolder(91);
        let state = transfer_empty(
            &state,
            &f.memory,
            &d,
            0,
            &EmptyEffect::Fold {
                holder: frame,
                parameters: empty,
                witnesses: vec![],
            },
        )
        .unwrap();
        let separated = apply(
            &state,
            &f,
            &d,
            &helper(&d, InductionRule::Split),
            &args,
            split(&state, child(&state, 0)),
        )
        .unwrap();
        let original = separated.clone();
        let h = helper(&d, InductionRule::Concatenate);
        let request = TransformRequest {
            definition: &d,
            memory: &f.memory,
            module: 0,
            helper: &h,
            arguments: &args,
            effect: concat(&separated),
        };
        let TransformEffect::Concatenate {
            left,
            right,
            end,
            destination,
        } = request.effect
        else {
            unreachable!()
        };
        let proof =
            verify_concatenation(&separated, &request, &mut LogicBudget::default()).unwrap();
        let x = Piece::One(SegmentPart::Head(AbstractAllocationId::new(1)));
        let r = Piece::Many(SegmentPart::Suffix(right.instance));
        assert_eq!(proof.left.pieces(), [x]);
        assert_eq!(proof.right.pieces(), [r]);
        assert_eq!(proof.whole.pieces(), [x, r]);
        assert_eq!(proof.logic_steps, if opaque { 322 } else { 388 });
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - proof.logic_steps + 1).unwrap();
        assert!(verify_concatenation(&separated, &request, &mut b).is_err());
        let mut b = LogicBudget::default();
        b.charge(b.remaining() - proof.logic_steps).unwrap();
        assert_eq!(
            verify_concatenation(&separated, &request, &mut b),
            Ok(proof)
        );
        let mut out =
            transfer_transform(&separated, &request, &mut LogicBudget::default()).unwrap();
        assert!(verify_concatenation(&out, &request, &mut LogicBudget::default()).is_err());
        out.predicates.inductive.remove(&frame).unwrap();
        assert!(
            sequence::compare(
                &separated,
                &out,
                left,
                right,
                end,
                destination,
                &mut LogicBudget::default()
            )
            .is_err()
        );
        assert_eq!(separated, original);
    }
}

#[test]
fn pure_order_does_not_repair_an_invalid_induction_cut_boundary_or_permission() {
    let (f, d, state, suffix, _) =
        nested_with(setup_fixture(super::super::decomposition::profile()), false);
    let args = arguments(&f, &suffix);
    let separated = apply(
        &state,
        &f,
        &d,
        &helper(&d, InductionRule::Split),
        &args,
        split(&state, child(&state, 0)),
    )
    .unwrap();
    for n in 0..9 {
        let mut s = separated.clone();
        let mut h = helper(&d, InductionRule::Concatenate);
        let mut effect = concat(&s);
        let mut args = args.clone();
        let Proof::Induction(p) = &mut h.proof else {
            unreachable!()
        };
        let TransformEffect::Concatenate {
            left, right, end, ..
        } = &mut effect
        else {
            unreachable!()
        };
        match n {
            0 => p.base.retained = 0,
            1 => p.step.frame = None,
            2 => p.step.substitution[0] = auxiliary::induction::IhArgument::Parameter(0),
            3 => args[2] = args[1],
            4 => args[4] = args[3],
            5 => *end = right.instance,
            6 => *right = *left,
            7 => left.instance = token(&state, 0),
            _ => {
                s.values.remove(&f.head.permission).unwrap();
            }
        }
        let request = TransformRequest {
            definition: &d,
            memory: &f.memory,
            module: 0,
            helper: &h,
            arguments: &args,
            effect,
        };
        let before = s.clone();
        assert!(
            verify_concatenation(&s, &request, &mut LogicBudget::default()).is_err(),
            "accepted mutation {n}"
        );
        assert_eq!(s, before);
    }
}
