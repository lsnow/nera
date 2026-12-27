use super::super::super::transform::*;
use super::*;
use crate::predicate_logic::auxiliary::{
    self, CheckedDeclaration, Claim, Definition, Definitions, Proof,
};
use auxiliary::induction::{Decomposition, InductionRule, Outside, Segment, SpatialClaim};

fn helper(
    d: &InductiveResourceDefinition,
    rule: InductionRule,
) -> CheckedDeclaration<VirMemoryAccess> {
    struct Schema(crate::PredicateBody<VirMemoryAccess>);
    impl Definitions<VirMemoryAccess> for Schema {
        fn predicate(&self, id: u32) -> Option<(u32, &crate::PredicateBody<VirMemoryAccess>)> {
            (id == 7).then_some((0, &self.0))
        }
    }
    let schema = Schema(crate::PredicateBody::Inductive(Box::new(d.body.clone())));
    let segment = |arguments: &[u32]| Segment {
        predicate: 7,
        arguments: arguments.to_vec(),
    };
    let double = d.body.parameters.len() == 4;
    let left = segment(if double { &[0, 1, 3, 4] } else { &[0, 1] });
    let right = segment(if double { &[1, 2, 4, 5] } else { &[1, 2] });
    let whole = segment(if double { &[0, 2, 3, 5] } else { &[0, 2] });
    let (premise, conclusion) = match rule {
        InductionRule::Concatenate => (
            SpatialClaim {
                segments: vec![left.clone(), right],
                outside: Some(Outside {
                    segment: left,
                    address: 2,
                }),
                decomposition: None,
            },
            SpatialClaim {
                segments: vec![whole],
                outside: None,
                decomposition: None,
            },
        ),
        InductionRule::Split => (
            SpatialClaim {
                segments: vec![whole.clone()],
                outside: None,
                decomposition: Some(Decomposition {
                    whole,
                    cut: 1,
                    predecessor: double.then_some(4),
                }),
            },
            SpatialClaim {
                segments: vec![left, right],
                outside: None,
                decomposition: None,
            },
        ),
    };
    let definition = Definition {
        name: "arbitrary_name".into(),
        module: 0,
        parameters: vec![d.body.parameters[0].ty; if double { 6 } else { 3 }],
        premise: Claim::Spatial(premise),
        conclusion: Claim::Spatial(conclusion),
        dependencies: vec![],
        induction: Some(0),
    };
    let proof = auxiliary::candidate(&definition, &schema).unwrap();
    CheckedDeclaration { definition, proof }
}
fn select(s: &ResourceState, h: u32) -> PackageSelection {
    PackageSelection {
        holder: PredicateHolder(h),
        instance: token(s, h),
    }
}
fn child(s: &ResourceState, h: u32) -> InductiveInstanceId {
    s.predicates.inductive[&PredicateHolder(h)]
        .construction
        .step()
        .unwrap()
        .tail
}
fn arguments(f: &Fixture, suffix: &[VirValue]) -> Vec<VirValue> {
    vec![
        f.parameters[0],
        suffix[0],
        f.parameters[1],
        f.parameters[2],
        suffix[2],
        f.parameters[3],
    ]
}
fn split(s: &ResourceState, cut: InductiveInstanceId) -> TransformEffect {
    TransformEffect::Split {
        whole: select(s, 0),
        cut,
        left: PredicateHolder(0),
        right: PredicateHolder(1),
    }
}
fn concat(s: &ResourceState) -> TransformEffect {
    let left = &s.predicates.inductive[&PredicateHolder(0)];
    let mut end = left;
    while let Some(step) = end.construction.step() {
        end = &s.predicates.sealed_inductive[&step.tail];
    }
    TransformEffect::Concatenate {
        left: select(s, 0),
        right: select(s, 1),
        end: end.id,
        destination: PredicateHolder(0),
    }
}
fn apply(
    s: &ResourceState,
    f: &Fixture,
    d: &InductiveResourceDefinition,
    h: &CheckedDeclaration<VirMemoryAccess>,
    args: &[VirValue],
    effect: TransformEffect,
) -> Result<ResourceState, InductiveCheckError> {
    let before = s.clone();
    let result = transfer_transform(
        s,
        &TransformRequest {
            definition: d,
            memory: &f.memory,
            module: 0,
            helper: h,
            arguments: args,
            effect,
        },
        &mut LogicBudget::default(),
    );
    assert_eq!(*s, before);
    if let Ok(out) = &result {
        assert_eq!(s.allocations, out.allocations);
        assert_eq!(s.values, out.values);
        assert_eq!(s.loans, out.loans);
        assert_eq!(s.path_condition(), out.path_condition());
    }
    result
}

mod order;

#[test]
fn split_and_concat_rebuild_real_packages_and_preserve_opaque_suffix_authority() {
    for opaque in [false, true] {
        let (f, d, state, suffix, _) =
            nested_with(setup_fixture(super::decomposition::profile()), opaque);
        let args = arguments(&f, &suffix);
        let split_helper = helper(&d, InductionRule::Split);
        let old = split(&state, child(&state, 0));
        let separated = apply(&state, &f, &d, &split_helper, &args, old).unwrap();
        assert_eq!(separated.predicate_instance_count(), 2);
        assert_ne!(token(&separated, 0), token(&state, 0));
        assert_ne!(token(&separated, 1), child(&state, 0));
        assert_eq!(
            separated.predicates.inductive[&PredicateHolder(1)].construction,
            state.predicates.sealed_inductive[&child(&state, 0)].construction
        );
        assert!(apply(&separated, &f, &d, &split_helper, &args, old).is_err());
        let concat_helper = helper(&d, InductionRule::Concatenate);
        let joined = apply(
            &separated,
            &f,
            &d,
            &concat_helper,
            &args,
            concat(&separated),
        )
        .unwrap();
        assert_eq!(joined.predicate_instance_count(), 1);
        assert_eq!(
            joined.predicates.sealed_inductive.len(),
            state.predicates.sealed_inductive.len()
        );
        assert_eq!(
            joined.predicates.inductive[&PredicateHolder(0)].arguments,
            state.predicates.inductive[&PredicateHolder(0)].arguments
        );
        assert!(apply(&joined, &f, &d, &concat_helper, &args, concat(&separated)).is_err());
    }
}

#[test]
fn split_here_and_at_end_preserve_empty_and_nonempty_responsibilities() {
    let (f, d, state, suffix, _) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
    let mut end = suffix.clone();
    end[0] = end[1];
    end[2] = end[3];
    for (cut, suffix) in [
        (token(&state, 0), f.parameters.clone()),
        (
            state.predicates.sealed_inductive[&child(&state, 0)]
                .construction
                .step()
                .unwrap()
                .tail,
            end,
        ),
    ] {
        let args = arguments(&f, &suffix);
        let separated = apply(
            &state,
            &f,
            &d,
            &helper(&d, InductionRule::Split),
            &args,
            split(&state, cut),
        )
        .unwrap();
        assert_eq!(separated.predicate_instance_count(), 2);
        let empty = if cut == token(&state, 0) { 0 } else { 1 };
        assert!(
            separated
                .empty_predicate_instance(PredicateHolder(empty))
                .is_some()
        );
        let joined = apply(
            &separated,
            &f,
            &d,
            &helper(&d, InductionRule::Concatenate),
            &args,
            concat(&separated),
        )
        .unwrap();
        assert_eq!(joined.predicate_instance_count(), 1);
        assert_eq!(
            joined.predicates.sealed_inductive.len(),
            state.predicates.sealed_inductive.len()
        );
    }
}

#[test]
fn transformations_reject_forged_rules_substitutions_holders_and_stale_evidence_atomically() {
    let (f, d, state, suffix, _) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
    let args = arguments(&f, &suffix);
    for mutation in 0..14 {
        let mut s = state.clone();
        let mut h = helper(&d, InductionRule::Split);
        let mut args = args.clone();
        let mut e = split(&s, child(&s, 0));
        match mutation {
            0 => {
                let Proof::Induction(p) = &mut h.proof else {
                    panic!()
                };
                p.step.child = 1;
            }
            1 => {
                let Proof::Induction(p) = &mut h.proof else {
                    panic!()
                };
                p.rule = InductionRule::Concatenate;
            }
            2 => args[4] = args[3],
            3 => args[1] = args[0],
            4 => {
                args.pop();
            }
            5 => h.definition.dependencies.push(0),
            6 => h.definition.module = 1,
            7 => {
                let TransformEffect::Split { right, .. } = &mut e else {
                    panic!()
                };
                *right = PredicateHolder(0);
            }
            8 => {
                let TransformEffect::Split { cut, .. } = &mut e else {
                    panic!()
                };
                *cut = InductiveInstanceId(u64::MAX);
            }
            9 => {
                s.values.remove(&f.head.permission);
            }
            10 => {
                s.predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap()
                    .stale = true
            }
            11 => s.next_predicate_scope = u64::MAX,
            12 => s.next_predicate_scope = 0,
            _ => {
                s.allocations
                    .get_mut(&AbstractAllocationId::new(1))
                    .unwrap()
                    .record_address_content(
                        ByteRange::new(16, 24).unwrap(),
                        f.raw,
                        AbstractPointer::null(),
                    );
            }
        }
        assert!(
            apply(&s, &f, &d, &h, &args, e).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn transformations_share_one_budget_and_do_not_publish_partial_rebuilds() {
    let (f, d, s, suffix, _) = nested_with(setup_fixture(super::decomposition::profile()), false);
    let h = helper(&d, InductionRule::Split);
    let args = arguments(&f, &suffix);
    let before = s.clone();
    let request = TransformRequest {
        definition: &d,
        memory: &f.memory,
        module: 0,
        helper: &h,
        arguments: &args,
        effect: split(&s, child(&s, 0)),
    };
    let mut successes = 0;
    let mut failures = 0;
    for remaining in (0..=crate::predicate_logic::MAX_SUBSTITUTION_NODES).step_by(32) {
        let mut budget = LogicBudget::default();
        budget
            .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES - remaining)
            .unwrap();
        match transfer_transform(&s, &request, &mut budget) {
            Ok(_) => successes += 1,
            Err(_) => failures += 1,
        }
        assert_eq!(s, before);
    }
    assert!(successes > 0 && failures > 0);
}

#[test]
fn final_audit_budget_failure_rolls_back_both_roots_and_all_fresh_ids() {
    let (f, d, mut state, suffix, _) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
    let h = helper(&d, InductionRule::Split);
    let args = arguments(&f, &suffix);
    let request = TransformRequest {
        definition: &d,
        memory: &f.memory,
        module: 0,
        helper: &h,
        arguments: &args,
        effect: split(&state, child(&state, 0)),
    };
    let before = state.clone();
    let mut full = LogicBudget::default();
    let expected = transfer_transform(&state, &request, &mut full).unwrap();
    // Leave one unit less than this exact successful derivation requires.
    // Both roots have been staged when the last audit runs out of work.
    let mut short = LogicBudget::default();
    short.charge(full.remaining() + 1).unwrap();
    let prior = short.remaining();
    let failure = state
        .try_replace(|s| transfer_transform(s, &request, &mut short))
        .unwrap_err();
    assert_eq!(PredicateError::from(failure), PredicateError::Budget);
    assert!(short.remaining() < prior);
    assert_eq!(state, before);
    state
        .try_replace(|s| transfer_transform(s, &request, &mut LogicBudget::default()))
        .unwrap();
    assert_eq!(state, expected);
    let stale = state.try_replace(|s| transfer_transform(s, &request, &mut LogicBudget::default()));
    assert!(stale.is_err());
    assert_eq!(state, expected);
}

#[test]
fn replacing_a_path_preserves_unrelated_holders_and_retires_only_the_cut_prefix() {
    let (f, d, state, suffix, _) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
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
    let old_root = token(&state, 0);
    let cut = child(&state, 0);
    let h = helper(&d, InductionRule::Split);
    let separated = apply(&state, &f, &d, &h, &args, split(&state, cut)).unwrap();
    assert_eq!(
        separated.predicates.inductive[&frame],
        state.predicates.inductive[&frame]
    );
    for (id, record) in &state.predicates.sealed_inductive {
        if *id != cut {
            assert_eq!(separated.predicates.sealed_inductive.get(id), Some(record));
        }
    }
    assert!(
        separated
            .predicates
            .inductive
            .values()
            .chain(separated.predicates.sealed_inductive.values())
            .all(|r| r.id != old_root && r.id != cut)
    );
    let mut occupied = split(&state, cut);
    let TransformEffect::Split { right, .. } = &mut occupied else {
        unreachable!()
    };
    *right = frame;
    assert_eq!(
        apply(&state, &f, &d, &h, &args, occupied),
        error(PredicateError::HolderOccupied)
    );
}

#[test]
fn an_open_parents_exposed_tail_cannot_be_replaced_by_a_transform() {
    let (f, d, s, suffix, _) = nested_with(setup_fixture(super::decomposition::profile()), false);
    let opened = run(
        &s,
        &f,
        &d,
        &StepEffect::Unfold {
            holder: PredicateHolder(0),
            instance: token(&s, 0),
            parameters: f.parameters.clone(),
            witnesses: vec![None],
            tail: PredicateHolder(1),
        },
    )
    .unwrap();
    let mut child_fixture = super::decomposition::profile();
    child_fixture.parameters = suffix.clone();
    let args = arguments(&child_fixture, &suffix);
    let effect = TransformEffect::Split {
        whole: select(&opened, 1),
        cut: token(&opened, 1),
        left: PredicateHolder(1),
        right: PredicateHolder(2),
    };
    assert_eq!(
        apply(
            &opened,
            &f,
            &d,
            &helper(&d, InductionRule::Split),
            &args,
            effect
        ),
        error(PredicateError::OutstandingCleanup)
    );
}

#[test]
fn transformed_packages_use_existing_unfold_and_cleanup_consumers() {
    let (f, d, s, suffix, head) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
    let args = arguments(&f, &suffix);
    let separated = apply(
        &s,
        &f,
        &d,
        &helper(&d, InductionRule::Split),
        &args,
        split(&s, child(&s, 0)),
    )
    .unwrap();
    // The split left's new non-null endpoint must work with ordinary unfolding.
    let mut left_args = f.parameters.clone();
    left_args[1] = suffix[0];
    left_args[3] = suffix[2];
    let mut state = separated;
    for (holder, tail, parameters) in [(0, 2, left_args), (1, 3, suffix)] {
        state = run(
            &state,
            &f,
            &d,
            &StepEffect::Unfold {
                holder: PredicateHolder(holder),
                instance: token(&state, holder),
                parameters,
                witnesses: vec![None],
                tail: PredicateHolder(tail),
            },
        )
        .unwrap();
    }
    // Finish empty obligations while their frozen endpoints are still live.
    for holder in [2, 3] {
        let instance = token(&state, holder);
        for effect in [
            EmptyEffect::Unfold {
                holder: PredicateHolder(holder),
                instance,
            },
            EmptyEffect::Finish {
                holder: PredicateHolder(holder),
                instance,
            },
        ] {
            state = transfer_empty(&state, &f.memory, &d, 0, &effect).unwrap();
        }
    }
    for (holder, binding) in [(1, head), (0, f.head)] {
        state = super::lifecycle::free(&state, &f, binding);
        state = run(
            &state,
            &f,
            &d,
            &StepEffect::Finish {
                holder: PredicateHolder(holder),
                instance: token(&state, holder),
                opening: state.inductive_opening(PredicateHolder(holder)).unwrap(),
                tail: TailDisposition::Finished,
            },
        )
        .unwrap();
    }
    assert_eq!(state.predicate_instance_count(), 0);
    assert!(state.predicates.sealed_inductive.is_empty());
    assert!(
        state
            .allocations
            .values()
            .all(|a| a.liveness() == LivenessState::Dead)
    );
    assert!(state.check_predicate_boundary(&[]).is_ok());
}

#[test]
fn single_link_and_empty_segments_use_the_same_atomic_adapter() {
    let mut f = super::decomposition::profile();
    f.definition.parameters.truncate(2);
    f.definition.base.relations.clear();
    f.definition.step.relations.clear();
    f.definition.step.children[0].truncate(2);
    f.parameters.truncate(2);
    let (f, d, empty) = setup_fixture(f);
    let full = run(
        &empty,
        &f,
        &d,
        &StepEffect::Fold {
            holder: PredicateHolder(0),
            parameters: f.parameters.clone(),
            witnesses: vec![None],
            head: f.head,
            tail: PredicateHolder(0),
            tail_instance: token(&empty, 0),
        },
    );
    // Fold uses separate source/destination holders; the transform may replace
    // its consumed source holder only after its complete preflight succeeds.
    assert_eq!(full, error(PredicateError::HolderOccupied));
    let full = run(
        &empty,
        &f,
        &d,
        &StepEffect::Fold {
            holder: PredicateHolder(1),
            parameters: f.parameters.clone(),
            witnesses: vec![None],
            head: f.head,
            tail: PredicateHolder(0),
            tail_instance: token(&empty, 0),
        },
    )
    .unwrap();
    for (s, holder, cut, root) in [
        (&empty, 0, token(&empty, 0), f.parameters[1]),
        (&full, 1, child(&full, 1), f.parameters[0]),
    ] {
        let args = [root, f.parameters[1], f.parameters[1]];
        let effect = TransformEffect::Split {
            whole: select(s, holder),
            cut,
            left: PredicateHolder(0),
            right: PredicateHolder(1),
        };
        let separated = apply(s, &f, &d, &helper(&d, InductionRule::Split), &args, effect).unwrap();
        let joined = apply(
            &separated,
            &f,
            &d,
            &helper(&d, InductionRule::Concatenate),
            &args,
            concat(&separated),
        )
        .unwrap();
        assert_eq!(joined.predicate_instance_count(), 1);
        assert_eq!(
            joined.predicates.sealed_inductive.len(),
            s.predicates.sealed_inductive.len()
        );
    }
}

#[test]
fn concatenate_checks_the_entire_owned_footprint_not_only_root_inequality() {
    use super::super::super::decomposition::{DecompositionRequest, check_decomposition};
    use super::super::super::instance::snapshot_value;
    let (f, d, s, suffix, _) = nested_with(setup_fixture(super::decomposition::profile()), false);
    let args = arguments(&f, &suffix);
    let separated = apply(
        &s,
        &f,
        &d,
        &helper(&d, InductionRule::Split),
        &args,
        split(&s, child(&s, 0)),
    )
    .unwrap();
    for offset in [0, 8] {
        let mut input = separated.clone();
        let endpoint = AbstractPointer::new(
            AbstractProvenance::Known(AbstractAllocationId::new(1)),
            U64Interval::exact(offset),
            GuaranteedAlignment::new(8).unwrap(),
        );
        let value = VirValue {
            id: VirValueId::new(99),
            ty: f.parameters[0].ty,
        };
        input
            .define_value(value.id, AbstractValue::Pointer(endpoint))
            .unwrap();
        let frozen = snapshot_value(
            BranchValue::Address {
                pointee: f.node,
                value: endpoint,
            },
            &mut LogicBudget::default(),
        )
        .unwrap();
        // Independently valid right package B..endpoint and empty child. The
        // endpoint is in the left head's allocation, at its root or interior.
        let base = child(&input, 1);
        let right = input
            .predicates
            .inductive
            .get_mut(&PredicateHolder(1))
            .unwrap();
        right.arguments[1] = frozen.clone();
        right.witnesses[0] = frozen.clone();
        let tail = input.predicates.sealed_inductive.get_mut(&base).unwrap();
        tail.arguments[0] = frozen.clone();
        tail.arguments[1] = frozen;
        input
            .allocations
            .get_mut(&AbstractAllocationId::new(0))
            .unwrap()
            .record_address_content(ByteRange::new(16, 24).unwrap(), f.raw, endpoint);
        for h in [0, 1] {
            check_decomposition(
                &input,
                DecompositionRequest {
                    holder: PredicateHolder(h),
                    instance: token(&input, h),
                    cut: child(&input, h),
                    module: 0,
                },
                &mut LogicBudget::default(),
            )
            .unwrap();
        }
        let mut args = args.clone();
        args[2] = value;
        assert_eq!(
            apply(
                &input,
                &f,
                &d,
                &helper(&d, InductionRule::Concatenate),
                &args,
                concat(&input)
            ),
            error(PredicateError::InvalidBinding)
        );
    }
}

#[test]
fn live_address_distinction_requires_current_interior_evidence() {
    let (f, _, state, _, _) = nested_with(setup_fixture(super::decomposition::profile()), false);
    let AbstractValue::Pointer(a) = state.values[&f.head.pointer] else {
        panic!()
    };
    let at = |offset| {
        AbstractPointer::new(
            AbstractProvenance::Known(AbstractAllocationId::new(0)),
            U64Interval::exact(offset),
            GuaranteedAlignment::one(),
        )
    };
    assert_eq!(current_address_equality(&state, a, at(0)), Some(false));
    assert_eq!(current_address_equality(&state, a, at(8)), Some(false));
    assert_eq!(current_address_equality(&state, a, at(24)), None);
    let mut missing = state.clone();
    missing.allocations.remove(&AbstractAllocationId::new(0));
    assert_eq!(current_address_equality(&missing, a, at(0)), None);
    let unknown = AbstractPointer::new(
        AbstractProvenance::Unknown,
        U64Interval::unknown(),
        GuaranteedAlignment::one(),
    );
    assert_eq!(current_address_equality(&state, a, unknown), None);
}

#[test]
fn transformed_opaque_suffix_returns_only_with_its_unique_entry_origin() {
    use crate::verifier::resource::inductive::boundary::{assume_parameter, return_parameter};
    let (f, d, mut abi, suffix, suffix_head) =
        nested_with(setup_fixture(super::decomposition::profile()), false);
    // Start an independent body world with real owner carriers. Only the
    // boundary adapter may introduce the opaque entry responsibility.
    for entry in abi
        .predicates
        .inductive
        .values()
        .chain(abi.predicates.sealed_inductive.values())
    {
        if let Some(head) = entry.construction.carrier() {
            abi.values.insert(
                head.binding.unwrap().permission,
                AbstractValue::Permission(head.permission),
            );
        }
    }
    abi.predicates = PredicateLedger::new();
    let (entry, assumption) = assume_parameter(
        &abi,
        &f.memory,
        &d,
        PredicateHolder(1),
        &suffix,
        suffix_head,
        &mut LogicBudget::default(),
    )
    .unwrap();
    let origin = token(&entry, 1);
    let whole = run(
        &entry,
        &f,
        &d,
        &StepEffect::Fold {
            holder: PredicateHolder(0),
            parameters: f.parameters.clone(),
            witnesses: vec![None; d.body.step.witnesses.len()],
            head: f.head,
            tail: PredicateHolder(1),
            tail_instance: origin,
        },
    )
    .unwrap();
    let h = helper(&d, InductionRule::Split);
    let args = arguments(&f, &suffix);
    let separated = apply(&whole, &f, &d, &h, &args, split(&whole, origin)).unwrap();
    let current = token(&separated, 1);
    assert_ne!(current, origin);
    assert_eq!(
        separated.predicates.inductive[&PredicateHolder(1)].opaque_origin,
        Some(origin)
    );
    assert_eq!(
        separated.predicates.inductive[&PredicateHolder(0)].opaque_origin,
        None
    );
    assert!(
        separated
            .predicates
            .sealed_inductive
            .values()
            .all(|p| p.opaque_origin.is_none())
    );
    let restore = |state: &ResourceState, budget: &mut LogicBudget| {
        return_parameter(state, &assumption, PredicateHolder(1), &suffix, budget)
    };
    let before = separated.clone();
    let restored = restore(&separated, &mut LogicBudget::default()).unwrap();
    assert_eq!(separated, before);
    assert!(
        restored
            .inductive_predicate_instance(PredicateHolder(1))
            .is_none()
    );
    assert!(
        matches!(restored.value(suffix_head.permission), Some(AbstractValue::Permission(p))
        if p.availability() == PermissionAvailability::Available)
    );
    assert!(
        restore(&restored, &mut LogicBudget::default()).is_err(),
        "obligation was consumed"
    );
    // Refreshed origin does not make an old package selector usable again.
    assert!(
        constructor_cut(
            &separated,
            PackageSelection {
                holder: PredicateHolder(1),
                instance: origin
            },
            0,
            &mut LogicBudget::default()
        )
        .is_err()
    );
    for mutation in 0..8 {
        let mut bad = separated.clone();
        let p = bad
            .predicates
            .inductive
            .get_mut(&PredicateHolder(1))
            .unwrap();
        match mutation {
            0 => p.opaque_origin = None,
            1 => p.opaque_origin = Some(current),
            2 => p.opaque_origin = Some(InductiveInstanceId(u64::MAX)),
            3 => p.arguments.swap(0, 1),
            4 => p.stale = true,
            5 => {
                let mut retired = entry.predicates.inductive[&PredicateHolder(1)].clone();
                retired.construction = super::super::super::instance::Construction::Base;
                retired.opaque_origin = None;
                bad.predicates
                    .inductive
                    .insert(PredicateHolder(99), retired);
            }
            6 => {
                // No duplicate physical carrier is needed to reject a reused
                // logical origin: the independent prefix carries this owner.
                let original = p.opaque_origin;
                let other = bad
                    .predicates
                    .inductive
                    .get_mut(&PredicateHolder(0))
                    .unwrap();
                let head = other.construction.carrier().unwrap().clone();
                other.construction = super::super::super::instance::Construction::Opaque(head);
                other.witnesses.clear();
                other.opaque_origin = original;
            }
            _ => {
                let base = bad.predicates.sealed_inductive.values_mut().next().unwrap();
                base.opaque_origin = Some(origin);
            }
        }
        let before = bad.clone();
        assert!(
            restore(&bad, &mut LogicBudget::default()).is_err(),
            "mutation {mutation}"
        );
        assert_eq!(bad, before, "failed boundary adaptation is atomic");
    }
    let mut exhausted = LogicBudget::default();
    exhausted
        .charge(crate::predicate_logic::MAX_SUBSTITUTION_NODES)
        .unwrap();
    assert!(restore(&separated, &mut exhausted).is_err());
}

#[test]
fn repeated_split_concat_keeps_one_origin_and_refreshes_every_suffix_generation() {
    let (f, d, mut state, suffix, _) =
        nested_with(setup_fixture(super::decomposition::profile()), true);
    let origin = child(&state, 0);
    let args = arguments(&f, &suffix);
    let split_rule = helper(&d, InductionRule::Split);
    let concat_rule = helper(&d, InductionRule::Concatenate);
    let mut generations = BTreeSet::new();
    for _ in 0..3 {
        let cut = child(&state, 0);
        state = apply(&state, &f, &d, &split_rule, &args, split(&state, cut)).unwrap();
        assert!(generations.insert(token(&state, 1)));
        assert_eq!(
            state.predicates.inductive[&PredicateHolder(1)].opaque_origin,
            Some(origin)
        );
        state = apply(&state, &f, &d, &concat_rule, &args, concat(&state)).unwrap();
        let child = &state.predicates.sealed_inductive[&child(&state, 0)];
        assert!(generations.insert(child.id));
        assert_eq!(child.opaque_origin, Some(origin));
        assert_eq!(
            state.predicates.inductive[&PredicateHolder(0)].opaque_origin,
            None
        );
    }
}
