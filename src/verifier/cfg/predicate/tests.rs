//! Located-transfer tests using real instructions and independently validated
//! local recursive tables. Cross-boundary profiles remain gated.
use super::*;
use crate::predicate_logic::{inductive::*, *};
use crate::{
    InductivePredicateAction as Request, InductivePredicateActionKind as Kind,
    InductivePredicateCarrier as Carrier, PredicateBody, VirConstant, VirMemoryAccess,
    VirMemoryTypeKind, VirPredicateAction, VirPredicateBinding, VirUnit, VirValidationErrorKind,
};

fn fixture() -> VirUnit {
    let source = crate::SourceFile::from_text(
        "located-inductive.nera",
        "struct Node { value:u64, next:ptr<Node>, }
        predicate Seed(p:ptr<Node>) { owns(p); initialized(p,0usize..1usize); }
        fn main()->u64 { let p=alloc<Node>(1); let end=null<Node>(); let value=7;
            *p=Node {value:7,next:end}; fold Seed(p); assert true;
            unfold Seed(p); free(p); finish Seed(p); return 0; }",
    );
    let output = crate::analyze(&source);
    let mut unit = output
        .vir()
        .expect("admitted finite fixture")
        .as_unit()
        .clone();
    let node = unit.specs.predicates()[0]
        .representation
        .as_ref()
        .unwrap()
        .as_finite()
        .unwrap()
        .resources[0]
        .pointee;
    let VirMemoryTypeKind::Struct { fields } = unit.memory.kind(node.ty).unwrap() else {
        panic!()
    };
    let word_ty = unit.memory.field(fields[0]).unwrap().ty;
    let word = VirMemoryAccess::new(word_ty, unit.memory.types[word_ty.index()].layout);
    unit.specs.predicates_mut()[0].representation =
        Some(PredicateBody::Inductive(Box::new(InductiveDefinition {
            parameters: ["head", "end"]
                .into_iter()
                .map(|name| InductiveBinder {
                    name: name.into(),
                    ty: LogicType::Address(node),
                })
                .collect(),
            guard: AddressRelation {
                left: InductiveTerm::Parameter(0),
                right: InductiveTerm::Parameter(1),
                equal: true,
            },
            base: InductiveBranch::default(),
            step: InductiveBranch {
                witnesses: vec![InductiveWitness {
                    binder: InductiveBinder {
                        name: "value".into(),
                        ty: LogicType::U64,
                    },
                    default: Some(InductiveTerm::Scalar {
                        branch: BranchId::Step,
                        expression: LogicExpression {
                            root: 0,
                            nodes: vec![LogicNode {
                                ty: LogicType::U64,
                                kind: LogicNodeKind::Observe {
                                    resource: 0,
                                    offset: 0,
                                    access: word,
                                    time: ObservationTime::Current,
                                },
                            }],
                        },
                    }),
                }],
                owns: vec![InductiveTerm::Parameter(0)],
                initialized: vec![InductiveTerm::Parameter(0)],
                children: vec![vec![
                    InductiveTerm::Field { root: 0, field: 1 },
                    InductiveTerm::Parameter(1),
                ]],
                ..Default::default()
            },
        })));
    let block = &unit.runtime.functions[0].blocks[0];
    let constant = |expected| {
        block
            .instructions
            .iter()
            .find_map(|i| match i.instruction {
                VirInstruction::Constant { result, value } if value == expected => Some(result.id),
                _ => None,
            })
            .unwrap()
    };
    let end = constant(VirConstant::NullPointer(node));
    let value = constant(VirConstant::U64(7));
    let Action::Fold { bindings, .. } = &unit.specs.predicate_actions()[0].kind else {
        panic!()
    };
    let head = bindings[0];
    for action in unit.specs.predicate_actions_mut() {
        let carrier = Carrier::Step { head, tail: 9 };
        let kind = match action.kind {
            Action::Fold { .. } => Kind::Fold {
                carrier,
                witnesses: vec![Some(value)],
            },
            Action::Unfold { .. } => Kind::Unfold {
                carrier,
                witnesses: vec![None],
            },
            Action::Finish { .. } => Kind::Finish {
                head: Some(head),
                tail: Some(9),
            },
            _ => panic!(),
        };
        action.kind = Action::Inductive(Request {
            opened: vec![],
            holder: 1,
            parameters: vec![head.pointer, end],
            kind,
        });
        action.witnesses = Default::default();
    }
    let actions = unit.specs.predicate_actions_mut();
    let mut tail = actions[0].clone();
    tail.kind = Action::Inductive(Request {
        opened: vec![],
        holder: 9,
        parameters: vec![end, end],
        kind: Kind::Fold {
            carrier: Carrier::Base,
            witnesses: vec![],
        },
    });
    actions.insert(0, tail.clone());
    tail.location = actions.last().unwrap().location;
    request_mut(&mut tail).kind = Kind::Unfold {
        carrier: Carrier::Base,
        witnesses: vec![],
    };
    actions.push(tail.clone());
    request_mut(&mut tail).kind = Kind::Finish {
        head: None,
        tail: None,
    };
    actions.push(tail);
    for (id, action) in actions.iter_mut().enumerate() {
        action.id = id as u32;
    }
    assert_local_admitted(&unit);
    unit
}
fn request_mut(action: &mut VirPredicateAction) -> &mut Request<VirValueId, VirPredicateBinding> {
    let Action::Inductive(request) = &mut action.kind else {
        panic!()
    };
    request
}
fn assert_local_admitted(unit: &VirUnit) {
    unit.validate().unwrap();
}

fn location(unit: &VirUnit, ordinal: usize) -> VirLocation {
    VirLocation::Instruction {
        function: unit.runtime.functions[0].id,
        block: unit.runtime.functions[0].blocks[0].id,
        ordinal: ordinal as u64,
    }
}
pub(super) fn instruction(state: &ResourceState, unit: &VirUnit, ordinal: usize) -> ResourceState {
    let result = crate::verifier::transfer_instruction_with_memory(
        state,
        &unit.runtime.functions[0].blocks[0].instructions[ordinal],
        &unit.memory,
    )
    .unwrap();
    assert!(
        result.all_obligations_proven(),
        "instruction {ordinal}: {:?}",
        result.obligations()
    );
    assert!(result.state().path_condition().is_reachable());
    result.state().clone()
}
pub(super) fn before(unit: &VirUnit, target: VirLocation) -> ResourceState {
    let mut state = ResourceState::new();
    for ordinal in 0..unit.runtime.functions[0].blocks[0].instructions.len() {
        state = instruction(&state, unit, ordinal);
        if location(unit, ordinal) == target {
            return state;
        }
        let obligations = apply_unit(unit, location(unit, ordinal), &mut state).unwrap();
        assert!(
            obligations
                .iter()
                .all(|o| o.obligation.status() == ObligationStatus::Proven)
        );
    }
    panic!("missing instruction boundary")
}

#[test]
fn repartition_rolls_back_the_first_fold_if_the_second_owner_has_no_permission() {
    let src = include_str!("../../../../spec/cases/modules/intrusive/splice.nera");
    let (defs, body) = src.split_once("pub fn create").unwrap();
    let defs = defs.split_once("predicate Linked").unwrap().1;
    let init = body
        .split_once("{\n")
        .unwrap()
        .1
        .split_once("    return List")
        .unwrap()
        .0;
    let remove = body
        .split_once("    unfold Linked(h,a,b);")
        .unwrap()
        .1
        .split_once("    let rest=")
        .unwrap()
        .0;
    let text = format!(
        "struct Node {{ value:u64, prev:ptr<Node>, next:ptr<Node>, }}\npredicate Linked{defs}fn main()->u64 {{\n{init}\n    unfold Linked(h,a,b);{remove}\n    assert true;\n    unfold Detached(a); free(a); finish Detached(a);\n    unfold Pair(h,b); free(b); free(h); finish Pair(h,b); return 0; }}"
    );
    let source = crate::SourceFile::from_text("parts.nera", &text);
    let output = crate::analyze(&source);
    let unit = output.vir().unwrap().as_unit();
    let actions = unit.specs.predicate_actions();
    let at = actions[2].location;
    assert_eq!(at, actions[3].location);
    let Action::Fold { bindings, .. } = &actions[3].kind else {
        panic!()
    };
    let owner = bindings[0].permission;
    let input = before(unit, at);
    let mut complete = input.clone();
    let observations = apply_unit(unit, at, &mut complete).unwrap();
    assert_eq!(observations.len(), 2);
    assert!(
        observations
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Proven)
    );
    assert_eq!(complete.predicate_instances().len(), 2);
    // Each output must seal its own declaration without changing the heap.
    let module = unit
        .source_map
        .source_span_for_origin(unit.specs.predicates()[actions[2].predicate.get() as usize].origin)
        .unwrap()
        .source
        .get();
    let folds = decode_folds(unit, &[&actions[2], &actions[3]], module).unwrap();
    assert_eq!(input.allocations(), complete.allocations());
    for (holder, definition, _) in &folds {
        let result = &complete.predicate_instances()[holder];
        assert!(result.is_folded());
        assert_eq!(result.declaration(), definition.id());
    }
    use crate::predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES};
    let mut budget = LogicBudget::default();
    assert_eq!(
        input
            .fold_product(&unit.memory, &folds, &mut budget)
            .unwrap(),
        complete
    );
    let cost = MAX_SUBSTITUTION_NODES - budget.remaining();
    for n in [cost - 1, cost] {
        let mut budget = LogicBudget::default();
        budget.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
        let mut pending = input.clone();
        let result = pending.try_replace(|s| s.fold_product(&unit.memory, &folds, &mut budget));
        if n < cost {
            assert_eq!(result, Err(PredicateError::Budget));
            assert_eq!(pending, input);
        } else {
            assert_eq!(result, Ok(()));
            assert_eq!(pending, complete);
        }
    }
    let mut replay = complete.clone();
    let duplicate = apply_unit(unit, at, &mut replay).unwrap();
    assert!(
        duplicate
            .iter()
            .all(|o| o.obligation.status() != ObligationStatus::Proven)
    );
    assert_eq!(replay, complete);
    // Re-run with a third, unrelated folded owner at the same boundary.
    let framed = text.replace("let h=alloc<Node>(1);", "let z=alloc<Node>(1); z.value=12; z.prev=null<Node>(); z.next=null<Node>(); fold Detached(z); let h=alloc<Node>(1);")
        .replace("return 0;", "unfold Detached(z); free(z); finish Detached(z); return 0;");
    let source = crate::SourceFile::from_text("framed.nera", &framed);
    let output = crate::analyze(&source);
    let framed = output.vir().unwrap().as_unit();
    let actions = framed.specs.predicate_actions();
    let mut state = before(framed, actions[3].location);
    let snapshot = state.clone();
    let folds = decode_folds(framed, &[&actions[3], &actions[4]], module).unwrap();
    let expected = snapshot
        .fold_product(&framed.memory, &folds, &mut LogicBudget::default())
        .unwrap();
    let findings = apply_unit(framed, actions[3].location, &mut state).unwrap();
    assert!(
        findings
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Proven)
    );
    assert_eq!(state, expected);
    let (holder, untouched) = snapshot
        .predicate_instances()
        .iter()
        .find(|(_, p)| p.is_folded())
        .unwrap();
    assert_eq!(&state.predicate_instances()[holder], untouched);
    assert_eq!(state.predicate_instances().len(), 3);
    let mut broken = input;
    let Some(AbstractValue::Permission(p)) = broken.value(owner).copied() else {
        panic!()
    };
    *broken.value_mut(owner).unwrap() =
        AbstractValue::Permission(p.with_availability(crate::PermissionAvailability::Consumed));
    let snapshot = broken.clone();
    let rejected = apply_unit(unit, at, &mut broken).unwrap();
    assert_eq!(rejected.len(), 2);
    assert!(
        rejected
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Unknown)
    );
    assert_eq!(broken, snapshot);
    assert_eq!(broken.predicate_instances().len(), 1);
    assert!(
        !broken
            .predicate_instances()
            .values()
            .next()
            .unwrap()
            .is_folded()
    );
}

mod components;

#[test]
fn located_recursive_actions_follow_real_instruction_order_and_replay_exactly() {
    let unit = fixture();
    let run = || {
        let mut state = ResourceState::new();
        let mut findings = Vec::new();
        let block = &unit.runtime.functions[0].blocks[0];
        assert!(
            apply_unit(
                &unit,
                VirLocation::BlockEntry {
                    function: unit.runtime.functions[0].id,
                    block: block.id
                },
                &mut state
            )
            .unwrap()
            .is_empty()
        );
        for ordinal in 0..block.instructions.len() {
            state = instruction(&state, &unit, ordinal);
            let obligations = apply_unit(&unit, location(&unit, ordinal), &mut state).unwrap();
            for obligation in obligations {
                assert_eq!(obligation.obligation.status(), ObligationStatus::Proven);
                findings.push((obligation.origin, obligation.finding, obligation.obligation));
            }
        }
        assert_eq!(findings.len(), 6);
        assert_eq!(state.predicate_instance_count(), 0);
        state.check_predicate_boundary(&[]).unwrap();
        (state, findings)
    };
    assert_eq!(
        run(),
        run(),
        "closure replay must preserve identities and findings"
    );
}

#[test]
fn closed_head_cannot_be_freed_and_unfinished_packages_cannot_cross_boundary() {
    let unit = fixture();
    let loc = unit.specs.predicate_actions()[0].location;
    let mut state = before(&unit, loc);
    let obligations = apply_unit(&unit, loc, &mut state).unwrap();
    assert_eq!(obligations.len(), 2);
    assert!(
        obligations
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Proven)
    );
    assert!(
        state
            .inductive_predicate_instance(PredicateHolder(1))
            .unwrap()
            .is_folded()
    );
    assert_eq!(
        state.check_predicate_boundary(&[PredicateHolder(1)]),
        Err(crate::verifier::PredicateError::OutstandingCleanup),
    );
    let free = unit.runtime.functions[0].blocks[0]
        .instructions
        .iter()
        .find(|i| matches!(i.instruction, VirInstruction::Free { .. }))
        .unwrap();
    let result =
        crate::verifier::transfer_instruction_with_memory(&state, free, &unit.memory).unwrap();
    let VirInstruction::Free { permission, .. } = free.instruction else {
        panic!()
    };
    assert!(result.obligations().iter().any(|o| {
        o.kind() == ResourceObligationKind::PermissionAvailable { permission }
            && o.status() == ObligationStatus::Refuted
    }));
    // The consumed empty tail holder may be reused for a new empty package.
    // Repeating the parent fold itself must fail without any state changes.
    let mut repeated = unit.clone();
    repeated.specs.predicate_actions_mut()[2].kind = unit.specs.predicate_actions()[1].kind.clone();
    assert_local_admitted(&repeated);
    let repeated_location = repeated.specs.predicate_actions()[2].location;
    let mut state = before(&unit, repeated_location);
    let input = state.clone();
    let obligations = apply_unit(&repeated, repeated_location, &mut state).unwrap();
    assert_eq!(obligations.len(), 1);
    assert_eq!(
        obligations[0].obligation.status(),
        ObligationStatus::Unknown
    );
    assert_eq!(
        input, state,
        "duplicate folds must not mutate ledger counters"
    );
}

#[test]
fn a_missing_tail_is_an_unproven_action_and_cannot_create_head_authority() {
    let mut unit = fixture();
    let loc = unit.specs.predicate_actions()[0].location;
    let mut state = before(&unit, loc);
    let Kind::Fold {
        carrier: Carrier::Step { tail, .. },
        ..
    } = &mut request_mut(&mut unit.specs.predicate_actions_mut()[1]).kind
    else {
        panic!()
    };
    *tail = 99;
    assert_local_admitted(&unit);
    let obligations = apply_unit(&unit, loc, &mut state).unwrap();
    assert_eq!(obligations[0].obligation.failure(), None);
    assert_eq!(
        obligations[1].obligation.failure(),
        Some(crate::ResourceFailure::Predicate(
            PredicateError::MissingHolder
        ))
    );
    assert_eq!(obligations[0].obligation.status(), ObligationStatus::Proven);
    assert_eq!(
        obligations[1].obligation.status(),
        ObligationStatus::Unknown
    );
    assert!(
        state
            .inductive_predicate_instance(PredicateHolder(1))
            .is_none()
    );
    assert!(
        state
            .inductive_predicate_instance(PredicateHolder(9))
            .is_some()
    );
    assert_eq!(
        obligations[1].finding.site(),
        VerifierFindingSite::Spec {
            location: crate::VirSpecLocation::Runtime(loc),
            entity: crate::verifier::VerifierSpecEntity::PredicateAction(1),
            occurrence: None,
        }
    );
}

#[test]
fn unreachable_locations_do_not_allocate_packages_or_emit_obligations() {
    let unit = fixture();
    let mut state = ResourceState::unreachable();
    let before = state.clone();
    for action in unit.specs.predicate_actions() {
        assert!(
            apply_unit(&unit, action.location, &mut state)
                .unwrap()
                .is_empty()
        );
    }
    assert_eq!(state, before);
}

#[test]
fn same_location_actions_keep_table_order_and_later_success_keeps_failed_obligations() {
    let mut unit = fixture();
    let actions = unit.specs.predicate_actions_mut();
    actions.swap(0, 1); // Parent request precedes the actual tail package.
    actions[0].id = 0;
    actions[1].id = 1;
    assert_local_admitted(&unit);
    let mut state = ResourceState::new();
    let mut statuses = Vec::new();
    for ordinal in 0..unit.runtime.functions[0].blocks[0].instructions.len() {
        state = instruction(&state, &unit, ordinal);
        for obligation in apply_unit(&unit, location(&unit, ordinal), &mut state).unwrap() {
            statuses.push(obligation.obligation.status());
        }
    }
    assert_eq!(
        statuses,
        vec![
            ObligationStatus::Unknown,
            ObligationStatus::Proven,
            ObligationStatus::Unknown,
            ObligationStatus::Unknown,
            ObligationStatus::Proven,
            ObligationStatus::Proven,
        ]
    );
    // Ordinary free and the unrelated empty package cleanup can succeed; the
    // failed parent actions still prevent publication of a proof.
    assert_eq!(state.predicate_instance_count(), 0);
    state.check_predicate_boundary(&[]).unwrap();
}

#[test]
fn refold_binds_the_current_opening_without_changing_parent_identity() {
    let mut unit = fixture();
    let loc = unit.specs.predicate_actions()[2].location;
    let mut state = before(&unit, loc);
    let original = state
        .inductive_predicate_instance(PredicateHolder(1))
        .unwrap()
        .id();
    let actions = unit.specs.predicate_actions_mut();
    let mut refold = actions[1].clone();
    refold.location = loc;
    let unfold = actions[2].clone();
    actions.insert(3, refold);
    actions.insert(4, unfold);
    for (id, action) in actions.iter_mut().enumerate() {
        action.id = id as u32;
    }
    assert_local_admitted(&unit);
    let obligations = apply_unit(&unit, loc, &mut state).unwrap();
    assert_eq!(obligations.len(), 3);
    assert!(
        obligations
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Proven)
    );
    let reopened = state
        .inductive_predicate_instance(PredicateHolder(1))
        .unwrap();
    assert_eq!(reopened.id(), original);
    assert!(!reopened.is_folded());
    let VirLocation::Instruction { ordinal, .. } = loc else {
        panic!()
    };
    for ordinal in ordinal as usize + 1..unit.runtime.functions[0].blocks[0].instructions.len() {
        state = instruction(&state, &unit, ordinal);
        assert!(
            apply_unit(&unit, location(&unit, ordinal), &mut state)
                .unwrap()
                .iter()
                .all(|o| o.obligation.status() == ObligationStatus::Proven)
        );
    }
    state.check_predicate_boundary(&[]).unwrap();
}

#[test]
fn malformed_actuals_and_missing_finding_fail_before_committing_an_action() {
    let original = fixture();
    let loc = original.specs.predicate_actions()[2].location;
    let state = before(&original, loc);
    for mutation in 0..4 {
        let mut unit = original.clone();
        let action = &mut unit.specs.predicate_actions_mut()[2];
        match mutation {
            0 => request_mut(action).parameters[0] = VirValueId::new(u32::MAX),
            1 => {
                let Kind::Unfold {
                    carrier: Carrier::Step { head, .. },
                    ..
                } = &mut request_mut(action).kind
                else {
                    panic!()
                };
                head.permission = head.pointer;
            }
            2 => {
                let request = request_mut(action);
                let Kind::Unfold { witnesses, .. } = &mut request.kind else {
                    panic!()
                };
                witnesses[0] = Some(request.parameters[0]);
            }
            _ => action.origin = crate::VirOriginId::new(u32::MAX),
        }
        assert!(unit.validate().is_err());
        let mut output = state.clone();
        assert!(
            matches!(apply_unit(&unit, loc, &mut output), Err(CfgAnalysisError::InvalidFinding { location }) if location == loc)
        );
        assert_eq!(output, state, "mutation {mutation}");
    }
    // Even real SSA IDs may not be read at a location before their definition.
    let mut unit = original.clone();
    let action = &mut unit.specs.predicate_actions_mut()[0];
    action.location = VirLocation::BlockEntry {
        function: loc.function(),
        block: loc.block().unwrap(),
    };
    let entry = action.location;
    assert_eq!(
        unit.validate().unwrap_err().kind(),
        &VirValidationErrorKind::InvalidPredicateAction(0)
    );
    let mut output = ResourceState::new();
    assert!(apply_unit(&unit, entry, &mut output).is_err());
    assert_eq!(output, ResourceState::new());
}

#[test]
fn located_unfold_preserves_frozen_witnesses_and_reports_failed_refresh_atomically() {
    use crate::verifier::resource::inductive::{
        InductiveResourceDefinition, InductiveWitnessReference,
    };
    use crate::verifier::{AbstractProvenance, AbstractValue, ByteRange, U64Interval};
    let unit = fixture();
    let loc = unit.specs.predicate_actions()[2].location;
    let closed = before(&unit, loc);
    let Action::Inductive(request) = &unit.specs.predicate_actions()[2].kind else {
        panic!()
    };
    let Some(head) = request.head() else { panic!() };
    let Some(AbstractValue::Pointer(pointer)) = closed.value(head.pointer) else {
        panic!()
    };
    let AbstractProvenance::Known(allocation) = pointer.provenance() else {
        panic!()
    };
    let predicate = &unit.specs.predicates()[0];
    let Some(PredicateBody::Inductive(body)) = &predicate.representation else {
        panic!()
    };
    let Some(InductiveTerm::Scalar { expression, .. }) = &body.step.witnesses[0].default else {
        panic!()
    };
    let LogicNodeKind::Observe { access, .. } = expression.nodes[0].kind else {
        panic!()
    };
    let mut changed = closed.clone();
    changed
        .allocation_mut(allocation)
        .unwrap()
        .record_scalar_content(
            ByteRange::new(0, 8).unwrap(),
            access,
            AbstractValue::U64(U64Interval::exact(6)),
        );
    let before = changed.clone();
    let obligations = apply_unit(&unit, loc, &mut changed).unwrap();
    assert_eq!(obligations.len(), 1);
    assert_eq!(
        obligations[0].obligation.status(),
        ObligationStatus::Unknown
    );
    assert_eq!(
        obligations[0].finding.site(),
        VerifierFindingSite::Spec {
            location: crate::VirSpecLocation::Runtime(loc),
            entity: crate::verifier::VerifierSpecEntity::PredicateAction(2),
            occurrence: None,
        }
    );
    assert_eq!(changed, before, "failed refresh cannot expose head or tail");
    let mut opened = closed;
    let obligations = apply_unit(&unit, loc, &mut opened).unwrap();
    assert_eq!(obligations[0].obligation.status(), ObligationStatus::Proven);
    let reference = InductiveWitnessReference {
        holder: PredicateHolder(1),
        instance: opened
            .inductive_predicate_instance(PredicateHolder(1))
            .unwrap()
            .id(),
        opening: opened.inductive_opening(PredicateHolder(1)).unwrap(),
        branch: BranchId::Step,
        binder: 0,
        ty: LogicType::U64,
    };
    let definition = InductiveResourceDefinition {
        declaration: predicate.id,
        module: 0,
        body: body.as_ref().clone(),
    };
    let value = opened
        .opened_inductive_witness(
            &unit.memory,
            &definition,
            0,
            reference,
            &mut LogicBudget::default(),
        )
        .unwrap();
    let crate::predicate_logic::inductive::evaluation::BranchValue::Scalar(value) = value else {
        panic!()
    };
    let LogicValue::Word(value) = value.value else {
        panic!()
    };
    assert_eq!((value.lower, value.upper), (7, 7));
    let VirLocation::Instruction { ordinal, .. } = loc else {
        panic!()
    };
    for ordinal in ordinal as usize + 1..unit.runtime.functions[0].blocks[0].instructions.len() {
        opened = instruction(&opened, &unit, ordinal);
        assert!(
            apply_unit(&unit, location(&unit, ordinal), &mut opened)
                .unwrap()
                .iter()
                .all(|o| o.obligation.status() == ObligationStatus::Proven)
        );
    }
    assert!(
        opened
            .opened_inductive_witness(
                &unit.memory,
                &definition,
                0,
                reference,
                &mut LogicBudget::default()
            )
            .is_err()
    );
    assert_local_admitted(&unit);
}

fn opened_refold_fixture() -> VirUnit {
    let mut unit = fixture();
    let actions = unit.specs.predicate_actions_mut();
    let mut refold = actions[1].clone();
    refold.location = actions[2].location;
    let request = request_mut(&mut refold);
    let Kind::Fold { witnesses, .. } = &mut request.kind else {
        panic!()
    };
    witnesses[0] = None;
    request.opened = vec![crate::InductiveOpenedInput {
        action: 2,
        holder: 1,
        branch: BranchId::Step,
        binder: 0,
    }];
    let unfold = actions[2].clone();
    actions.insert(3, refold);
    actions.insert(4, unfold);
    for (id, action) in actions.iter_mut().enumerate() {
        action.id = id as u32;
    }
    assert_local_admitted(&unit);
    unit
}

#[test]
fn located_opened_refold_consumes_ghost_values_without_ssa_and_expires_old_sources() {
    let mut unit = opened_refold_fixture();
    let loc = unit.specs.predicate_actions()[2].location;
    let mut state = before(&unit, loc);
    let obligations = apply_unit(&unit, loc, &mut state).unwrap();
    assert_eq!(obligations.len(), 3);
    assert!(
        obligations
            .iter()
            .all(|o| o.obligation.status() == ObligationStatus::Proven)
    );
    // The metadata still names a real preceding unfold of this binder, but the
    // current ledger opening came from action 4. Action 2 must no longer work.
    let mut stale = unit.specs.predicate_actions()[3].clone();
    stale.id = 5;
    unit.specs.predicate_actions_mut().insert(5, stale);
    for (id, action) in unit.specs.predicate_actions_mut().iter_mut().enumerate() {
        action.id = id as u32;
    }
    assert_local_admitted(&unit);
    let before = state.clone();
    let action = &unit.specs.predicate_actions()[5];
    assert!(matches!(
        super::inductive::transfer(&unit, action, &unit.specs.predicates()[0], 0, &state),
        Err(ActionFailure::Rejected(_))
    ));
    assert_eq!(state, before);
    // Referring to the actual current unfold is accepted.
    request_mut(&mut unit.specs.predicate_actions_mut()[5]).opened[0].action = 4;
    let action = &unit.specs.predicate_actions()[5];
    assert!(
        super::inductive::transfer(&unit, action, &unit.specs.predicates()[0], 0, &state).is_ok()
    );
}

#[test]
fn independent_vir_and_located_transfer_reject_forged_opened_metadata() {
    let original = opened_refold_fixture();
    let loc = original.specs.predicate_actions()[2].location;
    let state = before(&original, loc);
    for mutation in 0..9 {
        let mut unit = original.clone();
        let action = &mut unit.specs.predicate_actions_mut()[3];
        let request = request_mut(action);
        match mutation {
            0 => request.opened[0].action = 3,
            1 => request.opened[0].action = 1,
            2 => request.opened[0].holder = 9,
            3 => request.opened[0].branch = BranchId::Base,
            4 => request.opened[0].binder = 1,
            5 => request.opened.push(request.opened[0]),
            6 => {
                let Kind::Fold { witnesses, .. } = &mut request.kind else {
                    panic!()
                };
                witnesses[0] = Some(request.parameters[0]);
            }
            7 => request.parameters.swap(0, 1),
            8 => {
                action.location = VirLocation::BlockEntry {
                    function: loc.function(),
                    block: loc.block().unwrap(),
                }
            }
            _ => unreachable!(),
        }
        assert_eq!(
            unit.validate().unwrap_err().kind(),
            &VirValidationErrorKind::InvalidPredicateAction(3),
            "mutation {mutation}"
        );
        assert!(
            matches!(
                super::inductive::transfer(
                    &unit,
                    &unit.specs.predicate_actions()[3],
                    &unit.specs.predicates()[0],
                    0,
                    &state
                ),
                Err(ActionFailure::Invalid)
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn opened_refold_rechecks_current_fields_instead_of_treating_snapshot_as_proof() {
    use crate::verifier::{AbstractProvenance, AbstractValue, ByteRange, U64Interval};
    let unit = opened_refold_fixture();
    let loc = unit.specs.predicate_actions()[2].location;
    let closed = before(&unit, loc);
    let mut opened = super::inductive::transfer(
        &unit,
        &unit.specs.predicate_actions()[2],
        &unit.specs.predicates()[0],
        0,
        &closed,
    )
    .unwrap();
    let Action::Inductive(request) = &unit.specs.predicate_actions()[3].kind else {
        panic!()
    };
    let Some(AbstractValue::Pointer(pointer)) = opened.value(request.head().unwrap().pointer)
    else {
        panic!()
    };
    let AbstractProvenance::Known(allocation) = pointer.provenance() else {
        panic!()
    };
    let Some(PredicateBody::Inductive(body)) = &unit.specs.predicates()[0].representation else {
        panic!()
    };
    let Some(InductiveTerm::Scalar { expression, .. }) = &body.step.witnesses[0].default else {
        panic!()
    };
    let LogicNodeKind::Observe { access, .. } = expression.nodes[0].kind else {
        panic!()
    };
    opened
        .allocation_mut(allocation)
        .unwrap()
        .record_scalar_content(
            ByteRange::new(0, 8).unwrap(),
            access,
            AbstractValue::U64(U64Interval::exact(6)),
        );
    let before = opened.clone();
    assert!(matches!(
        super::inductive::transfer(
            &unit,
            &unit.specs.predicate_actions()[3],
            &unit.specs.predicates()[0],
            0,
            &opened
        ),
        Err(ActionFailure::Rejected(_))
    ));
    assert_eq!(opened, before);
    let mut fresh = unit.specs.predicate_actions()[3].clone();
    request_mut(&mut fresh).opened.clear();
    assert!(
        super::inductive::transfer(&unit, &fresh, &unit.specs.predicates()[0], 0, &opened).is_ok()
    );
}
