//! N01/R3: replay with an opaque suffix and either an opaque prefix (local
//! frame only) or the caller's constructor evidence (whole-segment replay).
use super::*;
use crate::verifier::{
    AbstractAllocation, AbstractPointer, AbstractProvenance, GuaranteedAlignment, U64Interval,
    inductive::{
        boundary::{assume_parameter, check_argument, return_parameter},
        decomposition::{DecompositionRequest, check_decomposition},
    },
};

#[test]
fn cut_relink_and_detach_frame_two_opaque_segments_without_interior_authority() {
    replay(true);
}

#[test]
fn checked_prefix_joins_and_splits_both_windows_with_the_same_opaque_suffix() {
    replay(false);
}

// Regard the window as the entire segment, with its existing incoming
// boundary. Split at the root, authenticate the empty left Base, and join
// back. The sealed suffix's visible slot is free while under the window.
fn empty_prefix_roundtrip(
    unit: &crate::VirUnit,
    state: &ResourceState,
    whole: &Request,
    suffix: &Request,
) -> ResourceState {
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let [a, end, before, last] = whole.parameters[..] else {
        panic!()
    };
    let actuals = vec![a, a, end, before, before, last];
    let helper = |concat: bool| {
        actions
            .iter()
            .find_map(|action| {
                let r = typed_request(unit, action, pred, 0).unwrap();
                (r.uses_helper() && matches!(r.kind, Kind::Concatenate { .. }) == concat)
                    .then_some(r)
            })
            .unwrap()
    };
    let mut split = helper(false);
    split.holder = whole.holder;
    split.parameters.clone_from(&whole.parameters);
    let Kind::Split {
        arguments,
        right,
        steps,
        ..
    } = &mut split.kind
    else {
        panic!()
    };
    *arguments = actuals.clone();
    *right = suffix.holder;
    *steps = 0;
    let parts = transform(unit, pred, 0, state, &split).unwrap();
    let base = parts
        .inductive_predicate_instance(PredicateHolder(whole.holder))
        .unwrap();
    assert_eq!(base.branch(), Some(BranchId::Base));
    let mut join = helper(true);
    join.holder = whole.holder;
    join.parameters.clone_from(&whole.parameters);
    let Kind::Concatenate {
        arguments,
        left,
        right,
        steps,
        ..
    } = &mut join.kind
    else {
        panic!()
    };
    *arguments = actuals;
    *left = whole.holder;
    *right = suffix.holder;
    *steps = 0;
    transform(unit, pred, 0, &parts, &join).unwrap()
}

const WINDOW: &str = include_str!("../../../../../../spec/cases/verify/node-window.nera");

#[test]
fn empty_suffix_is_a_real_base_after_both_edits_and_both_prefix_choices() {
    // End the source segment at B. Neither Q owner exists in this program.
    let source = WINDOW
        .replace("let post=alloc<Entry>(1); let last=alloc<Entry>(1); ", "")
        .replace("let q=&raw mut *post; let z=&raw mut *last; ", "")
        .replace("right.onward=q", "right.onward=end")
        .replace(
            "right.onward == q; assert post.back == b;",
            "right.onward == end;",
        )
        .replace("right.onward == q;", "right.onward == end;")
        .replace("assert last.onward == end;", "")
        .replace("free(last); free(post); ", "")
        .replace("Span(end,end,last,z)", "Span(end,end,right,b)")
        .replace(",z)", ",b)");
    let source = source
        .lines()
        .filter(|l| !l.contains("post") && !l.contains("last.") && !l.contains("Span(last,"))
        .collect::<Vec<_>>()
        .join("\n");
    let output = crate::analyze(&crate::SourceFile::from_text("empty-tail.nera", source));
    let validated = output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()));
    let resolved = validated.resolve().unwrap();
    let report = crate::verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let unit = validated.as_unit();
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let request = |i| typed_request(unit, &actions[i], pred, 0).unwrap();
    let base = request(0);
    let whole = request(2);
    let initial = before(unit, actions[0].location);
    for (start, end, unfold) in [(8, 11, 13..16), (16, 18, 24..26)] {
        let state = before(unit, actions[start].location);
        let group = actions[start..end].iter().collect::<Vec<_>>();
        let folded = relink(unit, &group, pred, 0, &state, &mut LogicBudget::default()).unwrap();
        let mut opened = empty_prefix_roundtrip(unit, &folded, &whole, &base);
        for n in unfold {
            opened = transfer(unit, &actions[n], pred, 0, &opened).unwrap();
            let owner = request(n).head().unwrap().permission;
            assert_eq!(opened.value(owner), initial.value(owner));
        }
        let tail = opened
            .inductive_predicate_instance(PredicateHolder(base.holder))
            .unwrap();
        assert_eq!(tail.branch(), Some(BranchId::Base));
        assert_eq!(opened.allocations(), folded.allocations());
    }
}

fn replay(opaque_prefix: bool) {
    let source = crate::SourceFile::from_text("window.nera", WINDOW);
    let output = crate::analyze(&source);
    let unit = output.vir().unwrap().as_unit();
    let actions = unit.specs.predicate_actions();
    let pred = &unit.specs.predicates()[0];
    let d = definition(pred, 0).unwrap();
    let request = |i: usize| typed_request(unit, &actions[i], pred, 0).unwrap();
    let ordinal = |i: usize| match actions[i].location {
        VirLocation::Instruction { ordinal, .. } => ordinal as usize,
        _ => panic!(),
    };
    let run = |s: &ResourceState, i: usize| transfer(unit, &actions[i], pred, 0, s).unwrap();
    let entry = before(unit, actions[0].location);
    let caller = before(unit, actions[10].location);
    let Kind::Split { arguments, .. } = request(7).kind else {
        panic!()
    };
    let [lead, left, end, prior, pre, last] = arguments[..] else {
        panic!()
    };
    let mut prefix = request(6);
    prefix.parameters = vec![lead, left, prior, pre];
    let suffix = request(2);
    let holder = |r: &Request| PredicateHolder(r.holder);
    let check = |state: &ResourceState, r: &Request| {
        check_argument(
            state,
            &unit.memory,
            &d,
            holder(r),
            &r.parameters,
            r.head().unwrap(),
            &mut LogicBudget::default(),
        )
    };
    // A split proven by the checked helper, followed by two real unfolds,
    // supplies exactly the prefix and suffix we assume below.
    check(&caller, &prefix).unwrap();
    check(&caller, &suffix).unwrap();
    let mut wrong = prefix.clone();
    wrong.parameters[3] = last;
    assert!(check(&caller, &wrong).is_err());
    let allocation = |pointer| {
        let Some(AbstractValue::Pointer(p)) = entry.value(pointer) else {
            panic!()
        };
        let AbstractProvenance::Known(id) = p.provenance() else {
            panic!()
        };
        id
    };
    let mut state = ResourceState::new();
    // No interior allocation or root contents for either opaque segment.
    let hidden = if opaque_prefix {
        vec![pre.id, last.id]
    } else {
        vec![last.id]
    };
    for i in [6, 2, 4, 3, 11]
        .into_iter()
        .chain((!opaque_prefix).then_some(5))
    {
        let binding = request(i).head().unwrap();
        for id in [binding.pointer, binding.permission] {
            state.define_value(id, *entry.value(id).unwrap()).unwrap();
        }
        let id = allocation(binding.pointer);
        let a = entry.allocation(id).unwrap();
        let projected = if i == 2 || (i == 6 && opaque_prefix) {
            AbstractAllocation::new(a.region().unwrap(), a.size_bytes(), a.alignment().bytes())
                .unwrap()
        } else {
            a.clone()
        };
        state.define_allocation(id, projected).unwrap();
    }
    for &id in &hidden {
        state
            .define_value(
                id,
                AbstractValue::Pointer(
                    AbstractPointer::new(
                        AbstractProvenance::Unknown,
                        U64Interval::unknown(),
                        GuaranteedAlignment::one(),
                    )
                    .with_domain(crate::VirPointerDomain::Unknown),
                ),
            )
            .unwrap();
    }
    state.seed_address_origins(actions[0].location.function(), &hidden);
    if opaque_prefix {
        let AbstractValue::Pointer(symbolic) = *state.value(pre.id).unwrap() else {
            panic!()
        };
        let a = state.allocation_mut(allocation(left.id)).unwrap();
        let (bytes, ty, _) = a
            .raw_observations(&unit.memory)
            .find(|(_, _, p)| p.provenance() == AbstractProvenance::Known(allocation(pre.id)))
            .unwrap();
        a.record_address_content(bytes, ty, symbolic);
    }
    state
        .define_value(end.id, *entry.value(end.id).unwrap())
        .unwrap();
    let block = &unit.runtime.functions[0].blocks[0];
    for inst in &block.instructions[ordinal(9) + 1..=ordinal(20)] {
        inst.instruction.visit_operands(|id| {
            if state.value(id).is_some() || entry.value(id).is_none() {
                return;
            }
            let Some(AbstractValue::Pointer(value)) = entry.value(id) else {
                panic!("unexpected imported operand {id:?}")
            };
            let AbstractProvenance::Known(id_alloc) = value.provenance() else {
                panic!("unexpected imported pointer {id:?}: {value:?}")
            };
            let value = if state.allocations().contains_key(&id_alloc) {
                AbstractValue::Pointer(*value)
            } else {
                assert_eq!(value.offset_bytes().exact_value(), Some(0));
                let alias = [pre.id, last.id]
                    .into_iter()
                    .find(|&p| allocation(p) == id_alloc)
                    .expect("only symbolic boundary addresses may be imported");
                *state.value(alias).unwrap()
            };
            state.define_value(id, value).unwrap();
        });
    }
    assert_eq!(state.allocations().len(), 7 - hidden.len());
    let assume = |s: &ResourceState, r: &Request| {
        assume_parameter(
            s,
            &unit.memory,
            &d,
            holder(r),
            &r.parameters,
            r.head().unwrap(),
            &mut LogicBudget::default(),
        )
        .unwrap()
    };
    let (mut state, q) = assume(&state, &suffix);
    let p = if opaque_prefix {
        let (next, p) = assume(&state, &prefix);
        state = next;
        Some(p)
    } else {
        None
    };
    let frame = state.clone();
    for r in [&suffix].into_iter().chain(p.as_ref().map(|_| &prefix)) {
        let instance = frame.inductive_predicate_instance(holder(r)).unwrap();
        assert_eq!(instance.branch(), None);
        assert!(frame.inductive_opening(holder(r)).is_none());
    }
    let check_frame = |state: &ResourceState| {
        for r in [&prefix, &suffix] {
            let id = allocation(r.head().unwrap().pointer);
            assert_eq!(state.allocation(id), frame.allocation(id));
        }
        if opaque_prefix {
            assert_eq!(
                state.inductive_predicate_instance(holder(&prefix)),
                frame.inductive_predicate_instance(holder(&prefix))
            );
        } else {
            assert_eq!(
                state.allocation(allocation(pre.id)),
                frame.allocation(allocation(pre.id))
            );
            check(state, &prefix).unwrap();
        }
        for &interior in &hidden {
            assert!(state.allocation(allocation(interior)).is_none());
        }
    };
    let suffix_id = frame
        .inductive_predicate_instance(holder(&suffix))
        .unwrap()
        .id();
    // Split a second branch at Q itself. Only a detached Q may discharge
    // the original boundary obligation; a child of an opening may not.
    let recover_suffix = |state: &ResourceState, whole: &Request, depth: u32| {
        let root = holder(whole);
        let selection = DecompositionRequest {
            holder: root,
            instance: state.inductive_predicate_instance(root).unwrap().id(),
            cut: suffix_id,
            module: d.module,
        };
        let mut budget = LogicBudget::default();
        let path = check_decomposition(state, selection, &mut budget).unwrap();
        path.matches(
            &d,
            &unit.memory,
            &whole.parameters,
            &suffix.parameters,
            &mut budget,
        )
        .unwrap();
        assert_eq!(path.prefix_steps(), depth as usize);
        let mut split = request(7);
        split.holder = whole.holder;
        split.parameters.clone_from(&whole.parameters);
        let Kind::Split {
            arguments,
            right,
            steps,
            ..
        } = &mut split.kind
        else {
            panic!()
        };
        *right = suffix.holder;
        *steps = depth;
        *arguments = vec![
            whole.parameters[0],
            suffix.parameters[0],
            end,
            whole.parameters[2],
            suffix.parameters[2],
            last,
        ];
        let detached = transform(unit, pred, 0, state, &split).unwrap();
        check(&detached, &suffix).unwrap();
        assert_ne!(
            detached
                .inductive_predicate_instance(holder(&suffix))
                .unwrap()
                .id(),
            suffix_id
        );
        let returned = return_parameter(
            &detached,
            &q,
            holder(&suffix),
            &suffix.parameters,
            &mut Default::default(),
        )
        .unwrap();
        let owner = suffix.head().unwrap().permission;
        assert_eq!(returned.value(owner), entry.value(owner));
        assert!(returned.allocation(allocation(last.id)).is_none());
    };
    for i in 3..=9 {
        if !opaque_prefix || !(5..=7).contains(&i) {
            state = run(&state, i);
        }
    }
    check_frame(&state);
    let mut from = ordinal(9);
    for i in [10, 18, 20] {
        for n in from + 1..=ordinal(i) {
            state = super::super::super::tests::instruction(&state, unit, n);
        }
        from = ordinal(i);
        if i == 20 {
            state = run(&state, i);
        } else {
            // Swapping the symbolic suffix endpoint for the prefix's last
            // address must fail even though neither address has authority.
            let mut wrong_endpoint = actions[i].clone();
            let Action::Inductive(r) = &mut wrong_endpoint.kind else {
                panic!()
            };
            r.parameters[3] = pre.id;
            let end = if i == 10 { 13 } else { 20 };
            let mut wrong_group = vec![&wrong_endpoint];
            wrong_group.extend(&actions[i + 1..end]);
            let mut rejected = state.clone();
            assert!(matches!(
                rejected.try_replace(|s| relink(
                    unit,
                    &wrong_group,
                    pred,
                    0,
                    s,
                    &mut LogicBudget::default(),
                )),
                Err(ActionFailure::Rejected(PredicateError::InvalidBinding))
            ));
            assert_eq!(state, rejected);

            // Inspect the folded state before any co-located unfolds. The
            // suffix is under the new window rather than in its old slot.
            let group = actions[i..end].iter().collect::<Vec<_>>();
            let folded =
                relink(unit, &group, pred, 0, &state, &mut LogicBudget::default()).unwrap();
            check_frame(&folded);
            let whole = request(4);
            let window = holder(&whole);
            let width = if i == 10 { 3 } else { 2 };
            recover_suffix(&folded, &whole, width);
            let no_prefix = empty_prefix_roundtrip(unit, &folded, &whole, &suffix);
            check_frame(&no_prefix);
            check(&no_prefix, &whole).unwrap();
            recover_suffix(&no_prefix, &whole, width);

            // Replay each boundary before continuing the edit. At removal
            // this is a separate proof branch, before X is freed/finished.
            let join = if i == 10 { 13 } else { 21 };
            let mut opened = if opaque_prefix {
                // A hidden prefix cannot supply a constructor path to its Base.
                assert!(matches!(
                    transfer(unit, &actions[join], pred, 0, &folded),
                    Err(ActionFailure::Rejected(PredicateError::InvalidBinding))
                ));
                folded.clone()
            } else {
                let joined = run(&folded, join);
                let full = request(6);
                check(&joined, &full).unwrap();
                assert!(joined.inductive_predicate_instance(window).is_none());
                recover_suffix(&joined, &full, width + 2);
                let mut wrong_cut = actions[join + 1].clone();
                let Action::Inductive(r) = &mut wrong_cut.kind else {
                    panic!()
                };
                let Kind::Split { arguments, .. } = &mut r.kind else {
                    panic!()
                };
                arguments[4] = last.id;
                assert!(matches!(
                    transfer(unit, &wrong_cut, pred, 0, &joined),
                    Err(ActionFailure::Rejected(PredicateError::InvalidBinding))
                ));
                let split = run(&joined, join + 1);
                check_frame(&split);
                check(&split, &whole).unwrap();
                let retired = folded.inductive_predicate_instance(window).unwrap().id();
                assert_ne!(
                    split.inductive_predicate_instance(window).unwrap().id(),
                    retired
                );
                let stale = DecompositionRequest {
                    holder: window,
                    instance: retired,
                    cut: suffix_id,
                    module: d.module,
                };
                assert!(check_decomposition(&split, stale, &mut LogicBudget::default()).is_err());
                split
            };
            for n in if i == 10 { 15..18 } else { 26..28 } {
                opened = run(&opened, n);
                let binding = request(n).head().unwrap();
                for id in [binding.pointer, binding.permission] {
                    assert_eq!(opened.value(id), entry.value(id));
                }
            }
            check_frame(&opened);
            check(&opened, &suffix).unwrap();
            assert_eq!(
                opened.inductive_predicate_instance(holder(&suffix)),
                frame.inductive_predicate_instance(holder(&suffix))
            );
            assert!(matches!(
                return_parameter(
                    &opened,
                    &q,
                    holder(&suffix),
                    &suffix.parameters,
                    &mut Default::default()
                ),
                Err(crate::verifier::inductive::InductiveCheckError::Resource(
                    PredicateError::OutstandingCleanup
                ))
            ));
            let expected = if i == 10 { opened } else { folded };
            if opaque_prefix {
                state = expected;
            } else {
                let outcomes = apply_unit(unit, actions[i].location, &mut state).unwrap();
                assert!(outcomes.iter().all(|o| o.obligation.is_proven()));
                for action in &actions[i..if i == 10 { 18 } else { 20 }] {
                    assert!(outcomes.iter().any(|o| o.obligation.kind()
                        == crate::ResourceObligationKind::PredicateActionValid {
                            action: action.id
                        }));
                }
                assert_eq!(state, expected);
            }
        }
        check_frame(&state);
        if i == 18 {
            check(&state, &request(4)).unwrap();
            let owner = request(11).head().unwrap().permission;
            assert_eq!(state.value(owner), entry.value(owner));
        }
    }
    assert!(
        state
            .inductive_predicate_instance(holder(&request(11)))
            .is_none()
    );
    check(&state, &request(4)).unwrap();
    if let Some(p) = p {
        let returned = return_parameter(
            &state,
            &p,
            holder(&prefix),
            &prefix.parameters,
            &mut Default::default(),
        )
        .unwrap();
        let owner = prefix.head().unwrap().permission;
        assert_eq!(returned.value(owner), entry.value(owner));
    } else {
        let joined = run(&state, 21);
        check(&joined, &request(6)).unwrap();
        let mut opened = joined;
        for i in 22..=27 {
            opened = run(&opened, i);
            if i >= 24 {
                let binding = request(i).head().unwrap();
                for id in [binding.pointer, binding.permission] {
                    assert_eq!(opened.value(id), entry.value(id));
                }
            }
        }
        assert_eq!(
            opened.inductive_predicate_instance(holder(&suffix)),
            frame.inductive_predicate_instance(holder(&suffix))
        );
        check(&opened, &suffix).unwrap();
    }
}
