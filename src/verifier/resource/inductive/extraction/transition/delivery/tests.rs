use super::*;
use crate::{
    SourceFile, VerifierFindingSite,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verifier::summary::transition::direct_world,
};

const LIB: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/modules/intrusive/relocate.nera"
));

#[test]
fn frozen_direct_deliveries_reject_stale_receipts_swapped_originals_and_missing_frames() {
    check_routes(LIB, &[4, 1, 3, 2]);
}

#[test]
fn frozen_join_spends_the_same_receipt_when_the_suffix_is_attached_before_the_root_write() {
    let source = LIB.replace(
        "root.next=x; item.prev=a;\n    item.next=b; next.prev=x;\n    attach_owner(item,next);",
        "item.next=b; next.prev=x;\n    attach_owner(item,next);\n    item.prev=a; root.next=x;",
    );
    assert_ne!(source, LIB);
    check_routes(&source, &[4, 1, 3, 2]);
}

#[test]
fn changed_base_and_retained_suffix_have_distinct_generation_obligations() {
    let (left, rest) = LIB.split_once("pub fn empty()").unwrap();
    let (_, right) = rest.split_once("pub fn take(").unwrap();
    let create = left.split_once("pub fn create()").unwrap().1;
    // Same factory body at a different site: after insertion the original
    // second child keeps its own generation, but not its parent's stamp.
    check_routes(
        &format!("{left}pub fn empty(){create}pub fn take({right}"),
        &[4, 1, 3, 2],
    );
    // No right owner: the predecessor argument of Base itself changes.
    let one = "->Own<List> { let nil=null<List>(); let head=alloc<List>(1); let h=&raw mut *head;
        head.key=0; head.prev=nil; head.next=nil; fold Chain(nil,nil,h); fold Chain(head,nil,nil); return head; }";
    check_routes(
        &format!("{left}pub fn empty(){one}pub fn take({right}"),
        &[4, 0, 3, 1],
    );
}

#[test]
fn bound_rows_check_the_actual_cell_even_when_two_hits_share_an_outer_leaf() {
    use crate::verifier::summary::transition::{covered_inputs, segment_choices};
    let (lib, app) = segment_choices::three(0, u64::MAX);
    let files = [("relocate", lib), ("rehome", app)]
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap();
    let v = full.verify("rehome").unwrap();
    assert!(v.is_checked());
    let functions = v.verification().unwrap().functions();
    let resolved = v.validated_unit().unwrap().resolve().unwrap();
    let rt = resolved.runtime();
    let main = &functions[&rt.entry];
    let obs = main
        .summary()
        .call_uses
        .iter()
        .map(|c| &c.observation)
        .find(|o| o.worlds.len() == 5)
        .unwrap();
    let Some(VerifierFindingSite::Runtime(VirLocation::Instruction { block, ordinal, .. })) =
        obs.finding.map(|f| f.site())
    else {
        panic!()
    };
    let i = ordinal as usize;
    let I::Call {
        arguments,
        results,
        target,
    } = &rt
        .functions
        .iter()
        .find(|f| f.id == rt.entry)
        .unwrap()
        .blocks
        .iter()
        .find(|b| b.id == block)
        .unwrap()
        .instructions[i]
        .instruction
    else {
        panic!()
    };
    let body = functions[&rt.call_target_id(target).unwrap()].summary();
    let cfg = main.cfg().block(block).unwrap();
    let before = &cfg.instruction_conditional_states()[i - 1].cases()[obs.case_ordinal];
    let row = cfg.direct_transfer(i, obs.case_ordinal, before).unwrap();
    let inputs = covered_inputs(body, before, arguments, row.iter().map(|(_, s)| s)).unwrap();
    assert_eq!(row.len(), 5);
    assert_eq!(row[2].0, row[4].0);
    assert_ne!(row[2].1.value(results[0].id), row[4].1.value(results[0].id));
    for ((_, post), world) in row.iter().zip(&obs.worlds) {
        let part = direct_world(body, world).unwrap();
        let valid = |pre: &ResourceState, after: &ResourceState, w: &WorldInstantiation| {
            check_delivery(
                pre,
                after,
                arguments,
                results,
                (body, part),
                w,
                &mut LogicBudget::default(),
            )
            .is_ok()
        };
        assert!(!valid(before, post, world));
        for (j, input) in inputs.iter().enumerate() {
            let key = arguments[2];
            assert_eq!(
                valid(input, post, world),
                input.value(key) == post.value(key)
            );
            // Even synchronizing both selector copies cannot move the
            // receipt to another member. Distinct true misses remain legal.
            let mut changed = post.clone();
            *changed.value_mut(key).unwrap() = *input.value(key).unwrap();
            assert_eq!(
                valid(input, &changed, world),
                row[j].1.value(results[0].id) == post.value(results[0].id)
            );
            if input.value(key) == post.value(key) {
                for id in [0, 1, 2, 3, 4, usize::MAX] {
                    let mut wrong = world.clone();
                    wrong.return_evidence = id;
                    assert_eq!(valid(input, post, &wrong), id == world.return_evidence);
                }
            }
        }
    }
}

fn check_routes(source: &str, expected: &[usize]) {
    let files = [
        ("relocate", source),
        (
            "rehome",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/spec/cases/modules/intrusive/rehome.nera"
            )),
        ),
    ]
    .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "rehome::main",
    )
    .unwrap();
    let v = full.verify("rehome").unwrap();
    assert!(v.is_checked());
    let functions = v.verification().unwrap().functions();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let rt = unit.runtime();
    let main = &functions[&rt.entry];
    let mut seen = vec![];
    for call in &main.summary().call_uses {
        let obs = &call.observation;
        let [w] = obs.worlds.as_slice() else { continue };
        let Some(VerifierFindingSite::Runtime(VirLocation::Instruction {
            function,
            block,
            ordinal,
        })) = obs.finding.map(|f| f.site())
        else {
            panic!()
        };
        let i = ordinal as usize;
        let inst = &rt
            .functions
            .iter()
            .find(|g| g.id == function)
            .unwrap()
            .blocks
            .iter()
            .find(|b| b.id == block)
            .unwrap()
            .instructions[i];
        let I::Call {
            arguments,
            results,
            target,
        } = &inst.instruction
        else {
            panic!()
        };
        let body = functions[&rt.call_target_id(target).unwrap()].summary();
        let Some(part) = direct_world(body, w) else {
            continue;
        };
        let cfg = main.cfg().block(block).unwrap();
        let states = cfg.instruction_conditional_states();
        let before = &(if i == 0 {
            cfg.entry_conditional_state()
        } else {
            &states[i - 1]
        })
        .cases()[obs.case_ordinal];
        let [after] = states[i].cases() else { panic!() };
        let check = |pre: &ResourceState,
                     post: &ResourceState,
                     case,
                     world: &WorldInstantiation,
                     b: &mut LogicBudget| {
            check_delivery(pre, post, arguments, results, (body, case), world, b)
        };
        let mut b = LogicBudget::default();
        check(before, after, part, w, &mut b).unwrap();
        let mut short = LogicBudget::default();
        short.charge(b.remaining() + 1).unwrap();
        assert_eq!(
            check(before, after, part, w, &mut short),
            Err(Error::Budget)
        );
        let mut exact = LogicBudget::default();
        exact.charge(b.remaining()).unwrap();
        check(before, after, part, w, &mut exact).unwrap();
        assert_eq!(exact.remaining(), 0);
        for n in 0..5 {
            let mut bad = w.clone();
            match n {
                0 => bad.resources.swap(0, 1),
                1 => bad.resources[1].allocation = bad.resources[0].allocation,
                2 => {
                    bad.resources.pop();
                }
                3 => bad.resources[1].base = 1,
                _ => bad.results.swap(0, 1),
            }
            assert!(check(before, after, part, &bad, &mut LogicBudget::default()).is_err());
        }
        let wrong = match part {
            Partition::Selection { predicate, case } => Partition::Selection {
                predicate,
                case: if case == Case::Here {
                    Case::ThereHit
                } else {
                    Case::Here
                },
            },
            Partition::Attachment {
                predicate,
                occupied,
            } => Partition::Attachment {
                predicate,
                occupied: !occupied,
            },
            _ => panic!(),
        };
        assert!(check(before, after, wrong, w, &mut LogicBudget::default()).is_err());
        let root = before
            .predicates
            .inductive
            .iter()
            .find(|(_, n)| step_of(n).unwrap().binding.unwrap().pointer == arguments[0])
            .map(|(h, _)| *h)
            .unwrap();
        let old = word(before, root, || Ok(())).unwrap();
        let mut extra = after.clone();
        let mut ghost = old.last().copied().unwrap().clone();
        ghost.id = InductiveInstanceId(u64::MAX);
        extra.predicates.sealed_inductive.insert(ghost.id, ghost);
        assert!(check(before, &extra, part, w, &mut LogicBudget::default()).is_err());
        if after.pending_result().is_some() {
            // The original order, allocation set and public result stay fixed.
            // An unpack must pay exactly the SSA sites of the first use.
            for fault in 0..5 {
                let mut bad = after.clone();
                let Some(Obligation::Pending(p, _)) = &mut bad.predicates.extraction else {
                    unreachable!()
                };
                let expected = std::sync::Arc::make_mut(p).prediction_mut();
                let head = step_of(&expected.predicates.inductive[&root]).unwrap();
                let binding = head.binding.unwrap();
                let alias = VirValueId::new(9901);
                let live = AbstractValue::Permission(head.permission);
                match fault {
                    0 => *expected.value_mut(binding.permission).unwrap() = live,
                    1 => {
                        expected
                            .define_value(alias, *expected.value(binding.permission).unwrap())
                            .unwrap();
                        expected
                            .predicates
                            .inductive
                            .get_mut(&root)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .binding
                            .as_mut()
                            .unwrap()
                            .permission = alias;
                    }
                    2 => expected.define_value(alias, live).unwrap(),
                    3 => {
                        let Some(Obligation::Detached(h, _)) = expected.predicates.extraction
                        else {
                            continue;
                        };
                        let member = step_of(&expected.predicates.inductive[&h]).unwrap();
                        let b = member.binding.unwrap();
                        *expected.value_mut(b.permission).unwrap() = live;
                    }
                    _ => {
                        let Some(Obligation::Detached(h, _)) = expected.predicates.extraction
                        else {
                            continue;
                        };
                        let member = step_of(&expected.predicates.inductive[&h]).unwrap();
                        let b = member.binding.unwrap();
                        expected
                            .define_value(alias, *expected.value(b.pointer).unwrap())
                            .unwrap();
                        expected
                            .predicates
                            .inductive
                            .get_mut(&h)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .binding
                            .as_mut()
                            .unwrap()
                            .pointer = alias;
                    }
                }
                assert!(
                    check(before, &bad, part, w, &mut LogicBudget::default()).is_err(),
                    "elimination delivery {fault}"
                );
                assert!(
                    !crate::verifier::summary::transition::matches_instance(
                        body, before, &bad, arguments, results, w
                    ),
                    "elimination substitution {fault}"
                );
            }
        }
        if after.pending_result().is_some()
            && let Some((&other, node)) = after.predicates.inductive.first_key_value()
        {
            // Hold the selected segment, diagnostic row and suspended state
            // fixed. Only change the *other* list in the continuation.
            let tail = step_of(node).unwrap().tail;
            for fault in 0..6 {
                let mut damaged = after.clone();
                let Some(Obligation::Pending(p, _)) = &mut damaged.predicates.extraction else {
                    unreachable!()
                };
                let expected = std::sync::Arc::make_mut(p).prediction_mut();
                let frame = expected.predicates.inductive.get_mut(&other).unwrap();
                let step = frame.construction.step_mut().unwrap();
                let binding = step.binding.unwrap();
                match fault {
                    0 => step.binding = None,
                    1 => frame.stale = true,
                    2 => frame.id = tail,
                    3 => expected
                        .predicates
                        .sealed_inductive
                        .get_mut(&tail)
                        .unwrap()
                        .arguments
                        .clear(),
                    4 => {
                        *expected.value_mut(binding.permission).unwrap() =
                            AbstractValue::Permission(step_of(node).unwrap().permission)
                    }
                    _ => {
                        let alias = VirValueId::new(9900);
                        step.binding.as_mut().unwrap().permission = alias;
                        expected
                            .define_value(alias, *expected.value(binding.permission).unwrap())
                            .unwrap();
                    }
                }
                assert!(
                    check(before, &damaged, part, w, &mut LogicBudget::default()).is_err(),
                    "frame delivery {fault}"
                );
                assert!(
                    !crate::verifier::summary::transition::matches_instance(
                        body, before, &damaged, arguments, results, w
                    ),
                    "frame substitution {fault}"
                );
            }
        }
        if let Some(Obligation::Detached(holder, _)) = before.predicates.extraction {
            let new = word(after, root, || Ok(())).unwrap();
            let maps = |post: &ResourceState| {
                crate::verifier::summary::transition::matches_instance(
                    body, before, post, arguments, results, w,
                )
            };
            assert!(maps(after));
            // No change to the spine, object bytes, return values or journal.
            // A valid detached receipt still needs a unique physical payment.
            let [a, p, x, q] = arguments.as_slice() else {
                panic!()
            };
            let moved = *before.value(*q).unwrap();
            let spent = *after.value(*q).unwrap();
            assert_ne!(moved, spent);
            let history = VirValueId::new(900);
            for fault in 0..13 {
                let mut pre = before.clone();
                let mut post = after.clone();
                match fault {
                    0 => *post.value_mut(*q).unwrap() = moved,
                    1 => *post.value_mut(*q).unwrap() = *before.value(*p).unwrap(),
                    2 => *post.value_mut(*p).unwrap() = spent,
                    3 => *post.value_mut(*x).unwrap() = *before.value(*a).unwrap(),
                    4 => *pre.value_mut(*q).unwrap() = spent,
                    5 => *pre.value_mut(*x).unwrap() = *before.value(*a).unwrap(),
                    6 => {
                        post.define_value(history, moved).unwrap();
                    }
                    7 => {
                        pre.define_value(history, moved).unwrap();
                        post.define_value(history, moved).unwrap();
                    }
                    8 => {
                        pre.define_value(history, spent).unwrap();
                        post.define_value(history, moved).unwrap();
                    }
                    9 => {
                        pre.define_value(history, spent).unwrap();
                        post.define_value(history, spent).unwrap();
                    }
                    10 | 11 => {
                        let token = if fault == 10 {
                            step_of(separate(before).unwrap().unwrap())
                                .unwrap()
                                .permission
                                .with_availability(PermissionAvailability::MaybeConsumed)
                        } else {
                            let Some(child) = old.get(1) else { continue };
                            step_of(child).unwrap().permission
                        };
                        for s in [&mut pre, &mut post] {
                            s.define_value(history, AbstractValue::Permission(token))
                                .unwrap();
                        }
                    }
                    _ => {
                        let receipt = before.predicates.inductive[&holder].clone();
                        post.predicates.inductive.insert(holder, receipt);
                    }
                }
                let valid = fault == 9; // A consumed history is not an owner.
                assert_eq!(
                    check(&pre, &post, part, w, &mut LogicBudget::default()).is_ok(),
                    valid,
                    "delivery {fault}"
                );
                assert_eq!(
                    crate::verifier::summary::transition::matches_instance(
                        body, &pre, &post, arguments, results, w
                    ),
                    valid,
                    "substitution {fault}"
                );
            }
            // The root and diagnostic observation are unchanged. A walkable
            // result of the right width is not enough: check each original
            // pointer and token in order, even below the immediate frontier.
            for (i, node) in new.iter().enumerate().skip(1) {
                let mut bad = after.clone();
                let step = bad
                    .predicates
                    .sealed_inductive
                    .get_mut(&node.id)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap();
                let other = step_of(new[i - 1]).unwrap();
                step.permission = other.permission;
                assert!(!maps(&bad));
                let mut bad = after.clone();
                let step = bad
                    .predicates
                    .sealed_inductive
                    .get_mut(&node.id)
                    .unwrap()
                    .construction
                    .step_mut()
                    .unwrap();
                step.pointer = other.pointer;
                assert!(!maps(&bad));
                if i > 1 {
                    let mut bad = after.clone();
                    for (from, to) in [(i - 1, i), (i, i - 1)] {
                        let step = bad
                            .predicates
                            .sealed_inductive
                            .get_mut(&new[to].id)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap();
                        let other = step_of(new[from]).unwrap();
                        step.pointer = other.pointer;
                        step.permission = other.permission;
                        step.allocation = other.allocation;
                    }
                    assert!(!maps(&bad));
                    assert!(check(before, &bad, part, w, &mut LogicBudget::default()).is_err());
                }
            }
            let terminal =
                |nodes: &[&InductiveInstance]| step_of(nodes.last().unwrap()).unwrap().tail;
            let (base, replaced) = (terminal(&new), terminal(&old));
            assert_eq!(base == replaced, old.len() > 1);
            assert_eq!(after.next_predicate_scope - before.next_predicate_scope, 3);
            // Root, inserted member and first neighbour (possibly Base).
            assert_eq!(new[0].id.0, before.next_predicate_scope);
            assert_eq!(new[1].id.0, before.next_predicate_scope + 1);
            assert_eq!(
                step_of(new[1]).unwrap().tail.0,
                before.next_predicate_scope + 2
            );
            if old.len() > 2 {
                assert_eq!(old[2].id, new[3].id);
                assert_ne!(
                    step_of(old[2]).unwrap().attached_to,
                    step_of(new[3]).unwrap().attached_to
                );
                assert_eq!(old[3..], new[4..]);
                let mut bad = after.clone();
                let extra = bad.fresh_inductive_id().unwrap();
                change_child(&mut bad, root, 2, extra);
                assert!(check(before, &bad, part, w, &mut LogicBudget::default()).is_err());
                // Conversely the right neighbour must not keep its old stamp.
                let mut bad = after.clone();
                bad.next_predicate_scope -= 1;
                change_child(&mut bad, root, 1, old[1].id);
                assert!(check(before, &bad, part, w, &mut LogicBudget::default()).is_err());
            }
            let shape = traversal_shape(&new[0].definition.body).unwrap();
            for fault in 0..7 {
                let mut bad = after.clone();
                let ledger = &mut bad.predicates;
                match fault {
                    0 => bad.next_predicate_scope += 1,
                    1 => {
                        ledger.sealed_inductive.get_mut(&base).unwrap().arguments
                            [shape.before.unwrap()] = new[0].arguments[shape.root].clone();
                    }
                    2 => {
                        ledger
                            .inductive
                            .get_mut(&root)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .residual = None;
                    }
                    3 => {
                        ledger
                            .sealed_inductive
                            .get_mut(&new[1].id)
                            .unwrap()
                            .witnesses
                            .clear();
                    }
                    4 => {
                        ledger
                            .sealed_inductive
                            .get_mut(&new[1].id)
                            .unwrap()
                            .arguments[shape.before.unwrap()] =
                            new[1].arguments[shape.root].clone();
                    }
                    5 => {
                        ledger
                            .sealed_inductive
                            .get_mut(&base)
                            .unwrap()
                            .arguments
                            .clear();
                    }
                    _ => {
                        // Keep the chain walkable and update even the residual
                        // order. Reusing a retired Base, or renewing a framed
                        // Base without cause, must still fail.
                        let changed = if base != replaced {
                            bad.next_predicate_scope -= 1;
                            replaced
                        } else {
                            bad.fresh_inductive_id().unwrap()
                        };
                        change_child(&mut bad, root, new.len() - 1, changed);
                    }
                }
                assert!(
                    check(before, &bad, part, w, &mut LogicBudget::default()).is_err(),
                    "{fault}"
                );
            }
            let mut bad = before.clone();
            bad.predicates.inductive.get_mut(&holder).unwrap().opening = None;
            assert!(check(&bad, after, part, w, &mut LogicBudget::default()).is_err());
            let mut stale = before.clone();
            stale.predicates.extraction = Some(Obligation::Detached(
                holder,
                InductiveInstanceId(before.next_predicate_scope),
            ));
            assert!(check(&stale, after, part, w, &mut LogicBudget::default()).is_err());
            let mut missing = after.clone();
            let frame = before
                .predicates
                .sealed_inductive
                .keys()
                .find(|id| after.predicates.sealed_inductive.contains_key(id))
                .unwrap();
            missing.predicates.sealed_inductive.remove(frame);
            assert!(check(before, &missing, part, w, &mut LogicBudget::default()).is_err());
        }
        seen.push(w.return_evidence);
    }
    assert_eq!(seen, expected);
}

// Change one generation consistently on both adjacent edges and in the
// residual proof. Neither reachability nor the provenance list can catch it.
fn change_child(
    s: &mut ResourceState,
    root: PredicateHolder,
    parent: usize,
    replacement: InductiveInstanceId,
) {
    let ledger = &mut s.predicates;
    let head = ledger
        .inductive
        .get_mut(&root)
        .unwrap()
        .construction
        .step_mut()
        .unwrap();
    let mut order = head.residual.as_ref().unwrap().0.clone();
    let (id, _, tail) = order[parent];
    order[parent].2 = replacement;
    let hidden = &mut ledger.sealed_inductive;
    hidden
        .get_mut(&id)
        .unwrap()
        .construction
        .step_mut()
        .unwrap()
        .tail = replacement;
    let mut child = hidden.remove(&tail).unwrap();
    child.id = replacement;
    if let Some(next) = child.construction.step() {
        order[parent + 1].0 = replacement;
        hidden
            .get_mut(&next.tail)
            .unwrap()
            .construction
            .step_mut()
            .unwrap()
            .attached_to = Some(replacement);
    }
    assert!(hidden.insert(replacement, child).is_none());
    head.residual = Some(std::sync::Arc::new(Residual(order)));
    let nodes = word(s, root, || Ok(())).unwrap();
    let residual = step_of(nodes[0]).unwrap().residual.as_ref().unwrap();
    assert!(nodes.iter().enumerate().all(|(i, n)| residual.matches(
        i,
        nodes.len(),
        n.id,
        step_of(n).unwrap()
    )));
}
