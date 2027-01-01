use super::*;
use crate::{FunctionVerification, VerifierFindingSite, verifier::cfg::IndirectTransfer};

const LIB: &str = include_str!("../../../../../../tests/support/binder.nera");
const APP: &str = include_str!("../../../../../../tests/support/reader.nera");

fn inspect(
    v: &VerificationPreview,
    symbol: &str,
    mut test: impl FnMut(&Lifetime<'_>, &FunctionVerification, &[WorldInstantiation], usize),
) -> usize {
    let rt = v.validated_unit().unwrap().runtime();
    let functions = v.verification().unwrap().functions();
    let id = rt.functions.iter().find(|f| f.name == symbol).unwrap().id;
    let callee = &functions[&id];
    let mut count = 0;
    for caller in functions.values() {
        for call in caller
            .summary()
            .call_uses
            .iter()
            .filter(|c| c.symbol == symbol)
        {
            let obs = &call.observation;
            let VerifierFindingSite::Runtime(VirLocation::Instruction {
                function,
                block,
                ordinal,
            }) = obs.finding.unwrap().site()
            else {
                panic!()
            };
            let i = ordinal as usize;
            let f = rt.functions.iter().find(|f| f.id == function).unwrap();
            let body = f.blocks.iter().find(|b| b.id == block).unwrap();
            let VirInstruction::Call {
                arguments,
                results,
                target,
            } = &body.instructions[i].instruction
            else {
                panic!()
            };
            let cfg = caller.cfg().block(block).unwrap();
            let states = cfg.instruction_conditional_states();
            let case = obs.case_ordinal;
            let cx = Lifetime {
                transfer: cfg.indirect_transfer(i, case).unwrap(),
                arguments,
                results,
                site: obs.instance_site,
                abi: target.abi.as_ref().unwrap(),
                memory: rt.memory,
            };
            let run = |budget: &mut LogicBudget| cx.check(callee, &obs.worlds, budget);
            let mut b = LogicBudget::default();
            run(&mut b).unwrap();
            for short in [false, true] {
                let mut limited = LogicBudget::default();
                limited.charge(b.remaining() + usize::from(short)).unwrap();
                assert_eq!(
                    run(&mut limited),
                    if short { Err(E::Budget) } else { Ok(()) }
                );
            }
            test(&cx, callee, &obs.worlds, states[i].cases().len());
            count += 1;
        }
    }
    count
}

#[test]
fn lifetime_calls_use_each_factory_world_and_only_the_selected_retirements() {
    let lib = boundary::branched::births(14);
    let v = preview("binder", &lib, "reader", APP);
    let mut births = Vec::new();
    let sites = inspect(&v, "binder::start", |cx, f, w, normalized| {
        let transfer = cx.transfer;
        assert_eq!(transfer.exits, [0, 1]);
        assert_eq!(normalized, 2);
        for (i, world) in w.iter().enumerate() {
            let mut ids = BTreeSet::new();
            for row in &world.resources {
                if let Name::Fresh(item) = row.formal {
                    assert_eq!(summary::fresh_id(cx.site, i, item), Some(row.allocation));
                    ids.insert(row.allocation);
                }
            }
            assert_eq!(ids.len(), 3);
            births.push(ids);
        }
        // Even a synchronized truncation of all three lists cannot hide
        // an alternative of a no-input factory.
        let short = IndirectTransfer {
            exits: &transfer.exits[..1],
            outcomes: &transfer.outcomes[..1],
            ..transfer
        };
        assert_eq!(
            Lifetime {
                transfer: short,
                ..*cx
            }
            .check(f, &w[..1], &mut LogicBudget::default()),
            Err(E::Unpaired)
        );
        let mut posts = transfer.outcomes.to_vec();
        posts.swap(0, 1);
        let mut bad = w.to_vec();
        bad.swap(0, 1);
        for (i, world) in bad.iter_mut().enumerate() {
            world.return_evidence = i;
        }
        let wrong = IndirectTransfer {
            outcomes: &posts,
            ..transfer
        };
        assert!(matches!(
            Lifetime {
                transfer: wrong,
                ..*cx
            }
            .check(f, &bad, &mut LogicBudget::default()),
            Err(E::Destination(_))
        ));
    });
    assert_eq!(sites, 1);
    assert!(births[0].is_disjoint(&births[1]));
    let mut seen = Vec::new();
    let sites = inspect(&v, "binder::close", |cx, f, w, _| {
        assert_eq!(f.cfg().returns().len(), 4);
        let transfer = cx.transfer;
        let retired = w[0]
            .resources
            .iter()
            .filter_map(|r| {
                matches!(&r.formal,Name::Input{payload_offsets,..} if !payload_offsets.is_empty())
                    .then_some(r.allocation)
            })
            .collect::<BTreeSet<_>>();
        let case = births.iter().position(|set| set == &retired).unwrap();
        let expected = if case == 0 {
            &[0, 1, 3][..]
        } else {
            &[1, 3][..]
        };
        assert_eq!(transfer.exits, expected);
        seen.push(case);
        let mut bad = w.to_vec();
        bad.last_mut().unwrap().return_evidence = 2;
        assert_eq!(
            cx.check(f, &bad, &mut LogicBudget::default()),
            Err(E::Unpaired)
        );
        let mut bad = w.to_vec();
        bad.reverse();
        assert_eq!(
            cx.check(f, &bad, &mut LogicBudget::default()),
            Err(E::Unpaired)
        );
        let mut bad = w.to_vec();
        bad.last_mut().unwrap().effects.may_free = Known(vec![]);
        assert_eq!(
            cx.check(f, &bad, &mut LogicBudget::default()),
            Err(E::Unpaired)
        );
        for index in 0..w.len() {
            let mut posts = transfer.outcomes.to_vec();
            let id = *retired.first().unwrap();
            posts[index]
                .allocation_mut(id)
                .unwrap()
                .set_liveness(LivenessState::Live);
            let altered = IndirectTransfer {
                outcomes: &posts,
                ..transfer
            };
            assert_eq!(
                Lifetime {
                    transfer: altered,
                    ..*cx
                }
                .check(f, w, &mut LogicBudget::default()),
                Err(E::Release(id))
            );
        }
    });
    assert_eq!(sites, 2);
    seen.sort();
    assert_eq!(seen, [0, 1]);
}

#[test]
fn lifetime_calls_check_the_actual_site_buffer_and_every_fresh_leaf() {
    let v = preview(
        "splice",
        include_str!("../../../../../../spec/cases/modules/intrusive/splice.nera"),
        "exchange",
        include_str!("../../../../../../spec/cases/modules/intrusive/exchange.nera"),
    );
    let mut fresh = BTreeSet::new();
    let sites = inspect(&v, "splice::create", |cx, f, w, _| {
        let check =
            |c: &Lifetime<'_>, worlds: &[_]| c.check(f, worlds, &mut LogicBudget::default());
        let mut altered = w.to_vec();
        altered[0].resources.swap(1, 2);
        assert_eq!(check(cx, &altered), Err(E::Unpaired));
        let mut other = w.to_vec();
        for s in &mut other[0].resources {
            if let Name::Fresh(i) = s.formal {
                assert!(fresh.insert(s.allocation));
                s.allocation = summary::fresh_id(cx.site + 1, 0, i).unwrap();
            }
        }
        assert!(matches!(
            check(
                &Lifetime {
                    site: cx.site + 1,
                    ..*cx
                },
                &other
            ),
            Err(E::Destination(_))
        ));
        let id = w[0].resources[1].allocation;
        let buf = w[0].resources[0].allocation;
        let transfer = cx.transfer;
        let mut before = transfer.before.clone();
        before
            .define_allocation(id, transfer.outcomes[0].allocation(id).unwrap().clone())
            .unwrap();
        assert!(
            check(
                &Lifetime {
                    transfer: IndirectTransfer {
                        before: &before,
                        ..transfer
                    },
                    ..*cx
                },
                w
            )
            .is_err()
        );
        let mut posts = transfer.outcomes.to_vec();
        let other = *transfer
            .before
            .allocations()
            .keys()
            .find(|&&k| {
                let a = transfer.before.allocation(k).unwrap();
                k != buf
                    && a.ownership() == OwnershipState::Unowned
                    && a.liveness() == LivenessState::Live
                    && a.object_state()
                        .resource_payloads()
                        .values()
                        .all(|p| *p == MovePathState::Moved)
            })
            .unwrap();
        posts[0]
            .allocation_mut(other)
            .unwrap()
            .set_liveness(LivenessState::Dead);
        assert_eq!(
            check(
                &Lifetime {
                    transfer: IndirectTransfer {
                        outcomes: &posts,
                        ..transfer
                    },
                    ..*cx
                },
                w
            ),
            Err(E::Frame(other))
        );
        let mut posts = transfer.outcomes.to_vec();
        let a = posts[0].allocation_mut(buf).unwrap();
        let key = *a.object_state().resource_payloads().keys().next().unwrap();
        a.set_resource_payload(key, MovePathState::Moved).unwrap();
        assert!(
            check(
                &Lifetime {
                    transfer: IndirectTransfer {
                        outcomes: &posts,
                        ..transfer
                    },
                    ..*cx
                },
                w
            )
            .is_err()
        );
    });
    assert_eq!((sites, fresh.len()), (2, 6));
    for name in ["destroy", "discard", "release"] {
        assert_eq!(inspect(&v, &format!("splice::{name}"), |_, _, _, _| {}), 1);
    }
    assert_ne!(summary::fresh_id(3, 1, 0), summary::fresh_id(3, 0, 1));
    assert_eq!(summary::fresh_id(3, 65536, 0), None);
    assert_eq!(summary::fresh_id(3, 0, 65536), None);
}

#[test]
fn lifetime_calls_bind_the_occupied_side_to_the_declared_group() {
    let v = preview("binder", LIB, "reader", APP);
    for (name, create) in [("binder::start", true), ("binder::close", false)] {
        let count = inspect(&v, name, |cx, f, worlds, _| {
            let mut before = cx.transfer.before.clone();
            let mut outcomes = cx.transfer.outcomes.to_vec();
            let state = if create {
                &mut outcomes[0]
            } else {
                &mut before
            };
            assert_eq!(state.predicates.finite.len(), 1);
            state
                .predicates
                .finite
                .values_mut()
                .next()
                .unwrap()
                .corrupt_seal(false);
            let changed = Lifetime {
                transfer: IndirectTransfer {
                    before: &before,
                    outcomes: &outcomes,
                    ..cx.transfer
                },
                ..*cx
            };
            assert_eq!(
                changed.check(f, worlds, &mut LogicBudget::default()),
                Err(E::Storage)
            );
        });
        assert_eq!(count, 1);
    }
}

#[test]
fn lifetime_calls_keep_two_retirements_even_when_all_installed_values_coincide() {
    for equal in [false, true] {
        let lib = if equal {
            LIB.replace("return answer;", "return 42;")
        } else {
            LIB.to_string()
        };
        let v = preview("binder", &lib, "reader", APP);
        let sites = inspect(&v, "binder::close", |cx, f, w, normalized| {
            let outcomes = cx.transfer.outcomes;
            assert_eq!((outcomes.len(), normalized), (2, if equal { 1 } else { 2 }));
            assert_eq!(outcomes[0] == outcomes[1], equal);
            assert_ne!(w[0].return_evidence, w[1].return_evidence);
            let check = |posts: &[ResourceState], worlds: &[_]| {
                Lifetime {
                    transfer: IndirectTransfer {
                        outcomes: posts,
                        ..cx.transfer
                    },
                    ..*cx
                }
                .check(f, worlds, &mut LogicBudget::default())
            };
            assert_eq!(check(&outcomes[..1], &w[..1]), Err(E::Unpaired));
            let mut worlds = w.to_vec();
            worlds.swap(0, 1);
            assert_eq!(check(outcomes, &worlds), Err(E::Unpaired));
            for i in 0..2 {
                let mut worlds = w.to_vec();
                worlds[i] = w[1 - i].clone();
                assert_eq!(check(outcomes, &worlds), Err(E::Unpaired));
                let mut worlds = w.to_vec();
                worlds[i].resources.pop();
                assert_eq!(check(outcomes, &worlds), Err(E::Unpaired));
                let mut worlds = w.to_vec();
                worlds[i].effects.may_free = Known(vec![]);
                assert_eq!(check(outcomes, &worlds), Err(E::Unpaired));
                for r in &w[i].resources[1..] {
                    let mut posts = outcomes.to_vec();
                    posts[i]
                        .allocation_mut(r.allocation)
                        .unwrap()
                        .set_liveness(LivenessState::Live);
                    assert_eq!(check(&posts, w), Err(E::Release(r.allocation)));
                }
                let mut posts = outcomes.to_vec();
                let mut worlds = w.to_vec();
                let AbstractValue::Permission(token) = worlds[i].results[1] else {
                    panic!()
                };
                let lost = AbstractValue::Permission(
                    token.with_availability(PermissionAvailability::Consumed),
                );
                worlds[i].results[1] = lost;
                *posts[i].value_mut(cx.results[1].id).unwrap() = lost;
                assert_eq!(check(&posts, &worlds), Err(E::Storage));
            }
        });
        assert_eq!(sites, 1);
    }
}
