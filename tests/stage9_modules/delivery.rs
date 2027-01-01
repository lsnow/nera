//! Source declarations are issuance obligations, not caller assumptions.
use super::*;
use nera::{predicate_logic::LogicBudget, session::ProviderError};

#[allow(dead_code)]
#[path = "../support/intrusive.rs"]
mod intrusive;

#[allow(dead_code)]
#[path = "../support/parent_tree.rs"]
mod trees;

#[test]
fn private_position_policies_follow_the_actual_donor_without_redefining_v4() {
    use nera::verifier::summary::{
        Knowledge, ResourceName,
        transition::{Role, observe},
    };
    let (both, twice) = trees::shuttle();
    for (lib, client, donors, applications) in [
        (
            trees::reverse_graft(trees::NURSERY),
            trees::GARDEN,
            &[1][..],
            &[1][..],
        ),
        (
            trees::reverse_graft(trees::NURSERY_EXPLICIT),
            trees::GARDEN,
            &[1][..],
            &[1][..],
        ),
        (both.clone(), trees::GARDEN, &[0, 1][..], &[0][..]),
        (
            both.replace(
                "root.left=b; root.right=nil;",
                "root.left=nil; root.right=b;",
            ),
            trees::GARDEN,
            &[0, 1][..],
            &[1][..],
        ),
        (both, twice.as_str(), &[0, 1][..], &[0, 1][..]),
    ] {
        let v = intrusive::garden(&lib, client).verify("garden").unwrap();
        assert!(v.is_checked());
        let id = transitions::id(&v, "nursery::graft");
        let t = observe(&v, id).unwrap();
        assert_eq!(t.outcomes.len(), 4);
        assert_eq!(
            t.outcomes.iter().filter(|o| o.relocation.is_some()).count(),
            donors.len()
        );
        assert_eq!(t.applications.len(), applications.len());
        for (app, &from) in t.applications.iter().zip(applications) {
            let o = &t.outcomes[app.instance.return_evidence];
            let (src, dst) = o.relocation.unwrap();
            assert_eq!(
                (t.inputs[src.root], t.inputs[dst.root]),
                (Role::Owner(from), Role::Owner(1 - from))
            );
            assert_eq!(app.instance.resources.len(), 7);
        }
        for effects in [&t.effects.may_read, &t.effects.may_write] {
            let Knowledge::Known(items) = effects else {
                panic!()
            };
            let actual = items
                .iter()
                .filter_map(|item| match item.resource {
                    ResourceName::InductiveChild { parameter } => Some(parameter),
                    _ => None,
                })
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(actual, donors.iter().map(|i| 2 * i).collect());
        }
        let replay = |b: &mut LogicBudget| nera::verifier::algebra::calls(&v, id, b);
        if applications.len() == 1 {
            assert_eq!(algebra::exact(replay).steps.len(), 1);
        } else {
            // Replaying both full heaps is separate from CFG verification.
            assert_eq!(
                replay(&mut LogicBudget::default()),
                Err(nera::verifier::algebra::Failure::Budget)
            );
        }
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        let issuer =
            CompilerSession::new(intrusive::db(&[("nursery", &lib)]), Default::default()).unwrap();
        let err = issuer.verify_provider("nursery").unwrap_err();
        assert!(
            matches!(err, ProviderError::Interface(_))
                && format!("{err:?}").contains("incompatible position delivery"),
            "{err:?}"
        );
    }
}

#[test]
fn private_root_permutation_is_not_a_v4_handoff() {
    use nera::verifier::summary::transition::{Destination, Role, observe};
    let reversed = |src: &str| {
        src.replace(
            "remaining:source,joined:target",
            "remaining:target,joined:source",
        )
    };
    // In the third provider only two unselected, no-op worlds swap roots.
    // The running client sees a conventional, directed transfer.
    let conditional = trees::NURSERY_EXPLICIT.replace(
        "    }\n    return Roots",
        "    } else { return Roots{remaining:target,joined:source}; }\n    return Roots",
    );
    for (lib, always) in [
        (reversed(trees::NURSERY), true),
        (reversed(trees::NURSERY_EXPLICIT), true),
        (conditional, false),
    ] {
        let v = intrusive::garden(&lib, trees::GARDEN)
            .verify("garden")
            .unwrap();
        assert!(v.is_checked());
        let id = transitions::id(&v, "nursery::graft");
        let t = observe(&v, id).unwrap();
        assert_eq!(t.outcomes.len(), 4);
        for o in &t.outcomes {
            let mut roots = o
                .destinations
                .iter()
                .filter_map(|(n, d)| match d {
                    Destination::Stored { key, .. } => Some((*key, t.inputs[n])),
                    _ => None,
                })
                .collect::<Vec<_>>();
            roots.sort_by_key(|r| r.0);
            let nera::verifier::summary::transition::Partition::Positions { occupied, .. } =
                o.partition
            else {
                panic!()
            };
            let first = usize::from(always || !occupied[0]);
            assert_eq!(
                roots.iter().map(|r| r.1).collect::<Vec<_>>(),
                [Role::Owner(first), Role::Owner(1 - first)]
            );
        }
        assert_eq!(
            algebra::exact(|b| nera::verifier::algebra::calls(&v, id, b))
                .steps
                .len(),
            1
        );
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        let issuer =
            CompilerSession::new(intrusive::db(&[("nursery", &lib)]), Default::default()).unwrap();
        let err = issuer.verify_provider("nursery").unwrap_err();
        assert!(
            matches!(err, ProviderError::Interface(_))
                && format!("{err:?}").contains("incompatible position delivery"),
            "{err:?}"
        );
    }
}

#[test]
fn stored_roots_use_the_exact_private_frontier_even_when_all_returns_share_one_block() {
    use nera::verifier::summary::transition::{Destination, Partition, observe};
    let p = provider("nursery", trees::NURSERY);
    assert_eq!(p.protocol_steps(), 63);
    for mask in 0..4 {
        let source = trees::second_graft(mask);
        let app = caller("garden", &source, "main");
        let a = app.verify_caller("garden", &[p.root()]).unwrap();
        let full = intrusive::garden(trees::NURSERY, &source);
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        assert_eq!(linked.delivery_steps(), p.protocol_steps());
        let checked = linked.checked_protocols().unwrap();
        assert_eq!(checked.conservation.values().map(|x| x.0).sum::<usize>(), 2);
        assert_eq!(checked.logic_steps, [481, 508, 500, 523][mask]);
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "nursery::graft")).unwrap();
        assert_eq!(t.outcomes.len(), 4);
        for (i, o) in t.outcomes.iter().enumerate() {
            assert_eq!(o.exit.block(), t.outcomes[0].exit.block());
            assert_eq!((o.exit.case_ordinal(), o.world.return_evidence), (i, i));
            assert!(
                matches!(o.partition,Partition::Positions{occupied,..} if occupied == [i&1!=0,i&2!=0])
            );
            assert_eq!(o.relocation.is_some(), i == 1);
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Stored { .. }))
                    .count(),
                2
            );
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Storage { .. }))
                    .count(),
                1
            );
        }
        let [first, second] = t.applications.as_slice() else {
            panic!()
        };
        assert_eq!(
            (
                first.instance.return_evidence,
                second.instance.return_evidence
            ),
            (1, mask)
        );
        assert_eq!(second.instance.resources.len(), [5, 7, 7, 9][mask]);
        assert_eq!(
            checked.caller,
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .caller
        );
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn ordered_private_cuts_do_not_issue_as_equality_or_skip_the_first_satisfying_member() {
    use nera::verifier::summary::transition::observe;
    for (test, limit, cuts, answer) in [
        ("item.key<key", 42, &[2, 3, 2][..], 42),
        ("key>=item.key", 11, &[2, 3, 2][..], 42),
        ("key<item.key", 11, &[4, 3, 2][..], 42),
        ("item.key>=key", 42, &[4, 3, 2][..], 42),
        ("item.key>key", 42, &[3][..], 0),
        ("item.key>=key", 11, &[2, 2][..], 2),
    ] {
        let lib = intrusive::RELOCATE.replace("item.key==key", test);
        let app = REHOME.replace(",42)", &format!(",{limit})"));
        let v = intrusive::rehome(&lib, &app).verify("rehome").unwrap();
        assert!(v.is_checked(), "{test} {limit}: {:?}", v.diagnostics());
        let id = transitions::id(&v, "relocate::take");
        let t = observe(&v, id).unwrap();
        assert_eq!(t.outcomes.len(), 5);
        assert_eq!(
            t.applications
                .iter()
                .map(|a| a.instance.return_evidence)
                .collect::<Vec<_>>(),
            cuts
        );
        let body = v.verification().unwrap().functions()[&id].summary();
        assert!(body.recursion.as_ref().unwrap().final_recheck);
        assert_eq!(body.call_uses[0].observation.worlds.len(), 4);
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(answer)]
        );
        let err = sign("relocate", &lib).unwrap_err();
        assert!(
            matches!(err, ProviderError::Interface(_))
                && format!("{err:?}").contains("incompatible segment selector"),
            "{err:?}"
        );
    }
}

#[test]
fn consumed_comparison_not_equal_priority_or_last_evaluation_selects_the_delivery() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let old = provider("relocate", LIST);
    let c = caller("rehome", REHOME, "main");
    let app = c.verify_caller("rehome", &[old.root()]).unwrap();
    for (bit, op, cuts) in [
        ("by_key", "==", [4, 3, 2]),
        ("by_rank", "==", [2, 3, 2]),
        ("by_key", ">=", [4, 3, 2]),
    ] {
        let src = intrusive::two_comparisons(bit, op);
        let p = provider("relocate", &src);
        assert_eq!(app.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&src, REHOME);
        assert!(matches!(
            full.link_application(&app, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&app, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert!(
            t.applications
                .iter()
                .map(|a| a.instance.return_evidence)
                .eq(cuts)
        );
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
    let ordered = intrusive::two_comparisons("by_rank", ">=");
    assert!(
        intrusive::rehome(&ordered, REHOME)
            .verify("rehome")
            .unwrap()
            .is_checked()
    );
    let err = sign("relocate", &ordered).unwrap_err();
    assert!(
        matches!(err, ProviderError::Interface(_))
            && format!("{err:?}").contains("incompatible segment selector")
    );
    let src = intrusive::two_comparisons("by_key", "==");
    for bad in [
        src.replace(
            "if by_key {",
            "if by_key { if by_rank { attach_owner(root,item); return root; }",
        ),
        src.replace("item.rank==key", "item.rank==item.key"),
        src.replace("first.rank=42;", ""),
        src.replace("item.key==key", "item.key!=key"),
    ] {
        assert_ne!(bad, src);
        assert!(sign("relocate", &bad).is_err());
    }
}

#[test]
fn the_comparison_not_load_order_selects_the_original_across_reissue() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let sources = ["key", "rank"].map(intrusive::two_words);
    let old = provider("relocate", &sources[0]);
    let c = caller("rehome", REHOME, "main");
    let app = c.verify_caller("rehome", &[old.root()]).unwrap();
    for (i, src) in sources.iter().enumerate() {
        let p = provider("relocate", src);
        let full = intrusive::rehome(src, REHOME);
        assert_eq!(app.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
        if i == 1 {
            assert!(matches!(
                full.link_application(&app, &[], &[&old]),
                Err(LinkError::Input(_))
            ));
        }
        let linked = full.link_application(&app, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert_eq!(t.outcomes.len(), 5);
        let cuts = t
            .applications
            .iter()
            .map(|a| a.instance.return_evidence)
            .collect::<Vec<_>>();
        assert_eq!(cuts, [[4, 3, 2], [2, 3, 2]][i]);
        assert_eq!(linked.checked_protocols().unwrap().observations, 8);
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn converged_insert_preserves_both_cuts_and_requires_reissue() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::{Destination, Partition, observe},
    };
    let old = provider("relocate", LIST);
    let c = caller("rehome", REHOME, "main");
    let a = c.verify_caller("rehome", &[old.root()]).unwrap();
    for (lib, selected, result) in [
        (LIST, 1, 42),
        (&intrusive::singleton_destination(), 0, 1),
        (&intrusive::matching_destination(), 1, 42),
    ] {
        let src = intrusive::shared_insert(lib);
        let p = provider("relocate", &src);
        let full = intrusive::rehome(&src, REHOME);
        assert_eq!(a.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
        assert!(matches!(
            full.link_application(&a, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::insert")).unwrap();
        assert_eq!(t.outcomes.len(), 2);
        for (i, o) in t.outcomes.iter().enumerate() {
            assert_eq!(o.exit.block(), t.outcomes[0].exit.block());
            assert_eq!((o.exit.case_ordinal(), o.world.return_evidence), (i, i));
            assert!(matches!(o.partition,Partition::Attachment{occupied,..} if occupied==(i==1)));
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Carried { .. }))
                    .count(),
                1
            );
        }
        let [call] = t.applications.as_slice() else {
            panic!()
        };
        assert_eq!(call.instance.return_evidence, selected);
        assert_eq!(linked.delivery_steps(), 41);
        assert_eq!(linked.checked_protocols().unwrap().observations, 8);
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(result)]
        );
    }
}

#[path = "../support/segment_choices.rs"]
mod choices;

#[test]
fn segment_choices_pair_every_selected_cut_and_reinsert_the_right_receipt() {
    use nera::verifier::summary::transition::{Frame, observe};
    let original = provider("relocate", LIST);
    let (_, app) = choices::pair(11, 42);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[original.root()]).unwrap();
    for (last, base, exits, steps, value) in [
        (11, 42, vec![4, 2, 3, 2, 2, 2], 365, 2),
        (42, 11, vec![2, 4, 2, 3, 2, 2], 463, 42),
        (100, 42, vec![4, 3, 3, 2, 2], 338, 0),
        (42, 100, vec![3, 4, 3, 2, 2], 463, 42),
    ] {
        let (lib, _) = choices::pair(last, base);
        let p = provider("relocate", &lib);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&lib, &app);
        assert!(matches!(
            full.link_application(&proof, &[], &[&original]),
            Err(LinkError::Input(_))
        ));
        let link = full.link_application(&proof, &[], &[&p]).unwrap();
        let audit = link.checked_protocols().unwrap();
        let replay = link
            .replay_protocols(&full, &mut LogicBudget::default())
            .unwrap();
        let two_hits = exits.len() == 6;
        assert_eq!(
            (audit.sites, audit.unreachable, link.delivery_steps()),
            (15, 3, 41)
        );
        assert_eq!(
            (audit.observations, audit.logic_steps, replay.logic_steps),
            if two_hits {
                (17, 384, 99)
            } else {
                (15, 304, 95)
            }
        );
        assert_eq!(
            audit.conservation.values().copied().collect::<Vec<_>>(),
            if two_hits {
                [(2, 78), (6, 233)]
            } else {
                [(1, 39), (5, 196)]
            }
        );
        let v = link.preview();
        assert_eq!(
            v.counts().unwrap().total(),
            if two_hits { 1613 } else { 1582 }
        );
        let bodies = v.verification().unwrap().functions();
        let main = &bodies[&transitions::id(v, "rehome::main")];
        assert!(main.cfg().loop_blocks().is_empty() && main.cfg().closure_audited());
        let first = main
            .summary()
            .call_uses
            .iter()
            .find(|c| c.symbol == "relocate::destroy")
            .unwrap();
        let answers = first
            .observation
            .worlds
            .iter()
            .map(|w| w.results[0])
            .collect::<Vec<_>>();
        assert_eq!(
            answers,
            [base, last].map(|n| AbstractValue::U64(U64Interval::exact(n)))
        );
        let take = observe(v, transitions::id(v, "relocate::take")).unwrap();
        let insert = observe(v, transitions::id(v, "relocate::insert")).unwrap();
        let calls = &take.applications;
        assert_eq!(
            calls
                .iter()
                .map(|a| a.instance.return_evidence)
                .collect::<Vec<_>>(),
            exits
        );
        assert_eq!(calls[0].site, calls[1].site);
        assert_eq!([calls[0].case_ordinal, calls[1].case_ordinal], [0, 1]);
        assert_ne!(calls[0].instance.results, calls[1].instance.results);
        assert!(
            calls
                .iter()
                .chain(&insert.applications)
                .all(|a| matches!(&a.frame,Frame::Compared{changed,..} if changed.is_empty()))
        );
        if two_hits {
            let [a, b] = insert.applications.as_slice() else {
                panic!()
            };
            assert_eq!(a.site, b.site);
            assert_eq!([a.case_ordinal, b.case_ordinal], [0, 1]);
            assert_eq!(a.instance.results, b.instance.results);
            assert_ne!(a.instance.resources, b.instance.resources);
        }
        link.replay(&full).unwrap();
        let run = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(run.steps(), steps);
        assert_eq!(run.values(), [VirRuntimeValue::U64(value)]);
    }
}

#[test]
fn forwarded_result_keeps_each_cut_and_receipt_through_real_reinsertion() {
    use nera::verifier::summary::transition::observe;
    let app = intrusive::forwarded_choices();
    let local = caller("rehome", &app, "main");
    let original = provider("relocate", LIST);
    let proof = local.verify_caller("rehome", &[original.root()]).unwrap();
    for (last, base, first, count, result) in [
        (11, 42, [4, 2], 2, 2),
        (42, 11, [2, 4], 2, 42),
        (100, 42, [4, 3], 1, 0),
    ] {
        let (lib, _) = choices::pair(last, base);
        let p = provider("relocate", &lib);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&lib, &app);
        let link = full.link_application(&proof, &[], &[&p]).unwrap();
        link.replay(&full).unwrap();
        let v = link.preview();
        let take = observe(v, transitions::id(v, "relocate::take")).unwrap();
        let insert = observe(v, transitions::id(v, "relocate::insert")).unwrap();
        let [a, b, ..] = take.applications.as_slice() else {
            panic!()
        };
        assert_eq!(a.site, b.site);
        assert_eq!(
            [a.instance.return_evidence, b.instance.return_evidence],
            first
        );
        assert_eq!(insert.applications.len(), count);
        if let [a, b] = insert.applications.as_slice() {
            assert_eq!(a.instance.results, b.instance.results);
            assert_ne!(a.instance.resources, b.instance.resources);
        }
        let x = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(x.values(), [VirRuntimeValue::U64(result)]);
    }
}

#[test]
fn selector_cells_cover_one_input_with_two_distinct_hits_and_three_misses() {
    use nera::verifier::summary::transition::{Frame, observe};
    let original = provider("relocate", LIST);
    let (_, app) = choices::interval(0);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[original.root()]).unwrap();
    for (key, steps, result) in [(0, 341, 0), (11, 368, 2), (42, 466, 42), (u64::MAX, 341, 0)] {
        let (lib, _) = choices::interval(key);
        let p = provider("relocate", &lib);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&lib, &app);
        assert!(matches!(
            full.link_application(&proof, &[], &[&original]),
            Err(LinkError::Input(_))
        ));
        let link = full.link_application(&proof, &[], &[&p]).unwrap();
        let q = link.checked_protocols().unwrap();
        assert_eq!(
            (q.sites, q.unreachable, q.observations, q.logic_steps),
            (15, 1, 20, 569)
        );
        assert_eq!(
            q.conservation.values().copied().collect::<Vec<_>>(),
            [(2, 78), (10, 412)]
        );
        let v = link.preview();
        let main = &v.verification().unwrap().functions()[&transitions::id(v, "rehome::main")];
        assert!(main.cfg().closure_audited());
        let input = &main
            .summary()
            .call_uses
            .iter()
            .filter(|c| c.symbol == "relocate::take")
            .nth(1)
            .unwrap()
            .observation;
        assert_eq!(
            input.arguments[2].1,
            Some(AbstractValue::U64(U64Interval::unknown()))
        );
        let take = observe(v, transitions::id(v, "relocate::take")).unwrap();
        let first = &take.applications[..6];
        assert!(first.iter().all(|a| a.site == first[0].site
            && matches!(&a.frame,Frame::Compared{changed,..} if changed.is_empty())));
        assert_eq!(
            first
                .iter()
                .map(|a| (a.case_ordinal, a.instance.return_evidence))
                .collect::<Vec<_>>(),
            [(0, 4), (1, 3), (1, 2), (1, 3), (1, 4), (1, 3)]
        );
        assert_eq!(first[1].instance, first[3].instance);
        assert_eq!(first[1].instance, first[5].instance);
        assert_ne!(first[2].instance.results, first[4].instance.results);
        let insert = observe(v, transitions::id(v, "relocate::insert")).unwrap();
        let [a, b] = insert.applications.as_slice() else {
            panic!()
        };
        assert_ne!(a.instance.resources, b.instance.resources);
        assert_eq!(a.instance.results, b.instance.results);
        link.replay(&full).unwrap();
        assert_eq!(
            link.replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .logic_steps,
            105
        );
        let x = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(x.steps(), steps);
        assert_eq!(x.values(), [VirRuntimeValue::U64(result)]);
    }
}

#[test]
fn selector_cells_never_drop_a_miss_an_earlier_hit_or_a_budget_failure() {
    let (lib, app) = choices::interval(42);
    for bad in [
        app.replace("return 0;", "assert false; return 0;"),
        app.replace("return 2;", "assert false; return 2;"),
        app.replace(
            "let changed=insert(right,item);",
            "assert key==42; let changed=insert(right,item);",
        ),
    ] {
        assert!(
            !intrusive::rehome(&lib, &bad)
                .verify("rehome")
                .unwrap()
                .is_checked()
        );
    }
    // Five cases suffice for the provider, but not seven scalar cells.
    let (lib, app) = choices::three(11, 78);
    let reduced = CompilerSession::modules(
        db(&[("relocate", &lib), ("rehome", &app)]),
        nera::session::SessionRequest {
            analysis: CfgAnalysisConfig {
                max_guarded_cases_per_block: 5,
                ..Default::default()
            },
            ..Default::default()
        },
        "rehome::main",
    )
    .unwrap()
    .verify("rehome")
    .unwrap();
    assert!(!reduced.is_checked());
    let main =
        &reduced.verification().unwrap().functions()[&transitions::id(&reduced, "rehome::main")];
    let call = main
        .summary()
        .call_uses
        .iter()
        .filter(|c| c.symbol == "relocate::take")
        .nth(1)
        .unwrap();
    assert!(call.observation.worlds.is_empty());
    assert!(call.observation.mapping_loss.is_some());
    assert!(call.observation.dependency.is_some());
}

#[test]
fn selector_cells_keep_repeated_deep_hits_distinct_and_stop_at_the_first_equal_key() {
    use nera::verifier::summary::transition::observe;
    for (first, third, expected, steps, result) in [
        (0, u64::MAX, [2, 3, 4, 3, 4], 395, 2),
        (11, 11, [3, 2, 3, 4, 3], 400, 0),
    ] {
        let (lib, app) = choices::three(first, third);
        let p = provider("relocate", &lib);
        let a = caller("rehome", &app, "main")
            .verify_caller("rehome", &[p.root()])
            .unwrap();
        let full = intrusive::rehome(&lib, &app);
        let link = full.link_application(&a, &[], &[&p]).unwrap();
        let v = link.preview();
        let take = observe(v, transitions::id(v, "relocate::take")).unwrap();
        let row = &take.applications[1..6];
        assert_eq!(
            row.iter()
                .map(|a| a.instance.return_evidence)
                .collect::<Vec<_>>(),
            expected
        );
        assert!(
            row.iter()
                .all(|a| a.site == row[0].site && a.case_ordinal == 1)
        );
        if first == 0 {
            assert_ne!(row[2].instance.results, row[4].instance.results);
        }
        let x = interpret(link.validated_unit().resolve().unwrap().runtime()).unwrap();
        assert_eq!(x.steps(), steps);
        assert_eq!(x.values(), [VirRuntimeValue::U64(result)]);
    }
}

#[test]
fn segment_choices_cannot_select_one_favorable_answer_or_invent_a_receipt() {
    let (lib, app) = choices::pair(42, 11);
    let reduced = CompilerSession::modules(
        db(&[("relocate", &lib), ("rehome", &app)]),
        nera::session::SessionRequest {
            analysis: CfgAnalysisConfig {
                max_guarded_cases_per_block: 1,
                ..Default::default()
            },
            ..Default::default()
        },
        "rehome::main",
    )
    .unwrap()
    .verify("rehome")
    .unwrap();
    assert!(!reduced.is_checked());
    let p = provider("relocate", &lib);
    for bad in [
        app.replace(
            "match take(left,key)",
            "assert key==42; match take(left,key)",
        ),
        app.replace("insert(right,item)", "insert(right,rest)"),
        app.replace("free(another);", "assert false; free(another);"),
    ] {
        assert!(
            caller("rehome", &bad, "main")
                .verify_caller("rehome", &[p.root()])
                .is_err()
        );
        assert!(
            !intrusive::rehome(&lib, &bad)
                .verify("rehome")
                .unwrap()
                .is_checked()
        );
    }
}

#[test]
fn returned_edge_requires_the_child_owner_and_the_actual_root_reservation() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let (lib, app) = choices::interval(42);
    let old = provider("relocate", &lib);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[old.root()]).unwrap();
    let src = intrusive::returned_edge(&lib);
    for body in [
        src.clone(),
        intrusive::returned_edge(&intrusive::reread_frame(&intrusive::shared_take(&lib))),
    ] {
        let p = provider("relocate", &body);
        let full = intrusive::rehome(&body, &app);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        assert!(matches!(
            full.link_application(&proof, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert!(
            t.applications[1..6]
                .iter()
                .map(|c| c.instance.return_evidence)
                .eq([3, 2, 3, 4, 3])
        );
        assert_eq!(linked.checked_protocols().unwrap().logic_steps, 569);
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
    for (from, to) in [
        ("back=rest.prev", "back=rest.next"),
        ("back=rest.prev", "back=answer.prev"),
        ("parent=answer.prev", "parent=answer.next"),
        (
            "let back=rest.prev; attach_owner(root,rest);",
            "attach_owner(root,rest); let back=rest.prev;",
        ),
        ("detach_owner(answer,back)", "detach_owner(answer,middle)"),
        ("detach_owner(answer,back)", "detach_owner(answer,right)"),
        (
            "attach_owner(answer,root); let again=detach_owner(answer,back);",
            "let again=detach_owner(answer,back); attach_owner(answer,root);",
        ),
        ("attach_owner(answer,again);", "attach_owner(again,answer);"),
    ] {
        assert!(src.contains(from));
        assert!(
            sign("relocate", &src.replacen(from, to, 1)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn strict_frame_rereads_the_parent_but_cannot_detach_from_its_empty_slot() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let (lib, app) = choices::interval(42);
    let old = provider("relocate", &lib);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[old.root()]).unwrap();
    let src = intrusive::reread_frame(&lib);
    let late = lib.replace(
        "let rest=detach_owner(answer,middle);",
        "let again=root.next; let rest=detach_owner(answer,again);",
    );
    for body in [
        src.clone(),
        late.clone(),
        late.replace("addr==middle", "addr==root.next"),
        intrusive::reread_frame(&intrusive::shared_take(&lib)),
    ] {
        let p = provider("relocate", &body);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&body, &app);
        assert!(matches!(
            full.link_application(&proof, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert!(
            t.applications[1..6]
                .iter()
                .map(|c| c.instance.return_evidence)
                .eq([3, 2, 3, 4, 3])
        );
        let report = linked.checked_protocols().unwrap();
        assert_eq!((report.observations, report.logic_steps), (20, 569));
        assert_eq!(
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .logic_steps,
            105
        );
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
    for (from, to) in [
        ("anchor=root.next", "anchor=answer.next"),
        ("anchor=root.next", "anchor=answer.prev"),
        ("anchor=root.next", "anchor=root.prev"),
        ("anchor=root.next", "anchor=right"),
        ("detach_owner(answer,anchor)", "detach_owner(root,anchor)"),
        ("detach_owner(answer,anchor)", "detach_owner(answer,right)"),
        ("let answer=take(item,key);", "let answer=take(root,key);"),
        (
            "let answer=take(item,key);",
            "let answer=take(item,item.key);",
        ),
    ] {
        assert!(src.contains(from));
        assert!(
            sign("relocate", &src.replacen(from, to, 1)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn demanded_inputs_read_the_predecessor_without_selecting_or_recreating_the_parent() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::{Knowledge, ResourceName, transition::observe},
    };
    let (lib, app) = choices::interval(42);
    let old = provider("relocate", &lib);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[old.root()]).unwrap();
    for body in [
        lib.clone(),
        intrusive::early_comparison(&intrusive::shared_take(&lib)),
    ] {
        let src = intrusive::read_predecessor(&body);
        let p = provider("relocate", &src);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&src, &app);
        assert!(matches!(
            full.link_application(&proof, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        let Knowledge::Known(reads) = &t.effects.may_read else {
            panic!()
        };
        // The root's forward link plus all three fields of descendants.
        assert_eq!(reads.len(), 4);
        assert_eq!(
            reads
                .iter()
                .filter(|r| matches!(r.resource, ResourceName::InductiveChild { .. }))
                .count(),
            3
        );
        assert!(
            t.applications[1..6]
                .iter()
                .map(|c| c.instance.return_evidence)
                .eq([3, 2, 3, 4, 3])
        );
        let report = linked.checked_protocols().unwrap();
        assert_eq!((report.observations, report.logic_steps), (20, 569));
        assert_eq!(
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .logic_steps,
            105
        );
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
    let src = intrusive::read_predecessor(&lib);
    for (from, to) in [
        ("let a=item.prev;", "let a=root.prev;"),
        ("let a=item.prev;", "let a=item.next;"),
        (
            "let next=detach_owner(item,right);",
            "let next=detach_owner(item,a);",
        ),
        ("next.prev=a;", "next.prev=middle;"),
        ("next.prev=a;", "next.prev=item.prev;"),
        ("let answer=take(item,key);", "let answer=take(root,key);"),
        ("Chain(step,end,root);", "Chain(step,end,prior);"),
    ] {
        assert!(src.contains(from));
        assert!(
            sign("relocate", &src.replacen(from, to, 1)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn demanded_branches_do_not_turn_an_evaluated_tail_comparison_into_a_hit() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let (lib, app) = choices::interval(0);
    let old = provider("relocate", &lib);
    let local = caller("rehome", &app, "main");
    let proof = local.verify_caller("rehome", &[old.root()]).unwrap();
    for source in [lib.clone(), intrusive::shared_take(&lib)] {
        let src = intrusive::early_comparison(&source);
        let p = provider("relocate", &src);
        assert_eq!(proof.check_reuse(&local, &[p.root()]), Ok(ReuseKind::Exact));
        let full = intrusive::rehome(&src, &app);
        assert!(matches!(
            full.link_application(&proof, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&proof, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert!(
            t.applications[1..6]
                .iter()
                .map(|c| c.instance.return_evidence)
                .eq([3, 2, 3, 4, 3])
        );
        let report = linked.checked_protocols().unwrap();
        assert_eq!((report.observations, report.logic_steps), (20, 569));
        assert_eq!(
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .logic_steps,
            105
        );
        linked.replay(&full).unwrap();
        // Both ends store 0. The first and last are not candidates.
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(0)]
        );
    }
    let src = intrusive::early_comparison(&lib);
    for (from, to) in [
        ("if right==end", "if found"),
        ("if found {", "if right!=end {"),
        ("let found=item.key==key;", "let found=root.key==key;"),
        ("let found=item.key==key;", "let found=item.key!=key;"),
        (
            "let answer=take(item,key);",
            "let answer=take(item,item.key);",
        ),
    ] {
        assert!(src.contains(from));
        assert!(
            sign("relocate", &src.replacen(from, to, 1)).is_err(),
            "{to}"
        );
    }
    let ordered = src.replace("item.key==key", "item.key<=key");
    assert!(
        intrusive::rehome(&ordered, &app)
            .verify("rehome")
            .unwrap()
            .is_checked()
    );
    assert!(
        format!("{:?}", sign("relocate", &ordered).unwrap_err())
            .contains("incompatible segment selector")
    );
}

#[test]
fn deferred_cuts_keep_five_owner_chains_through_one_take_return() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::{Destination, observe},
    };
    let (lib, app) = choices::three(0, u64::MAX);
    let old = provider("relocate", &lib);
    let c = caller("rehome", &app, "main");
    let a = c.verify_caller("rehome", &[old.root()]).unwrap();
    let src = intrusive::shared_take(&lib);
    let p = provider("relocate", &src);
    assert_eq!(a.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
    let full = intrusive::rehome(&src, &app);
    assert!(matches!(
        full.link_application(&a, &[], &[&old]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&a, &[], &[&p]).unwrap();
    let v = linked.preview();
    let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
    assert_eq!(t.outcomes.len(), 5);
    for (i, o) in t.outcomes.iter().enumerate() {
        assert_eq!(o.exit.block(), t.outcomes[0].exit.block());
        assert_eq!((o.exit.case_ordinal(), o.world.return_evidence), (i, i));
        assert_eq!(
            o.destinations
                .values()
                .any(|d| matches!(d, Destination::Carried { .. })),
            matches!(i, 2 | 4)
        );
    }
    let cells = &t.applications[1..6];
    assert!(
        cells
            .iter()
            .map(|c| c.instance.return_evidence)
            .eq([2, 3, 4, 3, 4])
    );
    assert_ne!(cells[2].instance.results, cells[4].instance.results);
    assert_eq!(linked.checked_protocols().unwrap().logic_steps, 735);
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(2)]
    );
    for (from, to) in [
        ("output.next=right;", "output.next=middle;"),
        ("item.prev=end;", "item.prev=a;"),
        ("next.prev=a;", ""),
        ("attach_owner(output,next);", ""),
        (
            "attach_owner(answer,output);",
            "attach_owner(output,answer);",
        ),
    ] {
        assert!(src.contains(from));
        assert!(sign("relocate", &src.replacen(from, to, 1)).is_err());
    }
}

#[test]
fn recovered_envelopes_allow_reordered_stores_but_not_a_different_carrier_or_link() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::{
            ResourceName,
            transition::{Destination, observe},
        },
    };
    let (lib, app) = choices::three(0, u64::MAX);
    let old = provider("relocate", &lib);
    let c = caller("rehome", &app, "main");
    let a = c.verify_caller("rehome", &[old.root()]).unwrap();
    let writes = "root.next=right; next.prev=a;\n        item.prev=end; item.next=end;";
    assert!(lib.contains(writes));
    let src = intrusive::shared_insert(&lib.replace(
        writes,
        "item.next=end; next.prev=a; item.prev=end; root.next=right;",
    ));
    let p = provider("relocate", &src);
    let full = intrusive::rehome(&src, &app);
    assert_eq!(a.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
    assert!(matches!(
        full.link_application(&a, &[], &[&old]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&a, &[], &[&p]).unwrap();
    let v = linked.preview();
    let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
    let root = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    let child = ResourceName::InductiveChild { parameter: 0 };
    let mut carried = 0;
    for o in &t.outcomes {
        match o.destinations[&root] {
            Destination::Returned { .. } => assert_eq!(o.destinations.len(), 1),
            Destination::Carried { by } => {
                assert_eq!(by, &child);
                assert!(matches!(
                    o.destinations[&child],
                    Destination::Returned { .. }
                ));
                carried += 1;
            }
            _ => panic!(),
        }
    }
    assert_eq!((t.outcomes.len(), carried), (5, 2));
    assert_eq!(linked.checked_protocols().unwrap().observations, 25);
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(2)]
    );
    for (from, to) in [
        ("next.prev=a;", "next.prev=middle;"),
        ("item.next=end;", "item.next=right;"),
        ("attach_owner(item,root);", "attach_owner(root,item);"),
        ("attach_owner(answer,root);", "attach_owner(root,answer);"),
    ] {
        assert!(src.contains(from));
        assert!(sign("relocate", &src.replacen(from, to, 1)).is_err());
    }
}

#[test]
fn direct_delivery_checks_all_five_private_cuts_and_both_attachment_frontiers() {
    use nera::verifier::summary::transition::observe;
    let swapped = REHOME
        .replace("let left=create();", "let left=empty();")
        .replace("let right=empty();", "let right=create();");
    let short = intrusive::singleton_destination();
    for (lib, src, cuts, attachments, value) in [
        (LIST, REHOME, vec![4, 3, 2], vec![1], 42),
        (&short, REHOME, vec![4, 3, 1], vec![0], 1),
        (LIST, swapped.as_str(), vec![1], vec![], 0),
        (&short, swapped.as_str(), vec![0], vec![], 0),
    ] {
        let p = provider("relocate", lib);
        let c = caller("rehome", src, "main");
        let a = c.verify_caller("rehome", &[p.root()]).unwrap();
        let full = intrusive::rehome(lib, src);
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        let prod = linked.checked_protocols().unwrap();
        assert_eq!(linked.delivery_steps(), p.protocol_steps());
        assert_eq!(p.protocol_steps(), 41);
        let replay = linked
            .replay_protocols(&full, &mut LogicBudget::default())
            .unwrap();
        assert_eq!(prod.caller, replay.caller);
        assert_eq!(prod.sites, prod.unreachable + prod.observations);
        assert_eq!(
            prod.conservation.values().map(|x| x.0).sum::<usize>(),
            cuts.len() + attachments.len()
        );
        let v = linked.preview();
        for (name, count, expected) in [("take", 5, cuts), ("insert", 2, attachments)] {
            let t = observe(v, transitions::id(v, &format!("relocate::{name}"))).unwrap();
            assert_eq!(t.outcomes.len(), count);
            assert!(
                t.outcomes
                    .iter()
                    .map(|o| o.world.return_evidence)
                    .eq(0..count)
            );
            assert_eq!(
                t.applications
                    .iter()
                    .map(|a| a.instance.return_evidence)
                    .collect::<Vec<_>>(),
                expected
            );
        }
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(value)]
        );
    }
}

const LIB: &str = include_str!("../../spec/cases/modules/intrusive/splice.nera");
const APP: &str = include_str!("../../spec/cases/modules/intrusive/exchange.nera");

fn sign(name: &str, text: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[(name, text)]), Default::default())
        .unwrap()
        .verify_provider(name)
}

#[test]
fn an_exact_tail_call_cannot_reissue_a_structured_delivery_as_a_relay() {
    use nera::session::diagnostics::ModuleReason;
    let chain = include_str!("../../spec/cases/modules/intrusive/chain.nera");
    for (lib, source, types, delegations) in [
        (
            "splice",
            LIB,
            "List Short Item Parts",
            &[
                ("create", "()->List", "()"),
                ("remove", "(q:List)->Parts", "(q)"),
                ("insert", "(q:Short,x:Item)->List", "(q,x)"),
                ("release", "(x:Item)->u64", "(x)"),
            ][..],
        ),
        (
            "chain",
            chain,
            "List",
            &[("rotate", "(q:List)->List", "(q)")][..],
        ),
        (
            "relocate",
            LIST,
            "List",
            &[
                ("take", "(x:Own<List>,k:u64)->Own<List>", "(x,k)"),
                ("insert", "(x:Own<List>,y:Own<List>)->Own<List>", "(x,y)"),
            ][..],
        ),
        (
            "nursery",
            trees::NURSERY,
            "Node Roots",
            &[("graft", "(x:Own<Node>,y:Own<Node>)->Roots", "(x,y)")][..],
        ),
        (
            "orchard",
            trees::ORCHARD,
            "Node Roots",
            &[("transplant", "()->Roots", "()")][..],
        ),
    ] {
        let p = provider(lib, source);
        let imports = types
            .split_whitespace()
            .map(|t| format!("use {lib}::{t};\n"))
            .collect::<String>();
        for &(op, sig, args) in delegations {
            let relay = format!(
                "module relay;\n{imports}use {lib}::{op};\npub fn forward{sig} {{return {op}{args};}}"
            );
            let local = CompilerSession::new(db(&[("relay", &relay)]), Default::default()).unwrap();
            let failure = local
                .verify_caller_detailed("relay", &[p.root()])
                .unwrap_err();
            assert_eq!(
                failure.diagnostic.reason,
                ModuleReason::DelegateMismatch,
                "{lib}::{op}"
            );
            assert!(matches!(
                failure.error,
                CallerError::Unsupported("structured delivery requires a direct application")
            ));
            let site = failure.diagnostic.primary.unwrap();
            assert_eq!(&relay[site.start()..site.end()], format!("{op}{args}"));
        }
    }
}

#[test]
fn typed_delivery_binds_the_originals_in_both_buffer_orders_and_every_close_exit() {
    let lib = include_str!("../support/binder.nera");
    let reader = include_str!("../support/reader.nera");
    let old = provider("binder", lib);
    let customer = caller("reader", reader, "main");
    let app = customer.verify_caller("reader", &[old.root()]).unwrap();
    assert_eq!(app.calls().len(), 3);
    // Even identical page contents do not permit the identity permutation.
    let wrong = lib
        .replace("result.x == s.y;", "result.x == s.x;")
        .replace("result.y == s.x;", "result.y == s.y;");
    assert!(sign("binder", &wrong).is_err());
    let changed = lib.replace(
        "let b=alloc<Page>(1); let c=alloc<Page>(1);",
        "let c=alloc<Page>(1); let b=alloc<Page>(1);",
    );
    let new = provider("binder", &changed);
    assert_eq!(
        app.check_reuse(&customer, &[new.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = CompilerSession::modules(
        db(&[("binder", &changed), ("reader", reader)]),
        Default::default(),
        "reader::main",
    )
    .unwrap();
    assert!(matches!(
        full.link_application(&app, &[], &[&old]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&app, &[], &[&new]).unwrap();
    assert_eq!(linked.delivery_steps(), new.protocol_steps());
    assert!(linked.delivery_steps() > 0);
    linked.replay(&full).unwrap();
    let x = interpret(linked.validated_unit().resolve().unwrap().runtime()).unwrap();
    assert_eq!(x.values(), [VirRuntimeValue::U64(42)]);
}

#[test]
fn equal_close_results_still_require_each_private_retirement_without_a_redistribution() {
    let original = include_str!("../support/binder.nera");
    let lib = original.replace("return answer;", "return 42;");
    let reader = "module reader; use binder::Stack; use binder::start; use binder::close; fn main()->u64 {let a=start(); let b=start(); let x=close(a); let y=close(b); return y;}";
    let signed = provider("binder", &lib);
    let customer = caller("reader", reader, "main");
    let app = customer.verify_caller("reader", &[signed.root()]).unwrap();
    let full = CompilerSession::modules(
        db(&[("binder", &lib), ("reader", reader)]),
        Default::default(),
        "reader::main",
    )
    .unwrap();
    let link = full.link_application(&app, &[], &[&signed]).unwrap();
    let report = link.checked_protocols().unwrap();
    assert_eq!((report.sites, report.observations), (4, 4));
    let costs = report
        .conservation
        .iter()
        .map(|(key, n)| {
            let InterfaceDeclarationIdentity::Named { name, .. } = key else {
                panic!()
            };
            (name.as_str(), *n)
        })
        .collect::<Vec<_>>();
    assert_eq!(costs, [("close", (2, 144)), ("start", (2, 46))]);
    link.replay(&full).unwrap();
    assert_eq!(
        interpret(link.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn issued_equations_replay_on_the_closed_abi_not_the_provider_numbering() {
    let p = provider("splice", LIB);
    assert_eq!(p.protocol_steps(), 83);
    let c = caller("exchange", APP, "main");
    let a = c.verify_caller("exchange", &[p.root()]).unwrap();
    let old = a.replay_protocols(&mut LogicBudget::default()).unwrap();
    assert_eq!(a.protocols(), Some(&old));
    assert_eq!(old.calls, 8);
    let changed = LIB
        .replace(
            "result.rest.head == q.head;\n    result.rest.last == q.last;",
            "result.rest.last == q.last;\n    result.rest.head == q.head;",
        )
        .replace("first", "middle")
        .replace("Linked", "Adjacent");
    assert_ne!(changed, LIB);
    let fresh = provider("splice", &changed);
    assert_eq!(a.check_reuse(&c, &[fresh.root()]), Ok(ReuseKind::Exact));
    let full = CompilerSession::modules(
        db(&[("exchange", APP), ("splice", &changed)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    assert!(matches!(
        full.link_application(&a, &[], &[&p]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&a, &[], &[&fresh]).unwrap();
    assert_eq!(linked.delivery_steps(), 83);
    let audit = linked.checked_protocols().unwrap();
    assert_eq!(
        (audit.sites, audit.unreachable, audit.observations),
        (8, 0, 8)
    );
    assert_eq!(audit.conservation.values().map(|x| x.0).sum::<usize>(), 8);
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn a_reversed_joint_fold_is_not_a_reversed_delivery() {
    let original = provider("splice", LIB);
    let customer = caller("exchange", APP, "main");
    let application = customer
        .verify_caller("exchange", &[original.root()])
        .unwrap();
    let reverse = LIB.replace(
        "fold Pair(h,b);\n    fold Detached(a);",
        "fold Detached(a);\n    fold Pair(h,b);",
    );
    assert_ne!(reverse, LIB);
    let fresh = provider("splice", &reverse);
    assert_eq!(fresh.protocol_steps(), 83);
    assert_eq!(
        application.check_reuse(&customer, &[fresh.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = CompilerSession::modules(
        db(&[("exchange", APP), ("splice", &reverse)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    assert!(matches!(
        full.link_application(&application, &[], &[&original]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&application, &[], &[&fresh]).unwrap();
    let report = linked.checked_protocols().unwrap();
    assert_eq!(
        (
            report.observations,
            report.logic_steps,
            linked.delivery_steps()
        ),
        (8, 1016, 83)
    );
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    // Same underlying permutation of folded records; no change to the
    // public result field order or to the original leaf equation is implied.
    let wrong = reverse
        .replace(
            "result.rest.last == q.last;",
            "result.rest.last == q.first;",
        )
        .replace(
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        );
    assert!(matches!(
        sign("splice", &wrong),
        Err(ProviderError::Interface(_))
    ));
}

#[test]
fn missing_mistyped_or_duplicated_delivery_is_not_an_implicit_permutation() {
    let (body, defs) = LIB.split_once("delivery remove").unwrap();
    for text in [
        body.to_owned(),
        format!(
            "{body}delivery remove{}",
            defs.split_once("delivery insert").unwrap().0
        ),
    ] {
        assert!(matches!(
            sign("splice", &text),
            Err(ProviderError::Interface(_))
        ));
    }
    for (from, to) in [
        ("result.rest.head == q.head;", ""),
        ("result.rest.head == q.head;", "result.rest.last == q.head;"),
        (
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        ),
        (
            "result.item.node == q.first;",
            "result.item.key == q.first;",
        ),
        ("result.first == item.node;", "result.first == other.node;"),
        ("delivery insert", "pub delivery insert"),
        ("delivery remove", "delivery private_operation"),
    ] {
        let text = LIB.replace(from, to);
        assert_ne!(text, LIB);
        assert!(
            matches!(sign("splice", &text), Err(ProviderError::Frontend(_))),
            "{to}"
        );
    }
    let swapped = LIB
        .replace(
            "result.rest.last == q.last;",
            "result.rest.last == q.first;",
        )
        .replace(
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        );
    assert!(matches!(
        sign("splice", &swapped),
        Err(ProviderError::Interface(
            nera::InterfaceArtifactError::Inconsistent("incomplete package exit or effects")
        ))
    ));
    // Even a physically valid implementation of a *different* partition
    // cannot silently change the advertised order by changing its proof.
    let both = swapped.replace("h.next=&raw mut *b; b.prev=&raw mut *h;\n    a.prev=null<Node>(); a.next=null<Node>();", "a.next=null<Node>(); b.prev=null<Node>();")
        .replace("    fold Pair(h,b);\n    fold Detached(a);","    fold Pair(h,a);\n    fold Detached(b);")
        .replace("Short{head:h,last:b}","Short{head:h,last:a}").replace("Item{node:a}","Item{node:b}");
    assert!(matches!(
        sign("splice", &both),
        Err(ProviderError::Interface(
            nera::InterfaceArtifactError::Inconsistent("incompatible package delivery")
        ))
    ));
}

#[test]
fn a_single_product_can_prove_a_different_permutation_but_not_by_value() {
    let lib = include_str!("../../spec/cases/modules/intrusive/chain.nera")
        .replace("b.value=30;", "b.value=12;");
    let correct = format!(
        "{lib}\ndelivery rotate {{ result.head == q.head; result.last == q.first; result.first == q.last; }}"
    );
    assert_eq!(provider("chain", &correct).protocol_steps(), 61);
    let wrong = format!(
        "{lib}\ndelivery rotate {{ result.head == q.head; result.last == q.last; result.first == q.first; }}"
    );
    assert!(matches!(
        sign("chain", &wrong),
        Err(ProviderError::Interface(_))
    ));
}
