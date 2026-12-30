//! A returned member and a list root have the same surface type. Test that
//! only the current hit can cross the second ABI slot, once, even across sites.
use super::{stream_tests::owners, *};
use nera::{
    interface_contract::{EffectTarget::Parameter, SealedExit},
    session::{ProviderError, ReuseKind},
    verifier::{
        inductive::extraction::Case,
        summary::{CallSummaryUse, Knowledge, ResourceName, SummaryValue},
    },
};
use std::collections::BTreeSet;

fn issue(src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("relocate", src)]), Default::default())
        .unwrap()
        .verify_provider("relocate")
}
fn application(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("rehome", src)]), Default::default(), "rehome::main").unwrap()
}
pub(super) fn output(call: &CallSummaryUse) -> AbstractAllocationId {
    assert_eq!(call.outcome, CallSummaryOutcome::Applied);
    let [w] = call.observation.worlds.as_slice() else {
        panic!()
    };
    let [AbstractValue::Pointer(p), AbstractValue::Permission(t)] = w.results.as_slice() else {
        panic!()
    };
    let AbstractProvenance::Known(id) = p.provenance() else {
        panic!()
    };
    assert_eq!(p.provenance(), t.provenance());
    assert_eq!(t.availability(), PermissionAvailability::Available);
    id
}

#[test]
fn deferred_cuts_locate_the_original_store_not_the_shared_return() {
    use nera::verifier::inductive::extraction::{ExtractionFailure, replay_segment_extraction};
    let shared = shared_take(RELOCATE);
    for (from, to) in [
        ("output.next=right;", "output.next=middle;"),
        ("item.prev=end;", "item.prev=a;"),
        ("item.next=end;", "item.next=right;"),
        ("next.prev=a;", "next.prev=middle;"),
    ] {
        let src = shared.replacen(from, to, 1);
        let full = rehome(&src, REHOME);
        let analysis = full.analyze("rehome").unwrap();
        let vir = analysis.frontend().vir().unwrap();
        let unit = vir.resolve().unwrap();
        let f = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "relocate::take")
            .unwrap();
        let Some(nera::PredicateBody::Inductive(def)) =
            &vir.as_unit().specs.predicates()[0].representation
        else {
            panic!()
        };
        let error =
            replay_segment_extraction(&unit, f.id, def, &mut Default::default()).unwrap_err();
        let ExtractionFailure::Instruction(loc) = error else {
            panic!("{error:?}")
        };
        let span = vir.as_unit().source_map.source_span(loc).unwrap().span;
        assert_eq!(span.start(), src.find(to).unwrap());
    }
}

#[test]
fn forwarded_result_cannot_pay_for_insertion_with_any_previous_carrier() {
    let provider = issue(RELOCATE).unwrap();
    let app = forwarded_choices();
    let verify = |src: &str| application(src).verify_caller("rehome", &[provider.root()]);
    let proof = verify(&app).unwrap();
    let full = rehome(RELOCATE, &app);
    let link = full.link_application(&proof, &[], &[&provider]).unwrap();
    let unit = link.validated_unit();
    let main = &link.preview().verification().unwrap().functions()[&unit.as_unit().runtime.entry];
    let [left, right, _, _, take, insert, ..] = main.summary().call_uses.as_slice() else {
        panic!()
    };
    assert_eq!(output(take), owners(left, true)[2]);
    assert_eq!(output(insert), owners(right, true)[0]);
    let moved = insert.observation.worlds[0].resources.last().unwrap();
    assert_eq!(
        moved.formal,
        ResourceName::Input {
            parameter: 2,
            payload_offsets: vec![]
        }
    );
    assert_eq!(moved.allocation, output(take));
    for previous in ["original", "mid", "answer", "carried", "sealed", "rest"] {
        let bad = app.replace("insert(right,item)", &format!("insert(right,{previous})"));
        assert!(verify(&bad).is_err(), "{previous}");
        assert!(
            !rehome(RELOCATE, &bad)
                .verify("rehome")
                .unwrap()
                .is_checked(),
            "{previous}"
        );
    }
}

#[test]
fn relocate_public_insert_preserves_physical_identity_and_rechecks_each_current_membership() {
    let provider = issue(RELOCATE).unwrap();
    assert_eq!(provider.verified_function_count(), 5);
    let public = provider.root().summary();
    assert_eq!(&public.contracts().segments, public.opaque_types());
    assert!(public.module().types.is_empty() && public.contracts().predicates.is_empty());
    for private in [
        "prev",
        "next",
        "InductiveChild",
        "Chain(",
        "payload_offsets",
    ] {
        assert!(
            !format!("{:?}", provider.root()).contains(private),
            "{private}"
        );
    }
    for (same, app) in [
        (false, REHOME),
        (true, &rehome_same()),
        (false, REHOME_MATCH),
        (true, &same_match()),
    ] {
        let proof = application(app)
            .verify_caller("rehome", &[provider.root()])
            .unwrap();
        let signed = &proof.assumptions()["relocate"];
        let inserted = proof
            .calls()
            .iter()
            .find(|c| c.span.start() == app.find("insert(").unwrap())
            .unwrap();
        assert_eq!(signed.exits[&inserted.target], SealedExit::SegmentInserted);
        let e = &signed.effects[&inserted.target];
        assert_eq!(e.may_read, [Parameter(0)].into());
        assert_eq!(e.may_write, [Parameter(0), Parameter(1)].into());
        assert!(e.may_free.is_empty());
        let full = rehome(RELOCATE, app);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(run(linked.validated_unit()), 42);
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().audit_complete
            && f.summary().state == SummaryState::Closed));
        let take = report
            .functions()
            .values()
            .find_map(|f| f.summary().extraction.as_ref())
            .unwrap();
        let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
        let [left, right, first, insert, old, discard, new, release] =
            entry.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let mut a = owners(left, true);
        let b = owners(right, true);
        let all = a.iter().chain(&b).copied().collect::<BTreeSet<_>>();
        assert_eq!(all.len(), 6);
        assert_eq!(owners(first, false), a);
        let x = a.remove(2);
        assert_eq!(output(first), x);
        let (prior, dest) = if same { (b, a) } else { (a, b) };
        let [w] = insert.observation.worlds.as_slice() else {
            panic!()
        };
        assert_eq!(w.return_evidence, 1);
        assert_eq!(output(insert), dest[0]);
        assert_eq!(w.resources.len(), dest.len() + 1);
        for (i, r) in w.resources.iter().enumerate() {
            let (name, id) = if i == dest.len() {
                (
                    ResourceName::Input {
                        parameter: 2,
                        payload_offsets: vec![],
                    },
                    x,
                )
            } else if i == 0 {
                (
                    ResourceName::Input {
                        parameter: 0,
                        payload_offsets: vec![],
                    },
                    dest[0],
                )
            } else {
                (ResourceName::InductiveChild { parameter: 0 }, dest[i])
            };
            assert_eq!(
                (&r.formal, r.allocation, r.base, r.size),
                (&name, id, 0, 24)
            );
        }
        for call in [old, discard] {
            assert_eq!(owners(call, false), prior);
        }
        assert_eq!(output(old), prior[0]);
        let mut actual = dest.clone();
        actual.insert(1, x);
        assert_eq!(owners(new, false), actual);
        assert_eq!(output(new), x);
        assert_eq!(owners(release, false), dest);
        for (call, kind) in [
            (first, Case::ThereHit),
            (
                old,
                if same {
                    Case::LastChild
                } else {
                    Case::ThereMiss
                },
            ),
            (new, Case::Here),
        ] {
            assert_eq!(
                take.exits[call.observation.worlds[0].return_evidence].0,
                kind
            );
        }
        let insert = report
            .functions()
            .values()
            .find(|f| f.summary().binding == *insert.observation.dependency.as_ref().unwrap())
            .unwrap();
        assert_eq!(insert.cfg().returns().len(), 2);
        assert_eq!(insert.postconditions().len(), 2);
        let s = insert.summary();
        assert!(s.call_uses.is_empty() && s.recursion.is_none());
        assert_eq!(s.effects, w.effects);
        let Knowledge::Known(reads) = &s.effects.may_read else {
            panic!()
        };
        let Knowledge::Known(writes) = &s.effects.may_write else {
            panic!()
        };
        assert_eq!((reads.len(), writes.len()), (1, 4));
        assert!(
            writes
                .iter()
                .any(|r| r.resource == ResourceName::InductiveChild { parameter: 0 })
        );
        let Knowledge::Known(returns) = &s.normal_returns else {
            panic!()
        };
        assert_eq!(returns.len(), 1);
        assert_eq!(returns[0].worlds.len(), 2);
        for (index, world) in returns[0].worlds.iter().enumerate() {
            assert_eq!(world.return_evidence, index);
            assert_eq!(world.effects, s.effects);
            assert_eq!(world.resources.len(), 2);
            for r in &world.resources {
                assert_eq!(
                    (r.liveness, r.ownership),
                    (LivenessState::Live, OwnershipState::Owned)
                );
            }
            let SummaryValue::Permission(t) = &world.values[1].value else {
                panic!()
            };
            assert_eq!(
                t.resource,
                Knowledge::Known(ResourceName::Input {
                    parameter: 0,
                    payload_offsets: vec![]
                })
            );
        }
        let [exit] = entry.cfg().returns() else {
            panic!()
        };
        for id in all {
            let allocation = exit.state().allocation(id).unwrap();
            assert_eq!(
                (allocation.liveness(), allocation.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
    }
}

#[test]
fn relocate_direct_destruction_and_round_trip_transfer_the_same_owner_without_freeing_it() {
    let provider = issue(RELOCATE).unwrap();
    for (app, round_trip) in [(rehome_direct(), false), (rehome_back(), true)] {
        let proof = application(&app)
            .verify_caller("rehome", &[provider.root()])
            .unwrap();
        let full = rehome(RELOCATE, &app);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        linked.replay(&full).unwrap();
        assert_eq!(run(linked.validated_unit()), 42);
        let report = linked.preview().verification().unwrap();
        let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
        let [left, right, first, insert, tail @ ..] = entry.summary().call_uses.as_slice() else {
            panic!()
        };
        let mut a = owners(left, true);
        let mut b = owners(right, true);
        let x = a.remove(2);
        assert_eq!(output(first), x);
        b.insert(1, x);
        assert_eq!(output(insert), b[0]);
        if round_trip {
            let [old, new, back, dest, source] = tail else {
                panic!()
            };
            assert_eq!(owners(old, false), a);
            assert_eq!(owners(new, false), b);
            assert_eq!(output(new), x);
            let w = &back.observation.worlds[0];
            assert_eq!(w.resources.last().unwrap().allocation, x);
            assert_eq!(output(back), a[0]);
            b.remove(1);
            a.insert(1, x);
            assert_eq!(owners(dest, false), b);
            assert_eq!(owners(source, false), a);
        } else {
            let [source, dest] = tail else { panic!() };
            assert_eq!(owners(source, false), a);
            assert_eq!(owners(dest, false), b);
        }
    }
}

#[test]
fn relocate_walks_both_edited_chains_and_preserves_an_unrelated_spine() {
    let lib = relocate_with_walk();
    let provider = issue(&lib).unwrap();
    for (client, back) in [(REHOME, false), (rehome_back().as_str(), true)] {
        for limit in [0, 1, 2, 9, u64::MAX] {
            let app = rehome_walk(client, limit);
            let proof = application(&app)
                .verify_caller("rehome", &[provider.root()])
                .unwrap();
            let imports = &proof.assumptions()["relocate"];
            let reads = proof
                .calls()
                .iter()
                .filter(|c| imports.exits[&c.target] == SealedExit::SegmentReturned)
                .map(|c| c.span.start())
                .collect::<Vec<_>>();
            assert_eq!(reads.len(), 3);
            assert_eq!(
                reads,
                app.match_indices("walk(")
                    .map(|(i, _)| i)
                    .collect::<Vec<_>>()
            );
            let full = rehome(&lib, &app);
            let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
            linked.replay(&full).unwrap();
            assert_eq!(run(linked.validated_unit()), 42);
            let report = linked.preview().verification().unwrap();
            assert!(report.trust_report().entries().is_empty());
            let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
            let [
                third,
                initial,
                before,
                right,
                first,
                insert,
                joined,
                old,
                missed,
                tail @ ..,
                last,
            ] = entry.summary().call_uses.as_slice()
            else {
                panic!()
            };
            let untouched = owners(third, true);
            let mut a = owners(initial, true);
            let mut b = owners(right, true);
            let all = untouched
                .iter()
                .chain(&a)
                .chain(&b)
                .copied()
                .collect::<BTreeSet<_>>();
            assert_eq!(all.len(), 8);
            // Each read-only call must transport exactly the same spine in
            // both summary worlds, even if this limit always exits early.
            let check_walk = |call: &CallSummaryUse, expected: &[AbstractAllocationId]| {
                assert_eq!(owners(call, false), expected);
                assert_eq!(
                    call.observation
                        .worlds
                        .iter()
                        .map(|w| w.return_evidence)
                        .collect::<BTreeSet<_>>(),
                    [0, 1].into()
                );
            };
            check_walk(before, &a);
            assert_eq!(owners(first, false), a);
            let x = a.remove(2);
            assert_eq!(output(first), x);
            assert_eq!(output(insert), b[0]);
            b.insert(1, x);
            check_walk(joined, &b);
            assert_eq!(owners(old, false), a);
            assert_eq!(output(old), a[0]);
            check_walk(missed, &a);
            if back {
                let [second, returned, dest, source] = tail else {
                    panic!()
                };
                assert_eq!(owners(second, false), b);
                assert_eq!(output(second), x);
                assert_eq!(output(returned), a[0]);
                a.insert(1, b.remove(1));
                assert_eq!(owners(dest, false), b);
                assert_eq!(owners(source, false), a);
            } else {
                let [discard, second, release] = tail else {
                    panic!()
                };
                assert_eq!(owners(discard, false), a);
                assert_eq!(owners(second, false), b);
                assert_eq!(output(second), x);
                b.remove(1);
                assert_eq!(owners(release, false), b);
            }
            assert_eq!(owners(last, false), untouched);
            let [exit] = entry.cfg().returns() else {
                panic!()
            };
            for id in all {
                let obj = exit.state().allocation(id).unwrap();
                assert_eq!(
                    (obj.liveness(), obj.ownership()),
                    (LivenessState::Dead, OwnershipState::Unowned)
                );
            }
        }
    }
}

#[test]
fn relocate_direct_miss_walk_requires_the_original_root_and_all_real_arguments() {
    let lib = relocate_with_walk();
    let provider = issue(&lib).unwrap();
    let app = rehome_walk(REHOME, 1);
    let reject = |s: &str| {
        application(s)
            .verify_caller_detailed("rehome", &[provider.root()])
            .unwrap_err()
    };
    let call = "walk(probe_result,null<List>(),null<List>(),1)";
    for (to, site, reason) in [
        (
            "walk(third,null<List>(),null<List>(),1)",
            "let previous=",
            "miss must move the original segment",
        ),
        (
            "walk(probe_result,null<List>(),null<u64>(),1)",
            "null<u64>()",
            "expected the segment's typed null endpoint",
        ),
    ] {
        let bad = app.replace(call, to);
        let failure = reject(&bad);
        assert!(
            matches!(failure.error,CallerError::Unsupported(e) if e==reason),
            "{failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            bad.find(site).unwrap()
        );
    }
    let bad = app.replace(call, "walk(probe_result,null<List>(),null<List>(),true)");
    assert!(
        matches!(reject(&bad).error,CallerError::Frontend(span,_) if span.start()==bad.find("true").unwrap())
    );
    let bad = app.replace("destroy(previous,", "destroy(probe_result,");
    let failure = reject(&bad);
    assert!(matches!(
        failure.error,
        CallerError::Unsupported("expected a live package of the declared type")
    ));
    assert_eq!(
        failure.diagnostic.primary.unwrap().start(),
        bad.find("destroy(probe_result").unwrap() + "destroy(".len()
    );
    // The concrete path misses on the old chain. Independence still requires
    // paying for the third chain on the alternative (duplicate-key) path.
    let bad = app.replace("let done2=destroy(third,null<List>(),null<List>());", "");
    assert!(
        matches!(reject(&bad).error, CallerError::OutstandingOwner(span) if span.start()==bad.find("return 2;").unwrap())
    );
}

#[test]
fn relocate_a_same_layout_provider_cannot_receive_another_protocols_member() {
    let source = relocate_with_walk();
    let original = issue(&source).unwrap();
    let lib = source
        .replace("relocate", "elsewhere")
        .replace("List", "Other")
        .replace("insert(", "place(")
        .replace("empty(", "blank(")
        .replace("destroy(", "dispose(")
        .replace("walk(", "tour(");
    let foreign = CompilerSession::new(db(&[("elsewhere", &lib)]), Default::default())
        .unwrap()
        .verify_provider("elsewhere")
        .unwrap();
    // The destination, its empty constructor and both possible releases
    // belong to the foreign protocol. Only the inserted member is local.
    let app = rehome_direct()
        .replace(
            "use relocate::empty;",
            "use elsewhere::Other;\nuse elsewhere::blank;",
        )
        .replace(
            "use relocate::insert;",
            "use elsewhere::place;\nuse elsewhere::dispose;",
        )
        .replace("let right=empty();", "let right=blank();")
        .replace("insert(right,item)", "place(right,item)")
        .replace(
            "destroy(right,null<List>(),null<List>())",
            "dispose(right,null<Other>(),null<Other>())",
        )
        .replace(
            "destroy(changed,null<List>(),null<List>())",
            "dispose(changed,null<Other>(),null<Other>())",
        );
    let wrong_reader = rehome_walk(REHOME, 1)
        .replace(
            "module rehome;",
            "module rehome;\nuse elsewhere::Other;\nuse elsewhere::tour;",
        )
        .replace(
            "walk(probe_result,null<List>(),null<List>(),1)",
            "tour(probe_result,null<Other>(),null<Other>(),1)",
        );
    for imports in [
        [original.root(), foreign.root()],
        [foreign.root(), original.root()],
    ] {
        let failure = application(&app)
            .verify_caller_detailed("rehome", &imports)
            .unwrap_err();
        assert!(
            matches!(
                failure.error,
                CallerError::Unsupported("expected the detached member of this protocol")
            ),
            "{failure:?}"
        );
        let d = failure.diagnostic;
        assert_eq!(d.module.as_deref(), Some("rehome"));
        assert_eq!(d.dependency.as_deref(), Some("elsewhere"));
        let site = d.primary.unwrap();
        assert_eq!(
            site.start(),
            app.find("place(right,item)").unwrap() + "place(right,".len()
        );
        assert_eq!(&app[site.start()..site.end()], "item");
        let failure = application(&wrong_reader)
            .verify_caller_detailed("rehome", &imports)
            .unwrap_err();
        assert!(
            matches!(
                failure.error,
                CallerError::Unsupported("miss must move the original segment")
            ),
            "{failure:?}"
        );
        assert_eq!(
            failure.diagnostic.primary.unwrap().start(),
            wrong_reader.find("let previous=tour(").unwrap()
        );
    }
}

#[test]
fn relocate_hidden_length_and_duplicate_key_change_the_path_but_not_client_assumptions() {
    let orig = issue(RELOCATE).unwrap();
    for app in [REHOME, REHOME_MATCH] {
        let client = application(app);
        let proof = client.verify_caller("rehome", &[orig.root()]).unwrap();
        for (src, answer) in [
            (singleton_destination(), 1),
            (RELOCATE.replace("first.key=11", "first.key=42"), 2),
            (RELOCATE.replace("second.key=42", "second.key=12"), 0),
            (
                RELOCATE.replace("Chain", "Private").replace(
                    "prev:ptr<List>, next:ptr<List>, key:u64",
                    "key:u64, next:ptr<List>, prev:ptr<List>",
                ),
                42,
            ),
        ] {
            let fresh = issue(&src).unwrap();
            assert_eq!(
                proof.check_reuse(&client, &[fresh.root()]),
                Ok(ReuseKind::Exact)
            );
            let full = rehome(&src, app);
            assert!(full.link_application(&proof, &[], &[&orig]).is_err());
            let linked = full.link_application(&proof, &[], &[&fresh]).unwrap();
            linked.replay(&full).unwrap();
            assert_eq!(run(linked.validated_unit()), answer);
            let report = linked.preview().verification().unwrap();
            let entry = &report.functions()[&linked.validated_unit().as_unit().runtime.entry];
            let calls = &entry.summary().call_uses;
            let a = owners(&calls[0], true);
            let b = owners(&calls[1], true);
            if answer == 0 {
                assert_eq!(calls.len(), 5);
                continue;
            }
            let w = &calls[3].observation.worlds[0];
            assert_eq!(w.return_evidence, usize::from(answer != 1));
            let selected = output(&calls[2]);
            assert_eq!(w.resources.last().unwrap().allocation, selected);
            if answer == 2 {
                assert_eq!(selected, a[1]);
                assert_eq!(output(&calls[4]), a[2]);
                assert_eq!(owners(calls.last().unwrap(), false), [b[0], a[1], b[1]]);
            } else if answer == 1 {
                assert_eq!(b.len(), 1);
                // Insertion after a singleton makes the new node terminal. It
                // remains attached and is deliberately not an interior hit.
                assert_eq!(owners(calls.last().unwrap(), false), [b[0], a[2]]);
            }
        }
    }
}

#[test]
fn relocate_same_type_does_not_authorize_swapped_reused_or_missing_inputs() {
    let provider = issue(RELOCATE).unwrap();
    let reject = |src: &str| {
        application(src)
            .verify_caller_detailed("rehome", &[provider.root()])
            .unwrap_err()
    };
    for to in [
        "insert(item,right)",
        "insert(right,rest)",
        "insert(item,item)",
        "insert(right,answer)",
    ] {
        let app = REHOME.replace("insert(right,item)", to);
        let bad = reject(&app);
        assert!(
            matches!(
                bad.error,
                CallerError::Unsupported("expected the detached member of this protocol")
            ),
            "{bad:?}"
        );
        assert_eq!(
            bad.diagnostic.primary.unwrap().start(),
            app.find(to).unwrap() + to.find(',').unwrap() + 1
        );
    }
    for to in ["insert(item,right)", "insert(right,rest)"] {
        let app = REHOME.replace("insert(right,item)", to);
        let full = rehome(RELOCATE, &app);
        let v = full.verify("rehome").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==app.find(to).unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))));
    }
    let app = REHOME.replace("let old=", "let bad=insert(changed,rest); let old=");
    assert!(matches!(
        reject(&app).error,
        CallerError::Unsupported("insertion requires a detached member")
    ));
    for site in ["free(item);", "free(right);"] {
        let app = REHOME.replace("let old=", &format!("{site} let old="));
        let v = rehome(RELOCATE, &app).verify("rehome").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==app.find(site).unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PermissionAvailable{..}))));
    }
    let app = REHOME.replace("let moved=destroy(changed,null<List>(),null<List>());", "");
    assert!(
        matches!(reject(&app).error,CallerError::OutstandingOwner(span) if span.start()==app.find("return 2").unwrap())
    );
    let app = REHOME.replace(
        "let changed=insert(right,item);",
        "let borrowed=&*item; let changed=insert(right,item);",
    );
    assert!(matches!(
        reject(&app).error,
        CallerError::Unsupported("expected a detached member move or release")
    ));
}

#[test]
fn relocate_neither_constructor_arm_can_skip_the_backlink_or_slot_proof() {
    let (pre, body) = RELOCATE.split_once("pub fn insert").unwrap();
    for (from, to) in [
        ("next.prev=x;", ""),
        ("next.prev=x;", "next.prev=a;"),
        ("item.next=b;", "item.next=nil;"),
        ("if b==nil", "if b!=nil"),
        ("item.prev=a;\n        attach", "\n        attach"),
        ("attach_owner(item,next);", "attach_owner(root,next);"),
    ] {
        let src = format!("{pre}pub fn insert{}", body.replace(from, to));
        let Err(ProviderError::Unproved(ds)) = issue(&src) else {
            panic!("{from}")
        };
        assert!(ds.iter().any(|d|d.source_span().start()==src.find("attach_owner(root,item);\n        return root;").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))),"{from}");
    }
}
