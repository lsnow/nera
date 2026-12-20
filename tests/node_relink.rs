//! R1 capability probes and N01–N05 source-level acceptance. The symbolic
//! frame and owner-identity replay live with the located predicate tests.
#[path = "node_relink/authorization.rs"]
mod authorization;
#[path = "node_relink/auxiliary.rs"]
mod auxiliary;
#[path = "support/cli_process.rs"]
mod cli_process;
#[path = "node_relink/end_to_end.rs"]
mod end_to_end;
#[path = "node_relink/exits.rs"]
mod exits;
#[path = "support/node_relink.rs"]
mod fixture;
#[path = "support/frontend_checks.rs"]
mod frontend_checks;
#[path = "node_relink/identity.rs"]
mod identity;
#[path = "node_relink/lifetime.rs"]
mod lifetime;
use fixture::{APP, LOCAL, NODES};
use nera::{ObligationStatus, ResourceObligationKind as K, SourceFile, VirRuntimeValue};

fn rejected_at(source: &str, reason: &str) {
    let output = nera::analyze(&SourceFile::from_text("relink.nera", source));
    assert!(output.vir().is_none());
    assert!(
        output
            .issues()
            .iter()
            .any(|i| i.diagnostic().message().contains(reason)),
        "{:?}",
        output.issues()
    );
}

#[test]
fn local_insert_fold_unlink_and_release_preserve_neighbors() {
    frontend_checks::checked("node-relink.nera", LOCAL, 42);
}

fn without_assertions(source: &str) -> String {
    let plain = source
        .lines()
        .filter(|l| !l.trim_start().starts_with("assert "))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(!plain.contains("assert "));
    plain
}

#[test]
fn incomplete_insertion_fails_at_the_fold_even_without_runtime_checks() {
    let plain = without_assertions(LOCAL);
    frontend_checks::checked("without-asserts.nera", &plain, 42);
    for (edge, action) in [
        ("right.prev=x;", 1),
        ("item.prev=a;", 2),
        ("item.next=b;", 2),
        ("left.next=x;", 3),
    ] {
        let bad = plain.replace(edge, "");
        assert_ne!(bad, plain);
        let output = frontend_checks::accepted("broken-link.nera", &bad);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0(), "{edge}");
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| {
                    !o.obligation().is_proven()
                        && o.obligation().kind() == K::PredicateActionValid { action }
                }),
            "{edge}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn removal_requires_a_new_structural_obligation_not_just_memory_safety() {
    // The old three-node package is retired, not refolded. The detached
    // node's non-null predecessor is harmless to memory safety before free.
    let bad = LOCAL.replace("    item.prev=end; item.next=end;", "    item.next=end;");
    assert_ne!(bad, LOCAL);
    let output = frontend_checks::accepted("still-linked.nera", &bad);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(|o| {
                matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && !o.obligation().is_proven()
                    && o.finding().source_span().start()
                        == bad.find("assert item.prev == end").unwrap()
            })
    );
    frontend_checks::checked("no-detachment-claim.nera", &without_assertions(&bad), 42);
}

#[test]
fn removing_a_node_rebuilds_the_pair_and_keeps_the_detached_owner() {
    let target = LOCAL
        .replace(
            "    let value=item.value;",
            r#"    fold Chain(right,end,left,b);
    fold Chain(left,end,end,b);
    unfold Chain(left,end,end,b);
    unfold Chain(right,end,left,b);
    let value=item.value;"#,
        )
        .replace(
            "finish Chain(right,end,item,b);",
            "finish Chain(right,end,left,b);",
        );
    frontend_checks::checked("remove.nera", &target, 42);
}

#[test]
fn inserting_into_an_open_pair_replaces_its_old_tail() {
    let target = LOCAL
        .replace(
            "    item.prev=a;",
            r#"    fold Chain(end,end,right,b);
    fold Chain(right,end,left,b);
    fold Chain(left,end,end,b);
    unfold Chain(left,end,end,b);
    unfold Chain(right,end,left,b);
    item.prev=a;"#,
        )
        .replace(
            "    fold Chain(end,end,right,b);\n    fold Chain(right,end,item,b);",
            "    fold Chain(right,end,item,b);",
        );
    frontend_checks::checked("insert.nera", &target, 42);
}

const REPLACE: &str = include_str!("../spec/cases/verify/node-relink-replace.nera");
const FRAME: &str = include_str!("../spec/cases/verify/node-relink-frame.nera");

#[test]
fn replacement_preserves_an_open_prefix_and_a_nonempty_closed_suffix() {
    frontend_checks::checked("replace.nera", REPLACE, 42);
    frontend_checks::checked("frame.nera", FRAME, 42);
    let renamed = FRAME
        .replace("Node", "Entry")
        .replace("Chain", "Span")
        .replace("prev", "back")
        .replace("next", "onward");
    frontend_checks::checked("renamed.nera", &renamed, 42);
}

const WINDOW: &str = include_str!("../spec/cases/verify/node-window.nera");

#[test]
fn n01_window_checks_structure_with_and_without_runtime_assertions() {
    frontend_checks::checked("node-window.nera", WINDOW, 42);
    frontend_checks::checked(
        "node-window-without-asserts.nera",
        &without_assertions(WINDOW),
        42,
    );
}

#[test]
fn n01_window_rejects_missing_or_wrong_links_at_the_replacement() {
    let insert = "item.back=a; item.onward=b; left.onward=x; right.back=x;";
    let remove = "left.onward=b; right.back=a; item.back=end; item.onward=end;";
    for (stores, faults, fold) in [
        (
            insert,
            [
                "item.back=a;",
                "item.onward=b;",
                "left.onward=x;",
                "right.back=x;",
            ],
            "fold Span(right,end,item,z)",
        ),
        (
            remove,
            [
                "left.onward=b;",
                "right.back=a;",
                "item.back=end;",
                "item.onward=end;",
            ],
            "fold Span(right,end,left,z)",
        ),
    ] {
        for store in faults {
            let broken = WINDOW.replace(stores, &stores.replace(store, ""));
            assert_ne!(broken, WINDOW);
            fails_at_fold(&broken, fold);
        }
    }
    for (stores, old, new, fold) in [
        (
            insert,
            "item.onward=b;",
            "item.onward=end;",
            "fold Span(right,end,item,z)",
        ),
        (
            remove,
            "left.onward=b;",
            "left.onward=q;",
            "fold Span(right,end,left,z)",
        ),
    ] {
        let broken = WINDOW.replace(stores, &stores.replace(old, new));
        assert_ne!(broken, WINDOW);
        fails_at_fold(&broken, fold);
    }
}

#[test]
fn n01_window_cannot_write_either_sealed_segment_even_if_it_restores_the_link() {
    let window = without_assertions(WINDOW);
    for (write, restore) in [
        ("pre.onward=x;", "pre.onward=a;"),
        ("post.back=x;", "post.back=b;"),
    ] {
        let broken = window.replace(
            "    item.back=a;",
            &format!("    {write} {restore} item.back=a;"),
        );
        let site = broken.find(write).unwrap();
        let output = frontend_checks::accepted("node-window-foreign-write.nera", &broken);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| {
                    matches!(o.obligation().kind(), K::PermissionAvailable { .. })
                        && o.obligation().status() == ObligationStatus::Refuted
                        && o.finding().source_span().start() == site
                }),
            "{write}: {:?}",
            report.diagnostics()
        );
    }
}

const OWNERSHIP: &str = include_str!("../spec/cases/verify/node-relink-ownership.nera");

#[test]
fn n02_detached_owner_is_writable_and_the_sealed_remainder_survives_its_release() {
    frontend_checks::checked("node-relink-ownership.nera", OWNERSHIP, 43);
}

#[test]
fn n02_duplicate_insertion_and_post_fold_access_cannot_reuse_the_owner() {
    let sealed = "\n\n    unfold Chain(left,end,end,b);\n    unfold Chain(item,end,left,b);";
    let duplicate = OWNERSHIP.replace(
        sealed,
        &format!("\n    fold Chain(item,end,left,b);{sealed}"),
    );
    assert_ne!(duplicate, OWNERSHIP);
    rejected_at(
        &duplicate,
        "inductive action requires a matching preceding local fold or unfold",
    );

    let plain = without_assertions(OWNERSHIP);
    let seal_point = plain.find(sealed).unwrap();
    for (code, access) in [
        (
            "item.prev=a; item.next=b; left.next=x; right.prev=x;",
            "item.prev=a;",
        ),
        ("let forbidden=item.value;", "item.value"),
    ] {
        let prefix = "\n    ";
        let bad = plain.replace(sealed, &format!("{prefix}{code}{sealed}"));
        let site = seal_point + prefix.len() + code.find(access).unwrap();
        let output = frontend_checks::accepted("sealed-item.nera", &bad);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| {
                    matches!(o.obligation().kind(), K::PermissionAvailable { .. })
                        && o.obligation().status() == ObligationStatus::Refuted
                        && o.finding().source_span().start() == site
                }),
            "{code}: {:?}",
            report.diagnostics()
        );
    }
}

#[test]
fn n02_removal_cannot_substitute_an_owned_node_from_another_segment() {
    // Both nodes have the same predecessor and successor values and both
    // owners are available in this window. Only item belongs to the old pair's
    // checked decomposition. Redesignating the writes cannot detach other.
    let bad = OWNERSHIP.replace(
        "    item.prev=end; item.next=end;\n    fold Chain(right,end,left,b);",
        "    other.prev=end; other.next=end;\n    fold Chain(right,end,left,b);",
    );
    assert_ne!(bad, OWNERSHIP);
    fails_at_fold(&bad, "fold Chain(right,end,left,b)");
}

#[test]
fn n02_unproved_member_cut_cannot_supply_a_removal_window() {
    use nera::{InductivePredicateActionKind as Kind, VirPredicateActionKind as Action};
    let output = frontend_checks::accepted("node-window.nera", WINDOW);
    let original = output.vir().unwrap().as_unit();
    let mut bad = original.clone();
    let id = bad
        .specs
        .predicate_actions_mut()
        .iter_mut()
        .find_map(|action| {
            let Action::Inductive(r) = &mut action.kind else {
                return None;
            };
            let Kind::Split { steps, .. } = &mut r.kind else {
                return None;
            };
            *steps += 1;
            Some(action.id)
        })
        .unwrap();
    assert_eq!(bad.runtime, original.runtime);
    let bad = bad
        .into_validated()
        .expect("typed cut request, but not a membership proof");
    let report = nera::verify_program(&bad.resolve().unwrap(), Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(|o| {
                o.obligation().kind() == K::PredicateActionValid { action: id }
                    && !o.obligation().is_proven()
            }),
        "{:?}",
        report.diagnostics()
    );
}

fn fails_at_fold(source: &str, marker: &str) {
    let text = without_assertions(source);
    let pos = text.rfind(&format!("\n    {marker}")).unwrap() + 5;
    let output = frontend_checks::accepted("invalid-replacement.nera", &text);
    let report = nera::verify_program(
        &output.vir().unwrap().resolve().unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(
                |o| matches!(o.obligation().kind(), K::PredicateActionValid { .. })
                    && !o.obligation().is_proven()
                    && o.finding().source_span().start() == pos
            ),
        "{text}: {:?}",
        report.diagnostics()
    );
}

#[test]
fn replacement_requires_each_actual_edge_and_both_detachment_stores_without_assertions() {
    for (old, new) in [
        ("item.prev=a;", ""),
        ("item.next=b;", ""),
        ("left.next=x;", ""),
        ("right.prev=x;", ""),
        ("left.next=x;", "left.next=b;"),
        ("right.prev=x;", "right.prev=a;"),
        ("item.prev=a;", "item.prev=b;"),
        ("item.next=b;", "item.next=x;"),
    ] {
        fails_at_fold(&REPLACE.replace(old, new), "fold Chain(right,end,item,b)");
    }
    for (old, new) in [
        ("left.next=b; right.prev=a;", "right.prev=a;"),
        ("left.next=b; right.prev=a;", "left.next=b;"),
        (
            "item.prev=end; item.next=end;\n    assert item.prev",
            "item.next=end;\n    assert item.prev",
        ),
        (
            "item.prev=end; item.next=end;\n    assert item.prev",
            "item.prev=end; item.next=b;\n    assert item.prev",
        ),
        (
            "item.prev=end; item.next=end;\n    assert item.prev",
            "item.prev=a; item.next=end;\n    assert item.prev",
        ),
    ] {
        let bad = REPLACE.replace(old, new);
        assert_ne!(bad, REPLACE);
        fails_at_fold(&bad, "fold Chain(right,end,left,b)");
    }
}

#[test]
fn receipt_cannot_finish_a_live_detached_owner_or_be_reused_as_a_step() {
    fails_at_fold(
        &REPLACE.replace("    free(item);", ""),
        "finish Chain(item,end,left,b)",
    );
    let stale = REPLACE.replace(
        "    let value=item.value;",
        "    fold Chain(item,end,left,b);\n    let value=item.value;",
    );
    rejected_at(
        &stale,
        "inductive action requires a matching preceding local fold or unfold",
    );
}

#[test]
fn replacement_rejects_foreign_writes_even_if_they_restore_the_frame() {
    for extra in [
        "pre.value=9; pre.value=7;",
        "left.value=10;",
        "item.prev=end;",
    ] {
        fails_at_fold(
            &FRAME.replace("item.prev=a;", &format!("{extra} item.prev=a;")),
            "fold Chain(right,end,item,q)",
        );
    }
}

#[test]
fn replacement_does_not_relax_frozen_endpoints_or_reuse_an_opening() {
    for bad in [
        REPLACE.replace(
            "fold Chain(right,end,item,b);",
            "fold Chain(right,end,item,a);",
        ),
        REPLACE.replace(
            "fold Chain(right,end,item,b);",
            "fold Chain(right,x,item,b);",
        ),
        REPLACE.replace(
            "finish Chain(right,end,left,b);",
            "finish Chain(right,end,item,b);",
        ),
    ] {
        rejected_at(&bad, "inductive holder declaration or arguments changed");
    }
}

#[test]
fn incomplete_link_replay_keeps_the_generic_report_and_all_missing_facts() {
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
    let mut config = nera::CfgAnalysisConfig::default();
    // The producer exit checks now require six refinement rounds.
    config.summary_limits.max_iterations = 5;
    let report = nera::verify_program(&resolved, config).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().link_requirements.is_empty())
    );
    let obligations: Vec<_> = report
        .functions()
        .values()
        .flat_map(|f| f.cfg().obligations())
        .collect();
    // R1 counted the complete preview, not just runtime CFG obligations.
    let spec_count: usize = report
        .functions()
        .values()
        .map(|f| f.postconditions().len() + f.proofs().len())
        .sum();
    assert_eq!(obligations.len() + spec_count, 2795);
    assert_eq!(
        obligations
            .iter()
            .filter(|o| !o.obligation().is_proven())
            .count(),
        13
    );
    assert!(obligations.iter().all(|o| !matches!(
        o.obligation().kind(),
        K::AggregateAbiPayloadValid { .. }
    ) || o.obligation().is_proven()));
    for (name, count) in [
        ("app::main", 1),
        ("nodes::insert", 2),
        ("nodes::remove", 6),
        ("nodes::release", 2),
        ("nodes::destroy", 2),
    ] {
        let f = unit
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap();
        let unknown = report.functions()[&f.id]
            .cfg()
            .obligations()
            .iter()
            .filter(|o| {
                matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && o.obligation().status() == ObligationStatus::Unknown
            })
            .count();
        assert_eq!(unknown, count, "{name}");
    }
}

#[test]
fn forwarded_replacements_prove_the_actual_edges_and_cleanup_in_every_body() {
    use nera::verifier::summary::{CallSummaryOutcome, LinkTarget, SummaryState};
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let functions = resolved.runtime().functions;
    let verified =
        |name: &str| &report.functions()[&functions.iter().find(|f| f.name == name).unwrap().id];
    assert_eq!(functions.len(), 13);
    let mut count = 0;
    for f in report.functions().values() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        count += f.cfg().obligations().len() + f.postconditions().len() + f.proofs().len();
        assert!(!f.cfg().obligations().iter().any(|o| matches!(
            o.obligation().kind(),
            K::OwnershipConserved {
                allocation: nera::AbstractAllocationId::AbiCallPayload { .. }
            }
        )));
        for c in &f.summary().call_uses {
            assert_eq!(c.outcome, CallSummaryOutcome::Applied);
            let callee = verified(&c.symbol).summary();
            assert!(!c.observation.worlds.is_empty());
            for world in &c.observation.worlds {
                assert_eq!(world.entry_links, callee.link_requirements);
                for link in world.entry_links.iter().chain(&world.exit_links) {
                    assert!(world.resources.iter().any(|r| r.formal == link.source));
                    if let LinkTarget::Base(target) = &link.target {
                        assert!(world.resources.iter().any(|r| &r.formal == target));
                    }
                }
            }
        }
    }
    assert_eq!(count, 2783);
    for (name, n) in [
        ("nodes::single", 2),
        ("nodes::adjacent", 4),
        ("nodes::insert", 6),
        ("nodes::remove", 10),
        ("app::main", 1),
        ("nodes::release", 2),
        ("nodes::destroy", 2),
    ] {
        let f = verified(name);
        assert_eq!(
            f.cfg()
                .obligations()
                .iter()
                .filter(|o| matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && o.obligation().is_proven())
                .count(),
            n
        );
    }
    let main = verified("app::main").summary();
    assert!(main.link_requirements.is_empty());
    let world = |symbol: &str| {
        &main
            .call_uses
            .iter()
            .find(|c| c.symbol == symbol)
            .unwrap()
            .observation
            .worlds[0]
    };
    let detach = world("forward::detach");
    assert_eq!(detach.entry_links.len(), 6);
    assert_eq!(detach.exit_links.len(), 6);
    for (links, n) in [(&detach.entry_links, 4), (&detach.exit_links, 2)] {
        assert_eq!(
            links
                .iter()
                .filter(|l| matches!(l.target, LinkTarget::Base(_)))
                .count(),
            n
        );
    }
    assert_eq!(world("forward::drop_item").entry_links.len(), 2);
    assert_eq!(world("forward::drop_pair").entry_links.len(), 4);
}

#[test]
fn n03_client_receives_the_actual_owned_nodes_and_links_at_public_boundaries() {
    use nera::verifier::summary::{
        CallSummaryOutcome::Applied, Knowledge, LinkTarget, ResourceName,
    };
    use std::collections::BTreeSet;

    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let main = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "app::main")
        .unwrap();
    let calls = &report.functions()[&main.id].summary().call_uses;
    assert_eq!(calls.len(), 6);
    let world = |symbol: &str| {
        let call = calls.iter().find(|c| c.symbol == symbol).unwrap();
        assert_eq!(call.outcome, Applied);
        assert_eq!(call.observation.worlds.len(), 1);
        &call.observation.worlds[0]
    };
    let instantiate = |w: &nera::verifier::summary::audit::WorldInstantiation, r: &ResourceName| {
        let mut choices = w.resources.iter().filter(|e| &e.formal == r);
        let e = choices.next().expect("mapped node");
        assert!(choices.next().is_none());
        assert_eq!((e.base, e.size), (0, 24));
        assert!(matches!(
            e.allocation,
            nera::AbstractAllocationId::SummaryInstance { .. }
        ));
        e.allocation
    };
    let links = |w: &nera::verifier::summary::audit::WorldInstantiation, entry: bool| {
        let relations = if entry { &w.entry_links } else { &w.exit_links };
        let edges = relations
            .iter()
            .map(|edge| {
                assert_eq!(edge.range.end() - edge.range.start(), 8);
                assert!(matches!(
                    unit.as_unit().memory.kind(edge.access.ty),
                    Some(nera::VirMemoryTypeKind::Pointer {
                        kind: nera::VirPointerKind::Raw,
                        ..
                    })
                ));
                let from = instantiate(w, &edge.source);
                let target = match &edge.target {
                    LinkTarget::Null => None,
                    LinkTarget::Base(base) => Some(instantiate(w, base)),
                };
                (from, edge.range.start(), target)
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(edges.len(), relations.len());
        edges
    };

    // Byte offsets in the fixture's Node layout: value, prev, next.
    const PREV: u64 = 8;
    const NEXT: u64 = 16;
    let pair = links(world("forward::make_pair"), false);
    let (left, _, Some(right)) = pair
        .iter()
        .copied()
        .find(|(_, field, target)| *field == NEXT && target.is_some())
        .unwrap()
    else {
        panic!("adjacent constructor must link its actual owners")
    };
    let single = links(world("forward::make_item"), false);
    let item = single.first().unwrap().0;
    assert_eq!(BTreeSet::from([left, right, item]).len(), 3);
    assert_eq!(
        pair,
        BTreeSet::from([
            (left, PREV, None),
            (left, NEXT, Some(right)),
            (right, PREV, Some(left)),
            (right, NEXT, None)
        ])
    );
    assert_eq!(
        single,
        BTreeSet::from([(item, PREV, None), (item, NEXT, None)])
    );
    let triple = BTreeSet::from([
        (left, PREV, None),
        (left, NEXT, Some(item)),
        (item, PREV, Some(left)),
        (item, NEXT, Some(right)),
        (right, PREV, Some(item)),
        (right, NEXT, None),
    ]);
    let rest = pair.union(&single).copied().collect();
    // The insert body now checks the unchanged outer ends itself. Its
    // exported links include both frame facts as well as the four writes.
    assert_eq!(links(world("forward::attach"), true), rest);
    assert_eq!(links(world("forward::attach"), false), triple);
    assert_eq!(links(world("forward::detach"), true), triple);
    assert_eq!(links(world("forward::detach"), false), rest);
    for (symbol, entry, freed) in [
        ("forward::drop_item", single, BTreeSet::from([item])),
        ("forward::drop_pair", pair, BTreeSet::from([left, right])),
    ] {
        let w = world(symbol);
        assert_eq!(links(w, true), entry);
        assert!(links(w, false).is_empty());
        let Knowledge::Known(resources) = &w.effects.may_free else {
            panic!("unproved effect")
        };
        assert_eq!(
            resources
                .iter()
                .map(|r| instantiate(w, r))
                .collect::<BTreeSet<_>>(),
            freed
        );
    }
}

#[test]
fn n03_public_declaration_does_not_authorize_an_unproved_return() {
    use nera::verifier::summary::{CallSummaryOutcome, SummaryState};
    let forward = fixture::FORWARD.replace(
        "->Removed { return remove(chain); }",
        "->Removed\nensures false;\n{ return remove(chain); }",
    );
    assert_ne!(forward, fixture::FORWARD);
    let session = fixture::session_with_forward(NODES, &forward, APP);
    let analysis = session.analyze("app").unwrap();
    let output = analysis.frontend();
    let resolved = output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()))
        .resolve()
        .unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    let verified = |name: &str| {
        &report.functions()[&resolved
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id]
    };
    let detach = verified("forward::detach");
    assert_ne!(detach.summary().state, SummaryState::Closed);
    assert!(
        detach
            .postconditions()
            .iter()
            .any(|p| p.check().status == ObligationStatus::Refuted)
    );
    let main = verified("app::main");
    let at = APP.find("detach(chain)").unwrap();
    assert!(main.cfg().obligations().iter().any(|o| {
        matches!(o.obligation().kind(), K::CallContractAvailable { .. })
            && !o.obligation().is_proven()
            && o.finding().source_span().start() == at
    }));
    assert!(
        main.summary()
            .call_uses
            .iter()
            .all(|c| c.symbol != "forward::detach" || c.outcome != CallSummaryOutcome::Applied)
    );
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn n03_returning_owners_without_restoring_the_public_structure_is_not_enough() {
    // Keep exactly the same public signatures, bodies of the forwarders,
    // and return owners, but leave the remainder pointing back to item.
    let bad = NODES.replace(
        "left.next=&raw mut *right; right.prev=&raw mut *left;\n    item.prev",
        "left.next=&raw mut *right;\n    item.prev",
    );
    assert_ne!(bad, NODES);
    let checked = |nodes: &str| {
        let unit = fixture::modules(nodes);
        nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap()
    };
    let rejected = checked(&bad);
    assert!(!rejected.is_memory_checked_core0());
    let unit = fixture::modules(&bad);
    let destroy = unit
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == "nodes::destroy")
        .unwrap();
    let site = bad.rfind("assert right.prev == &raw mut *left").unwrap();
    assert!(
        rejected.functions()[&destroy.id]
            .cfg()
            .obligations()
            .iter()
            .any(|o| {
                matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && !o.obligation().is_proven()
                    && o.finding().source_span().start() == site
            })
    );
    // Transport-only negative control: the same broken return is memory
    // safe without the structural checks. That is not a structure proof.
    assert!(checked(&without_assertions(&bad)).is_memory_checked_core0());
}

#[test]
fn inferred_links_cannot_repair_an_incorrect_producer_or_a_still_linked_owner() {
    for (old, new) in [
        ("item.prev=&raw mut *left;", "item.prev=null<Node>();"),
        ("item.next=&raw mut *right;", "item.next=null<Node>();"),
        ("left.next=&raw mut *item;", ""),
        ("right.prev=&raw mut *item;", ""),
        (
            "left.next=&raw mut *right; right.prev=&raw mut *left;\n    item.prev",
            "right.prev=&raw mut *left;\n    item.prev",
        ),
        (
            "item.prev=null<Node>(); item.next=null<Node>();",
            "item.prev=null<Node>();",
        ),
    ] {
        let bad = NODES.replace(old, new);
        assert_ne!(bad, NODES);
        let unit = fixture::modules(&bad);
        let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        assert!(!report.is_memory_checked_core0(), "{old}");
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && !o.obligation().is_proven())
        );
    }
}

#[test]
fn fresh_link_guarantees_follow_their_own_world_not_a_favorable_return() {
    use nera::verifier::summary::{LinkTarget, ResourceName};
    let source = r#"struct Cell { other:ptr<Cell>, value:u64, }
fn main()->u64 {return check_link(true);}
fn check_link(flag:bool)->u64 {
    let c=make(flag);
    if flag { assert c.other == &raw mut *c; } else { assert c.other == null<Cell>(); }
    let answer=c.value; free(c); return answer;
}
fn make(flag:bool)->Own<Cell> {
    let c=alloc<Cell>(1); c.value=42;
    if flag { c.other=&raw mut *c; return c; }
    c.other=null<Cell>(); return c;
}"#;
    frontend_checks::checked("fresh.nera", source, 42);
    let out = frontend_checks::accepted("fresh.nera", source);
    let resolved = out.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let caller = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "check_link")
        .unwrap();
    let worlds = &report.functions()[&caller.id].summary().call_uses[0]
        .observation
        .worlds;
    assert_eq!(worlds.len(), 2);
    assert_ne!(worlds[0].guard, worlds[1].guard);
    assert_ne!(
        worlds[0].resources[0].allocation,
        worlds[1].resources[0].allocation
    );
    assert!(worlds.iter().any(|w| matches!(
        w.exit_links[0].target,
        LinkTarget::Base(ResourceName::Fresh(_))
    )));
    assert!(
        worlds
            .iter()
            .any(|w| w.exit_links[0].target == LinkTarget::Null)
    );
    for wrong in [
        "assert c.other == &raw mut *c;",
        "assert c.other == null<Cell>();",
    ] {
        let bad = source.replace(
            "if flag { assert c.other == &raw mut *c; } else { assert c.other == null<Cell>(); }",
            wrong,
        );
        let out = frontend_checks::accepted("wrong-world.nera", &bad);
        let report =
            nera::verify_program(&out.vir().unwrap().resolve().unwrap(), Default::default())
                .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| f.cfg().obligations())
                .any(|o| matches!(o.obligation().kind(), K::CheckTrue { .. })
                    && !o.obligation().is_proven())
        );
    }
}

#[test]
fn requirements_are_relative_to_each_call_and_cannot_be_selected_from_one_good_use() {
    let source = include_str!("../spec/cases/verify/owner-links.nera");
    frontend_checks::checked("owner-links.nera", source, 42);
    let output = frontend_checks::accepted("owner-links.nera", source);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let main = &report.functions()[&resolved.runtime().entry];
    let [one, two] = main.summary().call_uses.as_slice() else {
        panic!()
    };
    let first = &one.observation.worlds[0];
    let second = &two.observation.worlds[0];
    assert_eq!(first.entry_links.len(), 2);
    assert_eq!(first.entry_links, second.entry_links);
    assert!(first.resources.iter().all(|a| {
        second
            .resources
            .iter()
            .all(|b| a.allocation != b.allocation)
    }));
    for (old, new) in [
        ("c.peer=&raw mut *d;", "c.peer=null<Record>();"),
        ("a.peer=&raw mut *b;", "a.peer=&raw mut *a;"),
        ("d.peer=null<Record>();", "d.peer=&raw mut *c;"),
        (
            "let second=consume(d,c);",
            "c.peer=null<Record>(); let second=consume(d,c);",
        ),
    ] {
        let bad = source.replace(old, new);
        let output = frontend_checks::accepted("links.nera", &bad);
        let report = nera::verify_program(
            &output.vir().unwrap().resolve().unwrap(),
            Default::default(),
        )
        .unwrap();
        assert!(!report.is_memory_checked_core0());
        assert!(
            report
                .functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
    }
    for i in 0..3 {
        let mut cfg = nera::CfgAnalysisConfig::default();
        match i {
            0 => cfg.summary_limits.max_iterations = 0,
            1 => cfg.summary_limits.max_body_analyses = 1,
            _ => cfg.max_summary_evidence = 1,
        }
        let insufficient = nera::verify_program(&resolved, cfg).unwrap();
        assert!(!insufficient.is_memory_checked_core0());
        assert!(
            insufficient
                .functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
    }
}

#[test]
fn link_replay_rejects_changed_inputs_world_targets_and_evidence() {
    use nera::verifier::{
        relation::audit::RelationReplayCache,
        summary::{Knowledge, LinkTarget, audit::SummaryAudit},
    };
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let audit = SummaryAudit::from_report(&report);
    let replay = RelationReplayCache::new(&resolved, Default::default()).unwrap();
    assert!(replay.accepts_summary_audit(&audit));
    let id = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "forward::detach")
        .unwrap()
        .id;
    for change in 0..8 {
        let mut bad = audit.clone();
        let s = &mut bad
            .functions
            .iter_mut()
            .find(|f| f.function == id)
            .unwrap()
            .summary;
        let Knowledge::Known(returns) = &mut s.normal_returns else {
            panic!()
        };
        let world = &mut returns[0].worlds[0];
        match change {
            0 => s.link_requirements.clear(),
            1 => s.link_requirements[0].access = nera::VirMemoryAccess::core_u64(),
            2 => {
                world
                    .links
                    .iter_mut()
                    .find(|l| matches!(l.target, LinkTarget::Base(_)))
                    .unwrap()
                    .target = LinkTarget::Null
            }
            3 => world.links.clear(),
            4 => s.call_uses[0].observation.worlds[0].entry_links.clear(),
            5 => s.call_uses[0].observation.worlds[0].exit_links.clear(),
            6 => s.version -= 1,
            _ => {
                // Keep every formal name and link, but bind two different
                // caller owners to each other's slot at the forwarding edge.
                let bindings = &mut s.call_uses[0].observation.worlds[0].resources;
                assert_ne!(bindings[0].allocation, bindings[1].allocation);
                let (first, rest) = bindings.split_at_mut(1);
                std::mem::swap(&mut first[0].allocation, &mut rest[0].allocation);
            }
        }
        if !matches!(change, 4 | 5 | 7) {
            assert!(
                s.validate_structure(&resolved, id, Default::default())
                    .is_err()
            );
        }
        assert!(!replay.accepts_summary_audit(&bad), "mutation {change}");
    }
    let changed =
        fixture::modules(&NODES.replace("item.prev=&raw mut *left;", "item.prev=&raw mut *item;"));
    assert!(
        !RelationReplayCache::new(&changed.resolve().unwrap(), Default::default())
            .unwrap()
            .accepts_summary_audit(&audit)
    );
    assert!(replay.accepts_summary_audit(&audit));
}

#[test]
fn raw_writes_preserve_aggregate_owner_transport_without_link_assertions() {
    let unit = fixture::modules(&without_assertions(NODES));
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let main = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "app::main")
        .unwrap();
    let checks = report.functions()[&main.id]
        .cfg()
        .obligations()
        .iter()
        .filter(|o| {
            let span = o.finding().source_span();
            matches!(o.obligation().kind(), K::AggregateAbiPayloadValid { .. })
                && &APP[span.start()..span.end()] == "detach(chain)"
        })
        .collect::<Vec<_>>();
    assert_eq!(checks.len(), 3);
    assert!(checks.iter().all(|o| o.obligation().is_proven()));
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn a_real_owner_cannot_be_relabelled_as_raw_slot_evidence() {
    use nera::verifier::summary::{Knowledge, SummaryMovePath, SummaryValidationError};
    let unit = fixture::modules(&without_assertions(NODES));
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let insert = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "nodes::insert")
        .unwrap();
    let mut summary = report.functions()[&insert.id].summary().clone();
    let Knowledge::Known(alternatives) = &summary.normal_returns else {
        panic!("closed insert")
    };
    let raw = alternatives[0].worlds[0]
        .resources
        .iter()
        .flat_map(|r| &r.payloads)
        .find(|p| {
            matches!(
                unit.as_unit().memory.kind(p.access.ty),
                Some(nera::VirMemoryTypeKind::Pointer {
                    kind: nera::VirPointerKind::Raw,
                    ..
                })
            )
        })
        .unwrap();
    assert_eq!(raw.state, SummaryMovePath::Moved);
    let owner = summary
        .input_resources
        .iter_mut()
        .flat_map(|r| &mut r.payloads)
        .find(|p| matches!(p.state, SummaryMovePath::Available { .. }))
        .unwrap();
    owner.access = raw.access;
    assert_eq!(
        summary.validate_structure(&resolved, insert.id, Default::default()),
        Err(SummaryValidationError::Path)
    );
}

#[test]
fn n03_neither_client_nor_forwarder_can_inspect_the_private_representation() {
    let app = APP.replace("let parts=", "let hidden=chain.item; let parts=");
    let forward = fixture::FORWARD.replace(
        "{ return remove(chain); }",
        "{ let hidden=chain.item; return remove(chain); }",
    );
    assert_ne!(forward, fixture::FORWARD);
    assert_ne!(app, APP);
    for (forward, app) in [(fixture::FORWARD, app.as_str()), (forward.as_str(), APP)] {
        let analysis = fixture::session_with_forward(NODES, forward, app)
            .analyze("app")
            .unwrap();
        let output = analysis.frontend();
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message().contains("opaque representation")),
            "{:?}",
            output.issues()
        );
    }
}

#[test]
fn client_cannot_reuse_the_inserted_owner() {
    let app = APP.replace("let parts=", "let twice=drop_item(item); let parts=");
    let analysis = fixture::session(NODES, &app).analyze("app").unwrap();
    let unit = analysis.frontend().vir().unwrap();
    let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    let offset = app.find("drop_item(item)").unwrap() + "drop_item(".len();
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(|o| {
                matches!(o.obligation().kind(), K::PermissionAvailable { .. })
                    && !o.obligation().is_proven()
                    && o.finding().source_span().start() == offset
            })
    );
}

fn transport_only() -> String {
    without_assertions(NODES)
        .lines()
        .filter(|l| !l.contains("=&raw") && !l.contains("item.prev=null"))
        .collect::<Vec<_>>()
        .join("\n")
}

#[test]
fn pure_owner_transport_control() {
    // Keep constructors, moves, return shapes, forwarding and cleanup. This
    // control checks transport only: there is deliberately no linked chain.
    let unit = fixture::modules(&transport_only());
    let report = nera::verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report
            .diagnostics()
            .iter()
            .map(|d| d.message())
            .collect::<Vec<_>>()
    );
}

// Both reductions inspect the same applied call boundary, not a later join.
fn call_boundary<'a>(
    function: &nera::VirFunction,
    verified: &'a nera::FunctionVerification,
    symbol: &str,
) -> (&'a nera::ResourceState, &'a nera::ResourceState) {
    let block = function
        .blocks
        .iter()
        .find(|b| b.id == function.entry)
        .unwrap();
    let states = &verified.cfg().blocks()[&block.id];
    let index = block.instructions.iter().position(|instruction| {
        matches!(&instruction.instruction, nera::VirInstruction::Call { target, .. } if target.symbol == symbol)
    }).unwrap();
    let (earlier, later) = states.instruction_states().unwrap().split_at(index);
    (
        earlier
            .last()
            .unwrap_or_else(|| states.entry_state().unwrap()),
        &later[0],
    )
}

#[test]
fn raw_link_writes_preserve_empty_paths_in_the_applied_attach_world() {
    use nera::verifier::summary::CallSummaryOutcome::Applied;
    use nera::{AbstractAllocationId, MovePathState, VirMemoryTypeKind, VirPointerKind};
    for source in [
        NODES.to_owned(),
        without_assertions(NODES),
        transport_only(),
    ] {
        let unit = fixture::modules(&source);
        let resolved = unit.resolve().unwrap();
        let report = nera::verify_program(&resolved, Default::default()).unwrap();
        let main = resolved
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "app::main")
            .unwrap();
        let verified = &report.functions()[&main.id];
        let calls = &verified.summary().call_uses;
        let outcome = |symbol: &str| calls.iter().find(|c| c.symbol == symbol).unwrap().outcome;
        assert_eq!(outcome("forward::attach"), Applied);
        assert_eq!(outcome("forward::detach"), Applied);
        let (before_attach, after_attach) = call_boundary(main, verified, "forward::attach");
        let (before_detach, after_detach) = call_boundary(main, verified, "forward::detach");
        let slots = |state: &nera::ResourceState| {
            let mut nodes = std::collections::BTreeMap::new();
            for (&id, allocation) in state.allocations() {
                if !matches!(id, AbstractAllocationId::SummaryInstance { .. }) {
                    continue;
                }
                let object = allocation.object_state();
                assert!(object.is_precise());
                assert_eq!(object.resource_payloads().len(), 2);
                let mut keys = Vec::new();
                for (key, path) in object.resource_payloads() {
                    assert!(matches!(
                        unit.as_unit().memory.kind(key.access().ty),
                        Some(VirMemoryTypeKind::Pointer {
                            kind: VirPointerKind::Raw,
                            ..
                        })
                    ));
                    assert_eq!(path, &MovePathState::Moved);
                    keys.push(*key);
                }
                nodes.insert(id, keys);
            }
            nodes
        };
        let before = slots(before_attach);
        let after = slots(after_attach);
        assert_eq!(before.len(), 3);
        assert_eq!(before, after);
        assert_eq!(slots(before_detach), after);
        assert_eq!(slots(after_detach), after);
        // Success must reuse the real owners, not invent opaque ABI results.
        assert!(
            !after_detach
                .allocations()
                .keys()
                .any(|id| matches!(id, AbstractAllocationId::AbiCallPayload { .. }))
        );
        for &id in before.keys() {
            assert!(verified.cfg().obligations().iter().any(|o| {
                matches!(o.obligation().kind(), K::OwnershipConserved { allocation } if allocation == id)
                    && o.obligation().is_proven()
            }));
        }
    }
}

// R9 reduction of F: the post-state must be exported, not guessed at the caller.
#[test]
fn a_single_raw_null_store_across_an_owner_call_exports_an_empty_slot() {
    use nera::verifier::summary::{CallSummaryOutcome::Applied, Knowledge, SummaryMovePath};
    use nera::{MovePathState, VirMemoryTypeKind, VirPointerKind};

    let source = "struct Record { value:u64, link:ptr<u64>, }
        struct Boxed { record:Own<Record>, }
        fn main()->u64 {
            let p=alloc<Record>(1);
            p.value=42; p.link=null<u64>();
            let q=reset(p);
            return consume(Boxed { record:q, });
        }
        fn reset(p:Own<Record>)->Own<Record> { p.link=null<u64>(); return p; }
        fn consume(b:Boxed)->u64 {
            let p=b.record; let n=p.value; free(p); return n;
        }";
    let no_store = source.replace("p.link=null<u64>(); return p;", "return p;");
    assert_ne!(source, no_store);
    frontend_checks::checked("unchanged.nera", &no_store, 42);
    frontend_checks::checked(
        "scalar.nera",
        &no_store.replace("return p;", "p.value=42; return p;"),
        42,
    );
    frontend_checks::checked(
        "local.nera",
        &no_store.replace("reset(p);", "reset(p); q.link=null<u64>();"),
        42,
    );

    let output = frontend_checks::accepted("raw-reset.nera", source);
    let unit = output.vir().unwrap();
    let resolved = unit.resolve().unwrap();
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(report.is_memory_checked_core0());
    let reset = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "reset")
        .unwrap();
    let summary = report.functions()[&reset.id].summary();
    assert!(summary.input_resources[0].payloads.is_empty());
    let Knowledge::Known(returns) = &summary.normal_returns else {
        panic!("missing reset return")
    };
    let post = &returns[0].worlds[0].resources[0];
    assert_eq!(post.payloads.len(), 1);
    let slot = &post.payloads[0];
    assert_eq!(slot.offset, 8);
    assert_eq!(slot.state, SummaryMovePath::Moved);
    let mut old = summary.clone();
    old.version = 171;
    old.verifier_profile = "nera-resource-summary-v171".into();
    assert_eq!(
        old.validate_structure(&resolved, reset.id, Default::default()),
        Err(nera::verifier::summary::SummaryValidationError::Version)
    );
    let mut forged = summary.clone();
    let Knowledge::Known(worlds) = &mut forged.normal_returns else {
        unreachable!()
    };
    worlds[0].worlds[0].resources[0].payloads.clear();
    assert!(
        forged
            .validate_structure(&resolved, reset.id, Default::default())
            .is_err()
    );
    let main = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "main")
        .unwrap();
    let verified = &report.functions()[&main.id];
    let calls = &verified.summary().call_uses;
    let outcome = |symbol: &str| calls.iter().find(|c| c.symbol == symbol).unwrap().outcome;
    assert_eq!(outcome("reset"), Applied);
    assert_eq!(outcome("consume"), Applied);
    let (before_reset, after_reset) = call_boundary(main, verified, "reset");
    let raw_slots = |state: &nera::ResourceState| {
        let mut slots = std::collections::BTreeMap::new();
        for (&id, allocation) in state.allocations() {
            for (&key, path) in allocation.object_state().resource_payloads() {
                if matches!(
                    unit.as_unit().memory.kind(key.access().ty),
                    Some(VirMemoryTypeKind::Pointer {
                        kind: VirPointerKind::Raw,
                        ..
                    })
                ) {
                    slots.insert((id, key), path.clone());
                }
            }
        }
        slots
    };
    let before = raw_slots(before_reset);
    let after = raw_slots(after_reset);
    assert_eq!(before.len(), 1);
    assert!(before.keys().eq(after.keys()));
    assert_eq!(before.values().next(), Some(&MovePathState::Moved));
    assert_eq!(before, after);
    assert_eq!(after.keys().next().unwrap().1.access(), slot.access);
    assert!(verified.cfg().obligations().iter().any(|o| {
        matches!(o.obligation().kind(), K::AggregateAbiPayloadValid { .. })
            && o.obligation().is_proven()
    }));
}

#[test]
fn unchanged_inductive_owner_can_be_forwarded_to_a_checked_leaf() {
    let leaf = include_str!("../spec/cases/verify/inductive-call.nera");
    frontend_checks::checked("leaf.nera", leaf, 42);
    let target = leaf.replace("node=wrap(node,end,n);", "node=relay(node,end,n);")
        + r#"
fn relay(tail:Own<Node>,end:ptr<Node>,limit:u64)->Own<Node>
requires Chain(tail,end,limit); ensures Chain(result,end,limit);
{ let out=wrap(tail,end,limit); return out; }"#;
    frontend_checks::checked("relay.nera", &target, 42);
}
