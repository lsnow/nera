//! R1 capability probes, not acceptance of symbolic container operations.
#[path = "support/node_relink.rs"]
mod fixture;
#[path = "support/frontend_checks.rs"]
mod frontend_checks;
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
fn removing_a_node_does_not_yet_refold_a_changed_predecessor() {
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
    rejected_at(&target, "inductive holder declaration or arguments changed");
}

#[test]
fn inserting_into_an_open_pair_requires_replacing_its_old_tail() {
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
    rejected_at(&target, "inductive holder declaration or arguments changed");
}

#[test]
fn forwarded_opaque_owners_execute_but_link_facts_are_not_exported() {
    let unit = fixture::modules(NODES);
    let resolved = unit.resolve().unwrap();
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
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
    assert_eq!(obligations.len() + spec_count, 2235);
    assert_eq!(
        obligations
            .iter()
            .filter(|o| !o.obligation().is_proven())
            .count(),
        11
    );
    assert_eq!(
        obligations
            .iter()
            .filter(|o| o.obligation().status() == ObligationStatus::Unknown
                && o.obligation().failure() == Some(nera::ResourceFailure::PayloadNestedResources))
            .count(),
        3
    );
    for (name, count) in [
        ("nodes::remove", 4),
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
fn writes_without_assertions_still_lose_three_aggregate_payloads() {
    let unit = fixture::modules(&without_assertions(NODES));
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    let failures: Vec<_> = report
        .functions()
        .values()
        .flat_map(|f| f.cfg().obligations())
        .filter(|o| !o.obligation().is_proven())
        .collect();
    assert_eq!(failures.len(), 3);
    for o in failures {
        assert_eq!(
            o.obligation().failure(),
            Some(nera::ResourceFailure::PayloadNestedResources)
        );
        assert!(
            report
                .diagnostics()
                .iter()
                .any(|diagnostic| diagnostic.finding() == o.finding()
                    && diagnostic.message().contains("absence of nested resources"))
        );
        let span = o.finding().source_span();
        assert_eq!(&APP[span.start()..span.end()], "detach(chain)");
        assert_eq!(o.obligation().status(), ObligationStatus::Unknown);
        assert!(matches!(
            o.obligation().kind(),
            K::AggregateAbiPayloadValid { .. }
        ));
    }
    assert_eq!(
        nera::interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn client_cannot_inspect_opaque_links() {
    let app = APP.replace("let parts=", "let hidden=chain.item; let parts=");
    let analysis = fixture::session(NODES, &app).analyze("app").unwrap();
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

// R4 diagnostic baseline, not a requirement that future summaries lose facts.
#[test]
fn raw_link_writes_lose_move_path_precision_in_the_applied_attach_world() {
    use nera::verifier::summary::CallSummaryOutcome::{Applied, Preconditions};
    use nera::{AbstractAllocationId, MovePathState, VirMemoryTypeKind, VirPointerKind};
    for (source, writes) in [(without_assertions(NODES), true), (transport_only(), false)] {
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
        assert_eq!(
            outcome("forward::detach"),
            if writes { Preconditions } else { Applied }
        );
        let (before_attach, after_attach) = call_boundary(main, verified, "forward::attach");
        let (before_detach, _) = call_boundary(main, verified, "forward::detach");
        let slots = |state: &nera::ResourceState| {
            let mut nodes = std::collections::BTreeMap::new();
            for (&id, allocation) in state.allocations() {
                if !matches!(id, AbstractAllocationId::SummaryInstance { .. }) {
                    continue;
                }
                let object = allocation.object_state();
                assert!(object.is_precise());
                assert_eq!(object.resource_payloads().len(), 2);
                let mut unknown = Vec::new();
                for (key, path) in object.resource_payloads() {
                    assert!(matches!(
                        unit.as_unit().memory.kind(key.access().ty),
                        Some(VirMemoryTypeKind::Pointer {
                            kind: VirPointerKind::Raw,
                            ..
                        })
                    ));
                    match path {
                        MovePathState::Unknown => unknown.push(key.offset_bytes()),
                        MovePathState::Moved => {}
                        MovePathState::Available(_) => panic!("raw link gained authority"),
                    }
                }
                nodes.insert(id, unknown);
            }
            nodes
        };
        let before = slots(before_attach);
        let after = slots(after_attach);
        assert_eq!(before.len(), 3);
        assert!(before.values().all(Vec::is_empty));
        assert!(before.keys().eq(after.keys()));
        let mut counts = after.values().map(Vec::len).collect::<Vec<_>>();
        counts.sort();
        assert_eq!(counts, if writes { [1, 1, 2] } else { [0, 0, 0] });
        assert_eq!(slots(before_detach), after);
    }
}

// R9 reduction of F. Replace the negative probe with a checked case when
// typed post-state recovery is supported; raw slots must never gain authority.
#[test]
fn a_single_raw_null_store_across_an_owner_call_loses_payload_precision() {
    use nera::verifier::summary::CallSummaryOutcome::{Applied, Preconditions};
    use nera::{MovePathState, ResourceFailure, VirMemoryTypeKind, VirPointerKind};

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
    assert!(!report.is_memory_checked_core0());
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
    assert_eq!(outcome("consume"), Preconditions);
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
    assert_eq!(after.values().next(), Some(&MovePathState::Unknown));
    let failures = report
        .functions()
        .values()
        .flat_map(|f| f.cfg().obligations())
        .filter(|o| !o.obligation().is_proven())
        .collect::<Vec<_>>();
    assert_eq!(failures.len(), 1);
    let failure = failures[0];
    let span = failure.finding().source_span();
    assert_eq!(
        &source[span.start()..span.end()],
        "consume(Boxed { record:q, })"
    );
    assert!(matches!(
        failure.obligation().kind(),
        K::AggregateAbiPayloadValid { .. }
    ));
    assert_eq!(failure.obligation().status(), ObligationStatus::Unknown);
    assert_eq!(
        failure.obligation().failure(),
        Some(ResourceFailure::PayloadNestedResources)
    );
}

#[test]
fn unchanged_inductive_call_cannot_yet_be_forwarded() {
    let leaf = include_str!("../spec/cases/verify/inductive-call.nera");
    frontend_checks::checked("leaf.nera", leaf, 42);
    let target = leaf.replace("node=wrap(node,end,n);", "node=relay(node,end,n);")
        + r#"
fn relay(tail:Own<Node>,end:ptr<Node>,limit:u64)->Own<Node>
requires Chain(tail,end,limit); ensures Chain(result,end,limit);
{ let out=wrap(tail,end,limit); return out; }"#;
    rejected_at(&target, "unchanged-package leaf-call profile");
}
