#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use nera::backend::{X86_64_UNKNOWN_LINUX_GNU, X86_64SystemToolchain};
use nera::{
    ByteSpan, FrontendStatus, SourceFile, SpannedVirInstruction, SpannedVirTerminator,
    ValidatedVirUnit, VirBasicBlock, VirBlockId, VirBlockTarget, VirCallTarget, VirConstant,
    VirContractId, VirFunction, VirFunctionId, VirInstruction, VirIntegerPredicate, VirRegionId,
    VirRuntimeValue, VirSignature, VirTerminator, VirType, VirUnit, VirValue, VirValueId, analyze,
    interpret, verify_program,
};

#[path = "support/address_program.rs"]
mod address_program;
#[path = "support/enum_construction_program.rs"]
mod enum_construction_program;
#[path = "support/local_assert.rs"]
#[allow(dead_code)]
mod local_assert;
#[path = "support/local_storage_program.rs"]
mod local_storage_program;
#[path = "support/object_effect_program.rs"]
mod object_effect_program;
#[path = "../src/bin/fuzz_support/provenance_cases.rs"]
mod provenance_cases;
#[path = "support/resource_payload_program.rs"]
mod resource_payload_program;
#[path = "support/slice_program.rs"]
mod slice_program;
#[path = "support/spec_arena.rs"]
#[allow(dead_code)] // Shared mutation builder; this target uses the positive raw case.
mod spec_arena;
#[path = "support/spec_arithmetic.rs"]
mod spec_arithmetic;
#[path = "support/spec_exists.rs"]
mod spec_exists;

#[path = "support/arena_matrix.rs"]
mod arena_matrix;
#[path = "support/opaque_arena.rs"]
mod fixture;
#[path = "support/node_relink.rs"]
mod node_relink;

#[test]
fn node_relink_native_execution_is_distinct_from_resource_proof() {
    let output = analyze(&SourceFile::from_text(
        "node-relink.nera",
        node_relink::LOCAL,
    ));
    let local = output.vir().unwrap();
    assert_interpreter_matches_native("node-relink", local);
    assert_program_resource_ledger(local, 3, Some(321));

    // Execution and the verified-only ledger remain distinct checks. P4
    // establishes the consumer links before admitting this program here.
    let modules = node_relink::modules(node_relink::NODES);
    assert_interpreter_matches_native("node-relink-modules", &modules);
    // The client releases the original item (third allocation), then the
    // restored pair in its original left/right allocation order.
    assert_program_resource_ledger(&modules, 3, Some(312));
}

#[test]
fn module_cleanup_order_is_observable_even_when_owner_roles_and_sum_are_unchanged() {
    let swapped =
        node_relink::NODES.replace("free(left); free(right);", "free(right); free(left);");
    assert_ne!(swapped, node_relink::NODES);
    let original = node_relink::modules(node_relink::NODES);
    let changed = node_relink::modules(&swapped);
    assert_eq!(
        original.as_unit().runtime.abis,
        changed.as_unit().runtime.abis
    );
    for (program, expected, wrong) in [(&original, 312, 321), (&changed, 321, 312)] {
        let resolved = program.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        assert!(report.is_memory_checked_core0() && report.trust_report().entries().is_empty());
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(resolved.runtime())
            .unwrap();
        let assembly = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
        assert_eq!(run_resource_ledger(&assembly, 3, Some(expected)), 42);
        assert_eq!(run_resource_ledger(&assembly, 3, Some(wrong)), 124);
    }
}

#[test]
fn n01_node_window_erases_proof_actions_and_keeps_native_cleanup() {
    let name = "node-window.nera";
    let source = include_str!("../spec/cases/verify/node-window.nera");
    let output = analyze(&SourceFile::from_text(name, source));
    let window = output.vir().unwrap();
    assert_interpreter_matches_native("node-window", window);
    assert_program_resource_ledger(window, 7, Some(7654321));

    // First blank the actions, keeping every runtime assertion and write.
    let mut plain = source
        .lines()
        .map(|line| {
            if ["fold ", "unfold ", "finish "]
                .iter()
                .any(|prefix| line.trim_start().starts_with(prefix))
            {
                " ".repeat(line.len())
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(plain, source);
    let declarations_only = analyze(&SourceFile::from_text(name, &plain));
    let declarations_only = declarations_only.vir().unwrap();
    assert_eq!(
        declarations_only.as_unit().specs.helpers,
        window.as_unit().specs.helpers
    );
    assert!(
        declarations_only
            .as_unit()
            .specs
            .predicate_actions()
            .is_empty()
    );
    assert_eq!(
        declarations_only.as_unit().runtime,
        window.as_unit().runtime
    );

    // Then blank the declarations too, keeping runtime source offsets intact.
    let declarations = plain.find("predicate Span(").unwrap()..plain.find("fn main()").unwrap();
    plain.replace_range(declarations.clone(), &" ".repeat(declarations.len()));
    let plain = analyze(&SourceFile::from_text(name, plain));
    let plain = plain.vir().unwrap();
    let (with, without) = (window.as_unit(), plain.as_unit());
    assert_eq!(with.specs.helpers.len(), 2);
    assert_eq!(with.specs.predicate_actions().len(), 38);
    assert!(without.specs.helpers.is_empty() && without.specs.predicates().is_empty());
    assert!(without.specs.predicate_actions().is_empty());
    assert_eq!(with.memory, without.memory);
    assert_eq!(with.borrows, without.borrows);
    assert_eq!(with.runtime, without.runtime);
    let assembly = |unit: &ValidatedVirUnit| {
        let resolved = unit.resolve().unwrap();
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(resolved.runtime())
            .unwrap();
        X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap()
    };
    let expected = assembly(window);
    assert_eq!(expected, assembly(declarations_only));
    assert_eq!(expected, assembly(plain));
}

#[test]
fn n02_detached_node_has_its_original_native_allocation() {
    let source = include_str!("../spec/cases/verify/node-relink-ownership.nera");
    let output = analyze(&SourceFile::from_text("node-relink-ownership.nera", source));
    let unit = output.vir().unwrap();
    assert_interpreter_matches_native("node-relink-ownership", unit);
    // The third allocation is the input node. It must be released first,
    // not one of the remaining pair or the independent fourth allocation.
    assert_program_resource_ledger(unit, 4, Some(3421));
}

#[test]
fn n04_ended_node_loans_allow_detached_then_remaining_cleanup() {
    let source = include_str!("../spec/cases/verify/node-lifetime.nera");
    let output = analyze(&SourceFile::from_text("node-lifetime.nera", source));
    let unit = output.vir().unwrap();
    assert_interpreter_matches_native("node-lifetime", unit);
    assert_program_resource_ledger(unit, 3, Some(321));
}

#[test]
fn n05_native_replacements_check_cleanup_independently_of_return_value() {
    let replace = include_str!("../spec/cases/verify/node-relink-replace.nera");
    let frame = include_str!("../spec/cases/verify/node-relink-frame.nera");
    for (name, source, count, order) in [
        ("node-relink-replace", replace, 3, 321),
        ("node-relink-frame", frame, 5, 35214),
    ] {
        let output = analyze(&SourceFile::from_text(format!("{name}.nera"), source));
        let unit = output.vir().unwrap();
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, count, Some(order));
    }
    // A different but legal cleanup order keeps the sum and counts. The
    // independent ledger must nevertheless detect the changed identities.
    let swapped = replace.replace("free(right); free(left);", "free(left); free(right);");
    assert_ne!(swapped, replace);
    let output = analyze(&SourceFile::from_text("swapped.nera", swapped));
    let unit = output.vir().unwrap();
    assert_program_resource_ledger(unit, 3, Some(312));
    let resolved = unit.resolve().unwrap();
    let machine = X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(resolved.runtime())
        .unwrap();
    let assembly = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
    assert_eq!(run_resource_ledger(&assembly, 3, Some(321)), 124);
}

#[path = "support/intrusive.rs"]
mod intrusive;

#[path = "support/extraction.rs"]
mod extraction;
#[path = "support/extraction_sealed.rs"]
mod extraction_sealed;
#[path = "support/recovery.rs"]
mod recovery;

#[path = "support/extraction_move.rs"]
mod extraction_move;

// Independent native ledger. The unsealed input remains runtime-only;
// intrusive::recursive_extraction checks the sealed program separately.
#[test]
fn recursive_extraction_returns_the_original_nodes_in_the_new_order() {
    use extraction::{SOURCE, at, foreign, reinsert};
    for (src, n, order, expected) in [
        (SOURCE.to_owned(), 5, 12453, 42),
        (extraction_sealed::SOURCE.to_owned(), 5, 31245, 42),
        (extraction_move::moved(), 5, 31245, 43),
        (extraction_sealed::at(1, None), 1, 1, 0),
        (extraction_sealed::at(2, Some(1)), 2, 12, 0),
        (extraction_sealed::at(3, Some(1)), 3, 213, 42),
        (extraction_sealed::at(6, Some(1)), 6, 213456, 42),
        (extraction_sealed::at(6, Some(4)), 6, 512346, 42),
        (extraction_sealed::at(6, None), 6, 123456, 0),
        (extraction_sealed::foreign(), 6, 123456, 0),
        (reinsert(), 5, 13245, 42),
        (foreign(), 6, 123456, 42),
        (at(1, None), 1, 1, 0),
        (at(2, Some(1)), 2, 12, 0),
        (at(3, Some(1)), 3, 132, 42),
        (at(8, Some(1)), 8, 13456782, 42),
        (at(8, Some(6)), 8, 12345687, 42),
        (at(8, None), 8, 12345678, 0),
    ] {
        let out = analyze(&SourceFile::from_text("extract.nera", &src));
        let unit = out.vir().unwrap().resolve().unwrap();
        assert_eq!(
            exact_process_status(interpret(unit.runtime()).unwrap().values()),
            expected
        );
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(unit.runtime())
            .unwrap();
        let asm = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
        assert_eq!(run_resource_ledger(&asm, n, Some(order)), expected);
        assert_eq!(
            run_resource_ledger(&asm.replace("call free@PLT", "nop"), n, Some(order)),
            122
        );
    }
}
#[path = "support/reinsert.rs"]
mod reinsert;
#[path = "support/segment_drain.rs"]
mod segment_drain;

#[test]
fn recursive_reinsertion_changes_membership_without_replacing_the_owner() {
    assert_resource_ledger(reinsert::SOURCE, 7, Some(1245367));
    assert_resource_ledger(&reinsert::reversed(), 7, Some(3467512));
    assert_resource_ledger(&reinsert::tail(false), 5, Some(12435));
    assert_resource_ledger(&reinsert::tail(true), 5, Some(31245));
    assert_resource_ledger(
        &reinsert::SOURCE.replace("take(head,x)", "take(head,v)"),
        7,
        Some(1234567),
    );
    for (n, pos, direct, again) in [
        (3, 1, 123, 213),
        (5, 2, 13245, 31245),
        (8, 1, 12345678, 21345678),
        (8, 6, 17234568, 71234568),
    ] {
        assert_resource_ledger(&reinsert::same(n, pos, false), n, Some(direct));
        assert_resource_ledger(&reinsert::same(n, pos, true), n, Some(again));
    }
}

#[test]
fn recovered_owners_follow_the_new_chain_or_are_released_independently() {
    assert_resource_ledger(recovery::SOURCE, 8, Some(12456738));
    assert_resource_ledger(&recovery::shorter(), 7, Some(1245637));
    assert_resource_ledger(&recovery::release(), 8, Some(31245678));
}

#[path = "support/segment_window.rs"]
mod segment_window;

#[test]
fn restoring_segment_windows_leave_the_original_release_order() {
    use segment_window::{SOURCE, at, by_address};
    assert_resource_ledger(SOURCE, 7, Some(1234567));
    assert_resource_ledger(&segment_window::sweep(), 7, Some(1234567));
    assert_resource_ledger(&segment_window::other_list(), 8, Some(81234567));
    for (n, pos, order) in [
        (0, 0, 1),
        (2, 0, 12),
        (3, 0, 123),
        (6, 3, 123456),
        (6, u64::MAX, 123456),
    ] {
        assert_resource_ledger(&at(n, pos), n.max(1), Some(order));
    }
    for (target, limit) in [("x", 10), ("end", 10), ("x", 1)] {
        assert_resource_ledger(&by_address(target, limit), 7, Some(1234567));
    }
}

#[test]
fn membership_edits_preserve_the_detached_allocation_through_the_next_scan() {
    #[path = "support/membership.rs"]
    mod sample;
    assert_resource_ledger(sample::SOURCE, 7, Some(1235647));
    for (n, position, order) in [(1, 1, 123), (4, 1, 134526), (4, 4, 123456)] {
        assert_resource_ledger(&sample::move_to_back(n, position), n + 2, Some(order));
    }
}

#[test]
fn checked_consuming_cut_releases_each_attached_owner_in_order() {
    assert_resource_ledger(segment_drain::SOURCE, 3, Some(123));
    for (len, order) in [(0, 1), (1, 1), (2, 12), (5, 12345), (8, 12345678)] {
        assert_resource_ledger(&segment_drain::source(len), len.max(1), Some(order));
    }
}

// Runtime-only: the loop has no inductive contract and is not certified.
#[test]
fn runtime_permission_chain_destroys_nodes_in_forward_order() {
    for (len, order) in [(0, 1), (1, 1), (2, 12), (5, 12345), (8, 12345678)] {
        let vir = attachment::runtime_loop(len);
        let n = len.max(1);
        let unit = vir.resolve().unwrap();
        assert_eq!(
            exact_process_status(interpret(unit.runtime()).unwrap().values()),
            42
        );
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(unit.runtime())
            .unwrap();
        let assembly = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
        assert_eq!(run_resource_ledger(&assembly, n, Some(order)), 42);
        assert_eq!(
            run_resource_ledger(&assembly.replace("call free@PLT", "nop"), n, Some(order)),
            122
        );
    }
}

#[path = "support/composition.rs"]
mod composition;

#[test]
fn finite_owner_partition_keeps_the_explicit_physical_release_order() {
    let flat = include_str!("support/owner-sets.nera");
    assert_resource_ledger(flat, 4, Some(4321));
    let reversed = flat
        .replace("head.left=b; head.right=a;", "head.right=a; head.left=b;")
        .replace(
            "free(left);\n    free(right);",
            "free(right);\n    free(left);",
        );
    assert_resource_ledger(&reversed, 4, Some(3421));
}

#[test]
fn inferred_owner_transport_keeps_the_real_releases_through_reassembly() {
    assert_resource_ledger(
        &intrusive::inferred_drain(segment_drain::SOURCE),
        3,
        Some(123),
    );
    assert_resource_ledger(
        include_str!("../spec/cases/verify/intrusive-compose.nera"),
        4,
        Some(4321),
    );
    for (len, order) in [(0, 1), (1, 1), (2, 12), (5, 12345), (8, 12345678)] {
        assert_resource_ledger(
            &intrusive::inferred_drain(&segment_drain::source(len)),
            len.max(1),
            Some(order),
        );
    }
}

#[test]
fn composed_permissions_erase_but_all_children_and_grandchildren_are_released() {
    for (width, parents, order) in [
        (2, &[(0, 1), (0, 2), (2, 1)][..], 4321),
        (3, &[(0, 2), (0, 3), (0, 1), (1, 3)], 54321),
    ] {
        let program = composition::program(width, parents)
            .into_validated()
            .unwrap();
        assert_program_resource_ledger(&program, parents.len() + 1, Some(order));
        let resolved = program.resolve().unwrap();
        let plan = X86_64_UNKNOWN_LINUX_GNU
            .plan_program(resolved.runtime())
            .unwrap();
        let entry = &resolved.runtime().functions[0];
        let f = plan.function(entry.id).unwrap();
        let block = &entry.blocks[0];
        let steps = f.block(block.id).unwrap().instructions();
        let mut erased = 0;
        for (index, op) in block.instructions.iter().enumerate() {
            let (parent, token) = match op.instruction {
                VirInstruction::PermissionAttachAt { parent, child, .. } => (parent, child),
                VirInstruction::PermissionDetachAt { parent, result, .. } => (parent, result.id),
                _ => continue,
            };
            assert_eq!(
                steps[index],
                nera::backend::X86_64InstructionPlan::ErasedPermission
            );
            assert_eq!(f.frame().value_slot(parent), None);
            assert_eq!(f.frame().value_slot(token), None);
            erased += 1;
        }
        assert!(erased >= parents.len() * 2);
    }
}

#[path = "support/parent_tree.rs"]
mod parent_tree;

#[test]
fn intrusive_tree_moves_the_original_branch_with_both_descendants() {
    use parent_tree::{TRANSPLANT, path};
    assert_resource_ledger(TRANSPLANT, 7, Some(5143276));
    assert_resource_ledger(&path(&[], 0), 1, Some(1));
    assert_resource_ledger(&path(&["right"], 1), 2, Some(21));
    for stop in [1, 4] {
        assert_resource_ledger(
            &path(&["left", "right", "right", "left"], stop),
            5,
            Some(54321),
        );
    }
}

#[test]
fn strong_graph_releases_each_vertex_once_not_once_per_incoming_edge() {
    let src = include_str!("support/strong-graph.nera");
    for graph in [
        src.to_owned(),
        src.replace("a.jump=y; b.jump=x;", "b.jump=x; a.jump=y;")
            .replace("d.arc=x; d.jump=w;", "d.jump=w; d.arc=x;"),
    ] {
        assert_resource_ledger(&graph, 7, Some(3672154));
    }
}

#[path = "support/composition/samples.rs"]
mod composition_samples;

#[allow(dead_code, reason = "negative edits are verified but never executed")]
#[path = "support/tree_repair.rs"]
mod tree_repair;

#[test]
fn ordered_tree_repair_returns_and_releases_the_original_nodes() {
    use tree_repair::{Edit::*, MAIN, small};
    assert_resource_ledger(MAIN, 6, Some(341652));
    for mirror in [false, true] {
        assert_resource_ledger(&small(Level, false, mirror), 3, Some(123));
        assert_resource_ledger(&small(Staged, false, mirror), 3, Some(123));
        for left in [false, true] {
            assert_resource_ledger(&tree_repair::inner(left, mirror), 6, Some(356124));
        }
        for edit in [Single, Double] {
            assert_resource_ledger(&small(edit, false, mirror), 3, Some(123));
            assert_resource_ledger(&small(edit, true, mirror), 5, Some(12354));
        }
    }
}

#[path = "support/shared_dag.rs"]
mod shared_dag;

#[test]
fn shared_dag_releases_each_handle_and_only_the_last_original() {
    use shared_dag::*;
    // Hex digits for 14 identities, decimal for the smaller example.
    for src in [DAG.to_owned(), permuted()] {
        assert_resource_ledger(&src, 14, Some(0x0034_68a9_b5dc_7e21));
    }
    assert_resource_ledger(&reversed(), 14, Some(0x0034_68a9_c7db_5e21));
    assert_resource_ledger(&parallel(), 8, Some(34265781));
    for (n, expected) in [(u64::MAX - 1, u64::MAX), (u64::MAX, 0)] {
        // Compare the complete word in Nera, not the truncated exit status.
        let src = boundary(n)
            .replace("return reserve(", "let value=reserve(")
            .replacen(
                ";}",
                &format!("; assert value=={expected}; return 42;}}"),
                1,
            );
        assert_resource_ledger(&src, 0, None);
    }
}

#[path = "support/usage.rs"]
mod usage;

#[test]
fn joint_index_and_usage_retire_exactly_one_original_for_each_entry() {
    for src in [usage::MAIN.to_owned(), usage::permuted()] {
        assert_resource_ledger(&src, 7, Some(3564721));
    }
    for (q, order) in [(0, 4321), (1, 3421), (3, 3421), (5, 3421), (u64::MAX, 3421)] {
        assert_resource_ledger(&usage::lookup(q), 4, Some(order));
    }
    assert_resource_ledger(&usage::single(), 4, Some(3421));
    assert_resource_ledger(&usage::interior(), 5, Some(54321));
    assert_resource_ledger(
        &usage::MAIN.replace("cache(3usize,", "cache(0usize,"),
        0,
        None,
    );
}

#[path = "support/bucket_growth.rs"]
mod bucket_growth;

#[test]
fn dynamic_bucket_growth_keeps_nodes_through_both_backing_releases() {
    for (n, q) in [(1, 0), (2, 0), (3, 5), (4, u64::MAX)] {
        assert_resource_ledger(&bucket_growth::call(n, q), 6, Some(143265));
    }
    assert_resource_ledger(&bucket_growth::empty(), 2, Some(12));
    assert_resource_ledger(&bucket_growth::interior(), 3, Some(231));
    assert_resource_ledger(&bucket_growth::permuted(), 6, Some(143265));
    assert_resource_ledger(&bucket_growth::triple(), 5, Some(12345));
    assert_resource_ledger(&bucket_growth::guarded(), 5, Some(12345));
    for n in [0, u64::MAX] {
        assert_resource_ledger(&bucket_growth::call(n, 0), 0, None);
    }
}

#[path = "support/pool_loop.rs"]
mod pool_loop;

#[test]
fn symbolic_pool_loop_preserves_original_owners_through_each_exit() {
    for &(args, _, allocations, order) in pool_loop::CASES {
        assert_resource_ledger(&pool_loop::program(args), allocations, order);
    }
}

#[test]
fn composition_baselines_release_the_original_allocations_in_order() {
    for sample in composition_samples::SAMPLES {
        let session = sample.full(sample.source, "");
        let preview = session.verify("app").unwrap();
        assert!(preview.is_checked());
        let unit = preview.validated_unit().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        // One digit per original allocation in these small examples.
        assert_program_resource_ledger(
            unit,
            sample.order.ilog10() as usize + 1,
            Some(sample.order),
        );
    }
}

#[path = "support/deinterleave.rs"]
mod deinterleave;

#[test]
fn deinterleaving_preserves_both_channels_and_retires_in_reverse_arrival_order() {
    for k in [4, 6] {
        assert_resource_ledger(&deinterleave::program(7, k), 7, Some(7654321));
    }
}

#[path = "support/range_exchange.rs"]
mod range_exchange;

#[test]
fn unequal_range_exchange_retires_seven_jobs_in_age_order() {
    use range_exchange::{PAIR, fused, singles};
    for src in [PAIR.to_owned(), singles(), fused()] {
        assert_resource_ledger(&src, 7, Some(1562347));
    }
}

#[path = "support/multi_link.rs"]
mod multi_link;

#[test]
fn field_hooks_share_the_original_three_tasks_even_with_simultaneous_loans() {
    for src in [multi_link::TASKS.to_owned(), multi_link::reordered()] {
        assert_resource_ledger(&src, 3, Some(213));
        assert_resource_ledger(&multi_link::borrowed(&src), 3, Some(213));
    }
}

#[path = "support/chain_reverse.rs"]
mod chain_reverse;

#[test]
fn moving_a_range_then_walking_backwards_releases_the_same_eight_original_nodes() {
    use chain_reverse::{RANGE, backward};
    for src in [
        RANGE.to_owned(),
        RANGE.replace("a.next=pd; d.prev=pa;", "d.prev=pa; a.next=pd;"),
    ] {
        assert_resource_ledger(&src, 8, Some(63254187));
        assert_resource_ledger(&backward(&src), 8, Some(63254187));
    }
}

#[path = "support/transport_flow.rs"]
mod transport_flow;

#[test]
fn nonadjacent_owner_transport_preserves_each_physical_free() {
    use parent_tree::{GARDEN, NURSERY, NURSERY_EXPLICIT};
    for lib in [NURSERY, NURSERY_EXPLICIT] {
        let analysis = intrusive::garden(&transport_flow::trees(lib), GARDEN)
            .analyze("garden")
            .unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 6, Some(165324));
    }
    for lib in [intrusive::DOUBLE, intrusive::DOUBLE_EXPLICIT] {
        let src = transport_flow::lists(lib);
        let session = intrusive::held(&src, intrusive::HELD);
        let analysis = session.analyze("held").unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 6, Some(465132));
    }
}

#[test]
fn linked_position_delivery_releases_both_original_roots_and_the_framed_tree() {
    use nera::session::CompilerSession;
    use parent_tree::{NURSERY, second_graft};
    let p = CompilerSession::new(intrusive::db(&[("nursery", NURSERY)]), Default::default())
        .unwrap()
        .verify_provider("nursery")
        .unwrap();
    for (mask, order) in [653241987, 987324651, 987165324, 198765324]
        .into_iter()
        .enumerate()
    {
        let source = second_graft(mask);
        let c = CompilerSession::modules(
            intrusive::db(&[("garden", &source)]),
            Default::default(),
            "garden::main",
        )
        .unwrap();
        let a = c.verify_caller("garden", &[p.root()]).unwrap();
        let full = intrusive::garden(NURSERY, &source);
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        assert_eq!(linked.delivery_steps(), p.protocol_steps());
        assert_program_resource_ledger(linked.validated_unit(), 9, Some(order));
    }
}

#[test]
fn private_handoffs_move_a_whole_branch_in_either_direction_before_cleanup() {
    use parent_tree::{GARDEN, NURSERY, NURSERY_EXPLICIT, reverse_graft, shuttle};
    let (lib, app) = shuttle();
    for (src, client, order) in [
        (reverse_graft(NURSERY), GARDEN, 326514),
        (reverse_graft(NURSERY_EXPLICIT), GARDEN, 326514),
        (lib, app.as_str(), 321654),
    ] {
        let verified = intrusive::garden(&src, client).verify("garden").unwrap();
        assert!(verified.is_checked());
        assert_program_resource_ledger(verified.validated_unit().unwrap(), 6, Some(order));
    }
}

#[test]
fn intrusive_tree_graft_moves_only_the_original_guarded_branch_between_live_inputs() {
    use parent_tree::{GARDEN, NURSERY, second_graft};
    for (src, count, order) in [
        (GARDEN.to_string(), 6, 165324),
        (second_graft(0), 9, 653241987),
        (second_graft(1), 9, 987324651),
        (second_graft(2), 9, 987165324),
        (second_graft(3), 9, 198765324),
    ] {
        for lib in [NURSERY, parent_tree::NURSERY_EXPLICIT] {
            let analysis = intrusive::garden(lib, &src).analyze("garden").unwrap();
            assert_program_resource_ledger(analysis.frontend().vir().unwrap(), count, Some(order));
        }
    }
}

#[test]
fn intrusive_tree_product_moves_both_original_roots_through_the_indirect_result() {
    use parent_tree::{HARVEST, ORCHARD};
    for (client, order) in [
        (HARVEST.to_owned(), 5174326),
        (
            HARVEST
                .replace("destroy(rest)", "destroy(visited)")
                .replace("value=destroy(visited)", "value=destroy(rest)"),
            7432651,
        ),
    ] {
        let analysis = intrusive::harvest(ORCHARD, &client)
            .analyze("harvest")
            .unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 7, Some(order));
    }
}

#[test]
fn intrusive_tree_public_readers_keep_both_packages_until_their_respective_drains() {
    use parent_tree::{FOREST, GROVE, forest_path};
    for (source, allocations, order) in [
        (FOREST, 10, None),
        (&forest_path(&[]), 2, Some(21)),
        (&forest_path(&["right", "left", "left"]), 8, Some(87654321)),
    ] {
        let analysis = intrusive::grove(source, GROVE).analyze("grove").unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), allocations, order);
    }
}

#[test]
fn intrusive_tree_destroy_releases_each_subtree_before_its_parent() {
    use parent_tree::{DESTROY, destroy_path, destroy_reassembled, reverse_destroy};
    assert_resource_ledger(DESTROY, 5, Some(54231));
    assert_resource_ledger(&reverse_destroy(), 5, Some(35421));
    assert_resource_ledger(&destroy_path(&[]), 1, Some(1));
    assert_resource_ledger(&destroy_path(&["right", "left", "right"]), 4, Some(4321));
    assert_resource_ledger(&destroy_reassembled(), 8, Some(13682457));
}

#[test]
fn intrusive_tree_walk_keeps_the_original_owners_on_all_three_exits() {
    use parent_tree::{WALK, walk_path};
    for s in [
        WALK.to_owned(),
        WALK.replace("42,8", "60,8").replace("11,8", "70,8"),
        WALK.replace("42,8", "42,0").replace("11,8", "11,2"),
    ] {
        assert_resource_ledger(&s, 5, Some(54231));
    }
    assert_resource_ledger(&walk_path(&["right"; 6], 99), 7, Some(7654321));
}

#[test]
fn intrusive_tree_empty_has_no_sentinel_and_never_frees_a_null_owner() {
    assert_resource_ledger(&parent_tree::empty_only(), 0, Some(0));
    assert_resource_ledger(parent_tree::EMPTY, 2, Some(21));
}

#[test]
fn intrusive_tree_factory_transplants_the_original_branch_between_two_results() {
    use parent_tree::{FACTORY, factory_path};
    assert_resource_ledger(FACTORY, 8, Some(13682457));
    assert_resource_ledger(&factory_path(&[]), 1, Some(1));
    assert_resource_ledger(&factory_path(&["right"]), 2, Some(21));
    assert_resource_ledger(
        &factory_path(&["left", "right", "right", "left"]),
        5,
        Some(54321),
    );
}

#[test]
fn parent_tree_one_edge_controls_keep_the_sibling_outside_the_destroy_call() {
    // Only the single-edge projections are checked programs. Never send the
    // rejected two-child example or its runtime-only variant to the backend.
    assert_resource_ledger(&parent_tree::one_edge(false), 3, Some(123));
    assert_resource_ledger(&parent_tree::one_edge(true), 3, Some(132));
}

#[test]
fn intrusive_acceptance_releases_the_original_front_middle_or_back_between_sentinels() {
    let lib = intrusive::acceptance_library();
    for (key, order) in [(11, 1542367), (22, 1342567), (42, 1352467), (0, 1354267)] {
        let app = intrusive::ACCEPTANCE.replace("let key=22;", &format!("let key={key};"));
        let full = intrusive::rehome(&lib, &app);
        let analysis = full.analyze("rehome").unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 7, Some(order));
    }
}

#[path = "support/segment_choices.rs"]
mod segment_choices;

fn check_segment_ledger(lib: &str, app: &str, count: usize, order: u64) {
    use nera::session::CompilerSession;
    let p = CompilerSession::new(intrusive::db(&[("relocate", lib)]), Default::default())
        .unwrap()
        .verify_provider("relocate")
        .unwrap();
    let a = CompilerSession::modules(
        intrusive::db(&[("rehome", app)]),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
    .verify_caller("rehome", &[p.root()])
    .unwrap();
    let full = intrusive::rehome(lib, app);
    let link = full.link_application(&a, &[], &[&p]).unwrap();
    assert_program_resource_ledger(link.validated_unit(), count, Some(order));
}

#[test]
fn returned_edge_round_trip_preserves_each_original_on_both_continuations() {
    for (key, order) in [(0, 78134256), (11, 78412536), (42, 78132456)] {
        let (lib, app) = segment_choices::interval(key);
        let src = intrusive::returned_edge(&intrusive::reread_frame(&intrusive::shared_take(&lib)));
        check_segment_ledger(&src, &app, 8, order);
    }
}

#[test]
fn strict_frame_rereads_keep_the_original_cleanup_order_on_both_continuations() {
    for (key, order) in [(0, 78134256), (11, 78412536), (42, 78132456)] {
        let (lib, app) = segment_choices::interval(key);
        let src = intrusive::reread_frame(&intrusive::shared_take(&lib));
        check_segment_ledger(&src, &app, 8, order);
    }
}

#[test]
fn demanded_inputs_keep_the_original_cleanup_order_after_reading_back_links() {
    for (key, order) in [(0, 78134256), (11, 78412536), (42, 78132456)] {
        let (lib, app) = segment_choices::interval(key);
        let src = intrusive::read_predecessor(&intrusive::early_comparison(
            &intrusive::shared_take(&lib),
        ));
        check_segment_ledger(&src, &app, 8, order);
    }
}

#[test]
fn demanded_branches_release_the_tail_in_place_even_when_its_word_matches() {
    for (key, order) in [(0, 78134256), (11, 78412536), (42, 78132456)] {
        let (lib, app) = segment_choices::interval(key);
        let src = intrusive::early_comparison(&intrusive::shared_take(&lib));
        check_segment_ledger(&src, &app, 8, order);
    }
}

#[test]
fn deferred_cuts_clean_the_actual_member_after_a_shared_provider_return() {
    let (lib, app) = segment_choices::three(0, u64::MAX);
    let src = intrusive::shared_take(&lib);
    let (start, rest) = src.split_once("pub fn empty()").unwrap();
    for (key, order) in [(0, 894152637), (42, 891352467), (u64::MAX, 894132657)] {
        let rest = rest.replace("tail.key=0;", &format!("tail.key={key};"));
        check_segment_ledger(&format!("{start}pub fn empty(){rest}"), &app, 9, order);
    }
}

#[test]
fn selector_cells_release_different_owners_even_when_both_hits_use_the_same_exit() {
    let (lib, app) = segment_choices::three(0, u64::MAX);
    let (prefix, rest) = lib.split_once("pub fn empty()").unwrap();
    for (key, order) in [(0, 894152637), (42, 891352467), (u64::MAX, 894132657)] {
        let rest = rest.replace("tail.key=0;", &format!("tail.key={key};"));
        check_segment_ledger(&format!("{prefix}pub fn empty(){rest}"), &app, 9, order);
    }
}

#[test]
fn segment_choices_release_the_actual_selected_member_and_every_other_chain() {
    for (key, other, order) in [(11, 42, 78412536), (42, 11, 78132456), (100, 42, 78134256)] {
        for (lib, app) in [
            segment_choices::pair(key, other),
            segment_choices::interval(key),
        ] {
            for app in [app, intrusive::forwarded_choices()] {
                check_segment_ledger(&lib, &app, 8, order);
            }
        }
    }
}

#[test]
fn intrusive_relocate_preserves_the_original_member_through_public_reinsertion() {
    use intrusive::{
        REHOME, REHOME_MATCH, RELOCATE, rehome_back, rehome_direct, rehome_same, rehome_walk,
        relocate_with_walk, same_match, singleton_destination,
    };
    let walking = relocate_with_walk();
    let direct = rehome_direct();
    let same = direct
        .replace("insert(right,item)", "insert(rest,item)")
        .replace("destroy(rest,", "destroy(right,");
    let reverse = REHOME.replace(
        "let left=create();\n    let right=empty();",
        "let right=empty();\n    let left=create();",
    );
    for (lib, app, count, order) in [
        (RELOCATE, REHOME, 6, 132456),
        (RELOCATE, REHOME_MATCH, 6, 132456),
        (intrusive::RELOCATE_EXPLICIT, REHOME_MATCH, 6, 132456),
        (RELOCATE, &same_match(), 6, 564132),
        (
            RELOCATE,
            &REHOME_MATCH.replace("left,42", "left,99"),
            6,
            134256,
        ),
        (
            &RELOCATE.replace("first.key=11", "first.key=42"),
            REHOME_MATCH,
            6,
            412536,
        ),
        (&singleton_destination(), REHOME_MATCH, 5, 13254),
        (
            &intrusive::matching_destination(),
            REHOME_MATCH,
            8,
            13245786,
        ),
        (RELOCATE, &reverse, 6, 354612),
        (RELOCATE, &rehome_same(), 6, 564132),
        (RELOCATE, &rehome_back(), 6, 561432),
        (RELOCATE, &direct, 6, 132546),
        (RELOCATE, &same, 6, 561432),
        (RELOCATE, &REHOME.replace("left,42", "left,99"), 6, 134256),
        (
            &RELOCATE.replace("first.key=11", "first.key=42"),
            REHOME,
            6,
            412536,
        ),
        (&singleton_destination(), REHOME, 5, 13254),
        // The extra live chain (1,2) survives both edits and is freed last.
        (&walking, &rehome_walk(REHOME, 1), 8, 35467812),
        (
            &walking,
            &rehome_walk(&rehome_back(), u64::MAX),
            8,
            78365412,
        ),
    ] {
        let compiler = intrusive::rehome(lib, app);
        let analysis = compiler.analyze("rehome").unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), count, Some(order));
    }
}

#[test]
fn converged_insert_cleans_each_actual_original_once() {
    use intrusive::{REHOME_MATCH, RELOCATE, rehome, shared_insert, singleton_destination};
    for (lib, count, order) in [(RELOCATE, 6, 132456), (&singleton_destination(), 5, 13254)] {
        let v = rehome(&shared_insert(lib), REHOME_MATCH)
            .verify("rehome")
            .unwrap();
        assert!(v.is_checked());
        assert_program_resource_ledger(v.validated_unit().unwrap(), count, Some(order));
    }
}

#[test]
fn ordered_segment_cuts_clean_the_actual_originals_not_the_equal_words() {
    use intrusive::{REHOME_MATCH, RELOCATE, rehome};
    for (test, limit, order) in [
        ("item.key<key", 42, 142356),
        ("key<item.key", 11, 132456),
        ("item.key>key", 42, 134256),
        ("item.key>=key", 11, 412536),
    ] {
        let lib = RELOCATE.replace("item.key==key", test);
        let client = REHOME_MATCH.replace(",42)", &format!(",{limit})"));
        let v = rehome(&lib, &client).verify("rehome").unwrap();
        assert!(v.is_checked());
        assert_program_resource_ledger(v.validated_unit().unwrap(), 6, Some(order));
    }
}

#[test]
fn consumed_comparison_changes_the_original_owner_even_if_both_bits_were_computed() {
    use intrusive::{REHOME_MATCH, db, two_comparisons};
    use nera::session::CompilerSession;
    for (bit, op, order) in [("by_key", ">=", 132456), ("by_rank", "==", 142356)] {
        let src = two_comparisons(bit, op);
        let p = CompilerSession::new(db(&[("relocate", &src)]), Default::default())
            .unwrap()
            .verify_provider("relocate")
            .unwrap();
        let app = CompilerSession::modules(
            db(&[("rehome", REHOME_MATCH)]),
            Default::default(),
            "rehome::main",
        )
        .unwrap()
        .verify_caller("rehome", &[p.root()])
        .unwrap();
        let full = intrusive::rehome(&src, REHOME_MATCH);
        let link = full.link_application(&app, &[], &[&p]).unwrap();
        assert_program_resource_ledger(link.validated_unit(), 6, Some(order));
    }
}

#[test]
fn two_loaded_words_can_deliver_different_originals_with_the_same_result() {
    use intrusive::{REHOME_MATCH, db, two_words};
    use nera::session::CompilerSession;
    for (field, order) in [("key", 132456), ("rank", 142356)] {
        let src = two_words(field);
        let p = CompilerSession::new(db(&[("relocate", &src)]), Default::default())
            .unwrap()
            .verify_provider("relocate")
            .unwrap();
        let app = CompilerSession::modules(
            db(&[("rehome", REHOME_MATCH)]),
            Default::default(),
            "rehome::main",
        )
        .unwrap()
        .verify_caller("rehome", &[p.root()])
        .unwrap();
        let full = intrusive::rehome(&src, REHOME_MATCH);
        let link = full.link_application(&app, &[], &[&p]).unwrap();
        assert_program_resource_ledger(link.validated_unit(), 6, Some(order));
    }
}

#[test]
fn linked_segment_delivery_releases_the_moved_original_with_or_without_a_successor() {
    use intrusive::{REHOME_MATCH, RELOCATE, db, singleton_destination};
    use nera::session::CompilerSession;
    let short = singleton_destination();
    let issuer = |source: &str| {
        CompilerSession::new(db(&[("relocate", source)]), Default::default())
            .unwrap()
            .verify_provider("relocate")
            .unwrap()
    };
    let ordinary = issuer(RELOCATE);
    let singleton = issuer(&short);
    let app = CompilerSession::modules(
        db(&[("rehome", REHOME_MATCH)]),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
    .verify_caller("rehome", &[ordinary.root()])
    .unwrap();
    for (source, signed, count, order) in [
        (RELOCATE, &ordinary, 6, 132456),
        (&short, &singleton, 5, 13254),
    ] {
        let full = intrusive::rehome(source, REHOME_MATCH);
        let link = full.link_application(&app, &[], &[signed]).unwrap();
        assert_eq!(link.checked_protocols().unwrap().conservation.len(), 2);
        assert_program_resource_ledger(link.validated_unit(), count, Some(order));
    }
}

#[test]
fn intrusive_search_releases_only_actual_hits_before_the_remaining_spines() {
    use intrusive::{FOUND, FOUND_MATCH, SEARCH, again};
    for (lib, app, order) in [
        (SEARCH, FOUND, 45786132),
        (SEARCH, FOUND_MATCH, 45786132),
        (intrusive::SEARCH_EXPLICIT, FOUND_MATCH, 45786132),
        (SEARCH, &FOUND_MATCH.replace("left,42", "left,11"), 35786142),
        (SEARCH, &FOUND_MATCH.replace("left,42", "left,0"), 13425786),
        (SEARCH, &FOUND.replace("left,42", "left,11"), 35786142),
        (SEARCH, &FOUND.replace("left,42", "left,0"), 13425786),
        (SEARCH, &again(42), 41325786),
        (SEARCH, &again(11), 43125786),
        (
            SEARCH.replace("first.key=11", "first.key=42").as_str(),
            &again(42),
            34125786,
        ),
    ] {
        let compiler = intrusive::search(lib, app);
        let analysis = compiler.analyze("found").unwrap();
        assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 8, Some(order));
    }
}

#[test]
fn intrusive_double_returns_the_original_spines_after_both_walk_exits() {
    for (source, allocations, order) in [
        (intrusive::DOUBLE, 6, 465132),
        (intrusive::DOUBLE_EXPLICIT, 6, 465132),
        (intrusive::longer_double().as_str(), 8, 57861342),
    ] {
        let compiler = intrusive::held(source, intrusive::HELD);
        let analysis = compiler.analyze("held").unwrap();
        assert_program_resource_ledger(
            analysis.frontend().vir().unwrap(),
            allocations,
            Some(order),
        );
    }
}

#[test]
fn intrusive_stream_preserves_attachment_order_across_public_owner_calls() {
    for (source, allocations, order) in [
        (intrusive::STREAM, 6, 456123),
        (intrusive::STREAM_EXPLICIT, 6, 456123),
        (intrusive::longer_stream().as_str(), 8, 58671423),
    ] {
        let compiler = intrusive::keep(source, intrusive::KEEP);
        let analysis = compiler.analyze("keep").unwrap();
        assert_program_resource_ledger(
            analysis.frontend().vir().unwrap(),
            allocations,
            Some(order),
        );
    }
}

#[test]
fn intrusive_enclosed_recursion_releases_the_original_nodes_on_each_public_path() {
    for (mode, answer, order) in [(0, 0, 1234567), (1, 43, 1245367)] {
        let app = intrusive::PROBE.replace("transfer(1)", &format!("transfer({mode})"));
        for source in [intrusive::ENCLOSED, intrusive::ENCLOSED_EXPLICIT] {
            let c = intrusive::enclosed(source, &app);
            let a = c.analyze("probe").unwrap();
            let unit = a.frontend().vir().unwrap();
            assert_eq!(
                interpret(unit.resolve().unwrap().runtime())
                    .unwrap()
                    .values(),
                [VirRuntimeValue::U64(answer)]
            );
            assert_program_resource_ledger(unit, 7, Some(order));
        }
    }
}

#[path = "support/branched_binder.rs"]
mod branched_binder;

#[test]
fn selected_lifetimes_release_only_the_three_members_of_the_executed_birth() {
    use intrusive::db;
    use nera::session::CompilerSession;
    let app = include_str!("support/reader.nera");
    for (lib, order) in [
        (branched_binder::births(14), 321),
        (branched_binder::births(15), 231),
        (branched_binder::joined(14, false), 321),
        (branched_binder::joined(15, false), 231),
        (branched_binder::joined(14, true), 231),
    ] {
        let signed = CompilerSession::new(db(&[("binder", &lib)]), Default::default())
            .unwrap()
            .verify_provider("binder")
            .unwrap();
        let customer =
            CompilerSession::modules(db(&[("reader", app)]), Default::default(), "reader::main")
                .unwrap()
                .verify_caller("reader", &[signed.root()])
                .unwrap();
        let full = CompilerSession::modules(
            db(&[("reader", app), ("binder", &lib)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        let linked = full.link_application(&customer, &[], &[&signed]).unwrap();
        assert_program_resource_ledger(linked.validated_unit(), 3, Some(order));
    }
}

#[test]
fn branched_refolds_keep_a_third_stack_live_across_either_real_return() {
    use intrusive::db;
    use nera::session::CompilerSession;
    let app = branched_binder::READER;
    for key in [14, 15] {
        let lib = branched_binder::provider(key);
        let signed = CompilerSession::new(db(&[("binder", &lib)]), Default::default())
            .unwrap()
            .verify_provider("binder")
            .unwrap();
        let customer =
            CompilerSession::modules(db(&[("reader", app)]), Default::default(), "reader::main")
                .unwrap()
                .verify_caller("reader", &[signed.root()])
                .unwrap();
        let full = CompilerSession::modules(
            db(&[("reader", app), ("binder", &lib)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        let linked = full.link_application(&customer, &[], &[&signed]).unwrap();
        assert_program_resource_ledger(linked.validated_unit(), 9, Some(654231987));
    }
}

#[test]
fn linked_typed_buffers_release_the_real_pages_not_their_equal_values() {
    use intrusive::db;
    use nera::session::CompilerSession;
    let lib = include_str!("support/binder.nera");
    let reader = include_str!("support/reader.nera");
    let reversed = lib.replace(
        "let b=alloc<Page>(1); let c=alloc<Page>(1);",
        "let c=alloc<Page>(1); let b=alloc<Page>(1);",
    );
    let issue = |text: &str| {
        CompilerSession::new(db(&[("binder", text)]), Default::default())
            .unwrap()
            .verify_provider("binder")
            .unwrap()
    };
    let first = issue(lib);
    let second = issue(&reversed);
    let app = CompilerSession::modules(
        db(&[("reader", reader)]),
        Default::default(),
        "reader::main",
    )
    .unwrap()
    .verify_caller("reader", &[first.root()])
    .unwrap();
    for (source, signed, order) in [(lib, &first, 231), (&reversed, &second, 321)] {
        let full = CompilerSession::modules(
            db(&[("binder", source), ("reader", reader)]),
            Default::default(),
            "reader::main",
        )
        .unwrap();
        let link = full.link_application(&app, &[], &[signed]).unwrap();
        assert_program_resource_ledger(link.validated_unit(), 3, Some(order));
    }
}

#[test]
fn typed_refolds_preserve_same_size_headers_and_their_actual_pages() {
    let source = include_str!("support/fold-typed.nera");
    let reversed = source.replace(
        "fold Forward(d,e,c); fold Forward(a,b,f);",
        "fold Forward(a,b,f); fold Forward(d,e,c);",
    );
    assert_ne!(source, reversed);
    for text in [source, &reversed] {
        assert_resource_ledger(text, 6, Some(621354));
    }
}

#[test]
fn connected_folds_preserve_the_open_frame_and_real_cleanup_order() {
    assert_resource_ledger(include_str!("support/fold-components.nera"), 5, Some(43215));
    let reversed = intrusive::SPLICE.replace(
        "fold Pair(h,b);\n    fold Detached(a);",
        "fold Detached(a);\n    fold Pair(h,b);",
    );
    let c = intrusive::exchange(&reversed, intrusive::EXCHANGE);
    let v = c.verify("exchange").unwrap();
    assert!(v.is_checked());
    assert_program_resource_ledger(v.validated_unit().unwrap(), 6, Some(315264));
}

#[test]
fn intrusive_splice_transfers_the_original_member_without_releasing_it() {
    // H/A/B=1/2/3, U/V/W=4/5/6. Drop B,H and V independently, then
    // destroy A,W,U. Alternatively swap A and V and destroy both lists.
    for (client, order) in [
        (intrusive::EXCHANGE, 315264),
        (intrusive::reciprocal().as_str(), 531264),
    ] {
        let c = intrusive::exchange(intrusive::SPLICE, client);
        let a = c.analyze("exchange").unwrap();
        assert_program_resource_ledger(a.frontend().vir().unwrap(), 6, Some(order));
    }
}

#[test]
fn intrusive_packages_keep_both_owner_groups_across_moves() {
    let compiler = intrusive::package(intrusive::CHAIN, intrusive::CLIENT);
    let analysis = compiler.analyze("client").unwrap();
    let program = analysis.frontend().vir().unwrap();
    // The right list is rotated once, the left twice. Neither rotation
    // allocates replacement nodes or releases the aggregate's owner fields.
    assert_program_resource_ledger(program, 6, Some(654231));
    let extra = intrusive::package(&intrusive::guarded_chain(), intrusive::CLIENT);
    let analysis = extra.analyze("client").unwrap();
    assert_program_resource_ledger(analysis.frontend().vir().unwrap(), 8, Some(87653421));
}

#[test]
fn intrusive_members_survive_moves_and_tokens_retire_in_order() {
    let compiler = intrusive::members(intrusive::LIST, intrusive::MEMBERS);
    let analysis = compiler.analyze("members").unwrap();
    let unit = analysis.frontend().vir().unwrap();
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    // Header 1, nodes A/B/C 2/3/4, cursors 5..8. The first edit
    // consumes 6, then the client drops the already revoked 5.
    assert_program_resource_ledger(unit, 8, Some(65782431));
}

#[test]
fn intrusive_removal_and_live_transfer_preserve_owner_release_order() {
    for (which, expected, order) in intrusive::CASES {
        let client = intrusive::client(which);
        let compiler = intrusive::full(intrusive::LIB, &client);
        let analysis = compiler.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            &[VirRuntimeValue::U64(expected)]
        );
        assert_interpreter_matches_native("intrusive selection", unit);
        assert_program_resource_ledger(unit, 5, Some(order));
    }
    assert_resource_ledger(intrusive::TRANSFER, 7, Some(5342176));
    assert_resource_ledger(intrusive::STEP, 2, Some(12));
    assert_resource_ledger(intrusive::WALK, 2, Some(12));
    assert_resource_ledger(intrusive::DRAIN, 3, Some(123));
    assert_resource_ledger(intrusive::CONSUME, 3, Some(123));
    for empty in [true, false] {
        assert_resource_ledger(&intrusive::consume_case(empty), 1, Some(1));
    }
    assert_resource_ledger(successor::SOURCE, 3, Some(123));
    assert_resource_ledger(&successor::endpoint(), 1, Some(1));
    let attached = attachment::attached();
    assert_interpreter_matches_native("nested permission transport", &attached);
    assert_program_resource_ledger(&attached, 3, Some(123));
    let threaded = successor::threaded();
    assert_interpreter_matches_native("consuming successor calls", &threaded);
    assert_program_resource_ledger(&threaded, 3, Some(123));
    let handoff = handoff_fixture::handoff_unit();
    assert_interpreter_matches_native("saved segment successor", &handoff);
    assert_program_resource_ledger(&handoff, 3, Some(123));
    for (n, needle, limit, order) in [
        (0, 0, 8, 1),
        (1, 0, 8, 1),
        (4, 43, 8, 1234),
        (4, 0, 2, 1234),
        (4, 0, 8, 1234),
    ] {
        assert_resource_ledger(
            &intrusive::walk_case(n, needle, limit),
            n.max(1),
            Some(order),
        );
    }
}

#[path = "support/attachment.rs"]
mod attachment;
#[path = "support/successor.rs"]
mod successor;

mod handoff_fixture {
    use nera::*;
    include!("support/handoff.rs");
}

#[path = "support/regions.rs"]
mod regions;

#[test]
fn dynamic_regions_and_slot_swaps_preserve_native_results_and_cleanup() {
    let page = regions::page(regions::REGIONS, regions::APP);
    let analysis = page.analyze("app").unwrap();
    let unit = analysis.frontend().vir().unwrap();
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        &[VirRuntimeValue::U64(42)]
    );
    assert_interpreter_matches_native("dynamic regions", unit);
    assert_program_resource_ledger(unit, 0, None);
    for (entry, count, order) in regions::CASES {
        let session = regions::slots(regions::POOL, entry);
        let analysis = session.analyze("slots").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            &[VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(entry, unit);
        assert_program_resource_ledger(unit, count, Some(order));
    }
}

#[path = "support/graph.rs"]
mod graph;

#[test]
fn cyclic_graph_laps_and_pool_coordinates_preserve_real_cleanup() {
    for (n, answer) in graph::CASES {
        let compiler = graph::full(graph::GRAPH, &graph::app(n));
        let analysis = compiler.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            &[VirRuntimeValue::U64(answer)]
        );
        assert_interpreter_matches_native("raw cycle", unit);
        assert_program_resource_ledger(unit, 3, Some(321));
    }
    let compiler = graph::handles();
    let analysis = compiler.analyze("handles").unwrap();
    let unit = analysis.frontend().vir().unwrap();
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        &[VirRuntimeValue::U64(42)]
    );
    assert_interpreter_matches_native("pool cycle", unit);
    assert_program_resource_ledger(unit, 1, Some(1));
}

#[path = "support/buddy.rs"]
mod buddy;

#[test]
fn buddy_split_and_coalescing_share_one_backing_per_heap() {
    let (lib, app) = buddy::saturated();
    let ordinary = buddy::CASES.map(|(entry, n, order)| (buddy::LIB, buddy::APP, entry, n, order));
    for (source, client, entry, allocations, order) in
        ordinary
            .into_iter()
            .chain([(lib.as_str(), app.as_str(), "app::main", 1, 1)])
    {
        let compiler = buddy::full(source, client, entry);
        let analysis = compiler.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_interpreter_matches_native(entry, unit);
        assert_program_resource_ledger(unit, allocations, Some(order));
    }
}

#[path = "support/pool.rs"]
mod pool;

#[test]
fn pool_reuses_slots_without_extra_allocations_or_releases() {
    let (lib, app) = pool::saturated();
    let ordinary = pool::CASES.map(|(entry, n, order)| (pool::LIB, pool::APP, entry, n, order));
    for (source, client, entry, allocations, order) in
        ordinary
            .into_iter()
            .chain([(lib.as_str(), app.as_str(), "app::main", 1, 1)])
    {
        let compiler = pool::full(source, client, entry);
        let analysis = compiler.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_interpreter_matches_native(entry, unit);
        assert_program_resource_ledger(unit, allocations, Some(order));
    }
}

#[path = "support/bump.rs"]
mod bump;

#[test]
fn inferred_reset_preserves_native_code_and_both_original_frees() {
    use nera::{predicate_logic::LogicBudget, verification::restoration};
    let original = bump::full(bump::LIB, bump::APP, "app::main")
        .verify("app")
        .unwrap();
    let lib = bump::LIB.replace(
        "unfold Live(p);\n    p.cursor=0usize;\n    fold Live(p);",
        "p.cursor=0usize;",
    );
    let bare = bump::full(&lib, bump::APP, "app::main")
        .verify("app")
        .unwrap();
    assert!(original.is_checked() && !bare.is_checked());
    let f = bare
        .validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "bump::reset")
        .unwrap();
    let trial = restoration::verify(&bare, f.id, &mut LogicBudget::default()).unwrap();
    assert!(trial.preview.is_checked());
    let proposed = trial.preview.validated_unit().unwrap();
    let assembly = |u: &ValidatedVirUnit| {
        let unit = u.resolve().unwrap();
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(unit.runtime())
            .unwrap();
        X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap()
    };
    assert_eq!(
        assembly(original.validated_unit().unwrap()),
        assembly(proposed)
    );
    assert_program_resource_ledger(proposed, 2, Some(12));
}

#[test]
fn bump_migration_and_cancellation_preserve_native_cleanup() {
    for (entry, allocations, order) in bump::CASES {
        let session = bump::full(bump::LIB, bump::APP, entry);
        let analysis = session.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_interpreter_matches_native(entry, unit);
        assert_program_resource_ledger(unit, allocations, Some(order));
    }
}

#[test]
fn opaque_arena_modules_preserve_native_results_and_real_cleanup() {
    arena_matrix::run(|compiler, linked, allocations| {
        let analysis = compiler.analyze("app").unwrap();
        let unit = linked.validated_unit();
        assert_eq!(analysis.frontend().vir(), Some(unit));
        assert_interpreter_matches_native("opaque-arena-modules", unit);
        // A frees its temporary before the owner. B only allocates the owner.
        let order = match allocations {
            2 => 21,
            1 => 1,
            _ => unreachable!(),
        };
        assert_program_resource_ledger(unit, allocations, Some(order));
    });
}

#[test]
fn local_inductive_packages_preserve_native_result_and_real_cleanup() {
    for (name, source, allocations) in [
        (
            "inductive-local",
            include_str!("../spec/cases/verify/inductive-local.nera"),
            1,
        ),
        (
            "inductive-null-endpoint",
            include_str!("../spec/cases/verify/inductive-null-endpoint.nera"),
            1,
        ),
        (
            "inductive-owner-carrier",
            include_str!("../spec/cases/verify/inductive-owner-carrier.nera"),
            4,
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("local inductive profile is admitted");
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn inductive_unknown_tail_call_preserves_native_result_and_real_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-call.nera");
    let output = analyze(&SourceFile::from_text("inductive-call.nera", source));
    let unit = output.vir().expect("unknown-tail call profile is admitted");
    let program = unit.resolve().unwrap();
    assert!(
        nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-call", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_relays_preserve_hidden_tail_and_exact_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-relay.nera");
    let output = analyze(&SourceFile::from_text("inductive-relay.nera", source));
    let unit = output.vir().unwrap();
    let program = unit.resolve().unwrap();
    assert!(
        nera::verify_program(&program, Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-relay", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_segment_preserves_native_links_and_real_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-segment.nera");
    let output = analyze(&SourceFile::from_text("inductive-segment.nera", source));
    let unit = output.vir().expect("segment call profile is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-segment", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_moves_preserve_native_result_and_all_hidden_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-move.nera");
    let output = analyze(&SourceFile::from_text("inductive-move.nera", source));
    let unit = output.vir().expect("closed package moves are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-move", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_borrows_preserve_native_result_and_all_hidden_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-borrow.nera");
    let output = analyze(&SourceFile::from_text("inductive-borrow.nera", source));
    let unit = output.vir().expect("closed package borrows are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-borrow", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_borrow_calls_preserve_native_result_and_all_hidden_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-borrow-call.nera");
    let output = analyze(&SourceFile::from_text("inductive-borrow-call.nera", source));
    let unit = output.vir().expect("closed package borrows are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-borrow-call", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_checked_child_read_preserves_native_result_and_two_allocation_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-tail-read.nera");
    let output = analyze(&SourceFile::from_text("inductive-tail-read.nera", source));
    let unit = output.vir().expect("checked child borrow is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-tail-read", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_checked_child_write_preserves_native_result_and_two_allocation_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-tail-write.nera");
    let output = analyze(&SourceFile::from_text("inductive-tail-write.nera", source));
    let unit = output.vir().expect("checked child borrow is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-tail-write", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_checked_child_open_preserves_native_result_and_four_allocation_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-child-open.nera");
    let output = analyze(&SourceFile::from_text("inductive-child-open.nera", source));
    let unit = output.vir().expect("checked child borrow is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-child-open", unit);
    assert_program_resource_ledger(unit, 4, None);
}

#[test]
fn inductive_branch_close_preserves_both_native_paths_and_complete_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-branch-close.nera");
    for source in [
        source.to_owned(),
        source.replace("let choose=true;", "let choose=false;"),
    ] {
        let output = analyze(&SourceFile::from_text(
            "inductive-branch-close.nera",
            &source,
        ));
        let unit = output.vir().expect("closed branches are admitted");
        assert!(
            nera::verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native("inductive-branch-close", unit);
        assert_program_resource_ledger(unit, 3, None);
    }
}

#[test]
fn inductive_deep_borrow_preserves_native_result_and_three_allocation_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-deep-borrow.nera");
    let output = analyze(&SourceFile::from_text("inductive-deep-borrow.nera", source));
    let unit = output.vir().expect("deep checked borrow is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-deep-borrow", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_checked_raw_borrow_preserves_native_access_and_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-raw-borrow.nera");
    let output = analyze(&SourceFile::from_text("inductive-raw-borrow.nera", source));
    let unit = output.vir().expect("checked raw borrow is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-raw-borrow", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_independent_tail_preserves_native_links_and_complete_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-tail.nera");
    let output = analyze(&SourceFile::from_text("inductive-tail.nera", source));
    let unit = output.vir().expect("anchored tail transfer is admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-tail", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_head_write_restore_preserves_values_and_real_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-write-restore.nera");
    let output = analyze(&SourceFile::from_text(
        "inductive-write-restore.nera",
        source,
    ));
    let unit = output.vir().expect("restored head writes are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-write-restore", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_empty_calls_preserve_uninitialized_endpoint_and_real_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-empty-call.nera");
    let output = analyze(&SourceFile::from_text("inductive-empty-call.nera", source));
    let unit = output
        .vir()
        .expect("empty and nonempty owner calls are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-empty-call", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn inductive_opaque_head_reads_preserve_native_result_and_hidden_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-open.nera");
    let output = analyze(&SourceFile::from_text("inductive-open.nera", source));
    let unit = output
        .vir()
        .expect("guarded opaque head reads are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-open", unit);
    assert_program_resource_ledger(unit, 2, None);
}

#[test]
fn inductive_branches_preserve_native_result_and_all_hidden_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-branch.nera");
    let output = analyze(&SourceFile::from_text("inductive-branch.nera", source));
    let unit = output.vir().expect("closed package branches are admitted");
    assert!(
        nera::verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("inductive-branch", unit);
    assert_program_resource_ledger(unit, 3, None);
}

#[test]
fn own_node_carriers_preserve_native_cleanup_without_following_raw_links() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/own-node-carrier.nera"),
        4,
        None,
    );
    for (body, allocations) in [
        (
            "let a=alloc<Node>(1); let b=alloc<Node>(1); a.value=20; b.value=42; a.next=&raw mut *b; b.next=&raw mut *a; let box=alloc<Box>(1); box.item=a; free(box); let answer=b.value; free(b); return answer;",
            3,
        ),
        (
            "let node=alloc<Node>(1); let box=alloc<Box>(1); box.item=node; free(box); return 42;",
            2,
        ),
    ] {
        assert_resource_ledger(
            &format!(
                "struct Node {{ value:u64,next:ptr<Node>, }} struct Box {{ item:Own<Node>, }} fn main()->u64 {{ {body} }}"
            ),
            allocations,
            None,
        );
    }
}

#[test]
fn resource_exports_and_raw_nodes_preserve_native_execution_and_cleanup() {
    for (name, source, allocations) in [
        (
            "predicate-dynamic-prefix",
            include_str!("../spec/cases/verify/predicate-dynamic-prefix.nera"),
            1,
        ),
        (
            "predicate-prefix-update",
            include_str!("../spec/cases/verify/predicate-prefix-update.nera"),
            1,
        ),
        (
            "predicate-prefix-call",
            include_str!("../spec/cases/verify/predicate-prefix-call.nera"),
            1,
        ),
        (
            "predicate-dynamic-call",
            include_str!("../spec/cases/verify/predicate-dynamic-call.nera"),
            1,
        ),
        (
            "predicate-symbolic-write",
            include_str!("../spec/cases/verify/predicate-symbolic-write.nera"),
            1,
        ),
        (
            "predicate-full-prefix-call",
            include_str!("../spec/cases/verify/predicate-full-prefix-call.nera"),
            1,
        ),
        (
            "predicate-borrow-prefix",
            include_str!("../spec/cases/verify/predicate-borrow-prefix.nera"),
            1,
        ),
        (
            "predicate-owner-borrow",
            include_str!("../spec/cases/verify/predicate-owner-borrow.nera"),
            1,
        ),
        (
            "predicate-arena-encapsulation",
            include_str!("../spec/cases/verify/predicate-arena-encapsulation.nera"),
            1,
        ),
        (
            "predicate-logical-prefix",
            include_str!("../spec/cases/verify/predicate-logical-prefix.nera"),
            1,
        ),
        (
            "predicate-logical-result-field",
            include_str!("../spec/cases/verify/predicate-logical-result-field.nera"),
            1,
        ),
        (
            "predicate-hidden-prefix",
            include_str!("../spec/cases/verify/predicate-hidden-prefix.nera"),
            1,
        ),
        (
            "predicate-correlated-prefix",
            include_str!("../spec/cases/verify/predicate-correlated-prefix.nera"),
            1,
        ),
        (
            "predicate-refold-relations",
            include_str!("../spec/cases/verify/predicate-refold-relations.nera"),
            1,
        ),
        (
            "predicate-opened-argument-equality",
            include_str!("../spec/cases/verify/predicate-opened-argument-equality.nera"),
            1,
        ),
        (
            "predicate-loop-refold",
            include_str!("../spec/cases/verify/predicate-loop-refold.nera"),
            1,
        ),
        (
            "predicate-loop-write",
            include_str!("../spec/cases/verify/predicate-loop-write.nera"),
            1,
        ),
        (
            "predicate-loop-observation",
            include_str!("../spec/cases/verify/predicate-loop-observation.nera"),
            1,
        ),
        (
            "predicate-branch-call",
            include_str!("../spec/cases/verify/predicate-branch-call.nera"),
            1,
        ),
        (
            "predicate-branch-order",
            include_str!("../spec/cases/verify/predicate-branch-order.nera"),
            2,
        ),
        (
            "predicate-branch-witness",
            include_str!("../spec/cases/verify/predicate-branch-witness.nera"),
            1,
        ),
        (
            "predicate-branch-capture",
            include_str!("../spec/cases/verify/predicate-branch-capture.nera"),
            1,
        ),
        (
            "predicate-captured-comparison-type",
            include_str!("../spec/cases/verify/predicate-captured-comparison-type.nera"),
            1,
        ),
        (
            "predicate-opened-mixed-consequences",
            include_str!("../spec/cases/verify/predicate-opened-mixed-consequences.nera"),
            1,
        ),
        (
            "predicate-opened-boolean-consequences",
            include_str!("../spec/cases/verify/predicate-opened-boolean-consequences.nera"),
            1,
        ),
        (
            "predicate-current-affine-facts",
            include_str!("../spec/cases/verify/predicate-current-affine-facts.nera"),
            1,
        ),
        (
            "predicate-opened-current-relations",
            include_str!("../spec/cases/verify/predicate-opened-current-relations.nera"),
            1,
        ),
        (
            "predicate-opened-package-relations",
            include_str!("../spec/cases/verify/predicate-opened-package-relations.nera"),
            2,
        ),
        (
            "predicate-opened-package-boolean",
            include_str!("../spec/cases/verify/predicate-opened-package-boolean.nera"),
            2,
        ),
        (
            "predicate-opened-expression-inputs",
            include_str!("../spec/cases/verify/predicate-opened-expression-inputs.nera"),
            1,
        ),
        (
            "predicate-opened-arithmetic-query",
            include_str!("../spec/cases/verify/predicate-opened-arithmetic-query.nera"),
            1,
        ),
        (
            "predicate-hidden-cursor-source",
            include_str!("../spec/cases/verify/predicate-hidden-cursor-source.nera"),
            1,
        ),
        (
            "predicate-compound-cursor-source",
            include_str!("../spec/cases/verify/predicate-compound-cursor-source.nera"),
            1,
        ),
        (
            "predicate-hidden-cursor-offset",
            include_str!("../spec/cases/verify/predicate-hidden-cursor-offset.nera"),
            1,
        ),
        (
            "predicate-affine-cursor-domain",
            include_str!("../spec/cases/verify/predicate-affine-cursor-domain.nera"),
            1,
        ),
        (
            "predicate-compound-cursor-domain",
            include_str!("../spec/cases/verify/predicate-compound-cursor-domain.nera"),
            1,
        ),
        (
            "predicate-hidden-compound-cursor",
            include_str!("../spec/cases/verify/predicate-hidden-compound-cursor.nera"),
            1,
        ),
        (
            "predicate-current-aggregate-parameter",
            include_str!("../spec/cases/verify/predicate-current-aggregate-parameter.nera"),
            1,
        ),
        (
            "predicate-opened-numeric-models",
            include_str!("../spec/cases/verify/predicate-opened-numeric-models.nera"),
            1,
        ),
        (
            "predicate-opened-joint-numeric",
            include_str!("../spec/cases/verify/predicate-opened-joint-numeric.nera"),
            1,
        ),
        (
            "predicate-opened-joint-guarantees",
            include_str!("../spec/cases/verify/predicate-opened-joint-guarantees.nera"),
            1,
        ),
        (
            "predicate-opened-boolean-query",
            include_str!("../spec/cases/verify/predicate-opened-boolean-query.nera"),
            1,
        ),
        (
            "predicate-branch-boolean-equivalence",
            include_str!("../spec/cases/verify/predicate-branch-boolean-equivalence.nera"),
            1,
        ),
        (
            "predicate-branch-boolean-normalization",
            include_str!("../spec/cases/verify/predicate-branch-boolean-normalization.nera"),
            1,
        ),
        (
            "predicate-branch-boolean-expression",
            include_str!("../spec/cases/verify/predicate-branch-boolean-expression.nera"),
            1,
        ),
        (
            "predicate-loop-boolean-expression",
            include_str!("../spec/cases/verify/predicate-loop-boolean-expression.nera"),
            1,
        ),
        (
            "predicate-branch-dependent-history",
            include_str!("../spec/cases/verify/predicate-branch-dependent-history.nera"),
            1,
        ),
        (
            "predicate-branch-composite-history",
            include_str!("../spec/cases/verify/predicate-branch-composite-history.nera"),
            1,
        ),
        (
            "predicate-branch-history",
            include_str!("../spec/cases/verify/predicate-branch-history.nera"),
            1,
        ),
        (
            "predicate-branch-bool-history",
            include_str!("../spec/cases/verify/predicate-branch-bool-history.nera"),
            1,
        ),
        (
            "predicate-branch-boolean",
            include_str!("../spec/cases/verify/predicate-branch-boolean.nera"),
            1,
        ),
        (
            "predicate-branch-bounds",
            include_str!("../spec/cases/verify/predicate-branch-bounds.nera"),
            1,
        ),
        (
            "predicate-branch-parameter",
            include_str!("../spec/cases/verify/predicate-branch-parameter.nera"),
            1,
        ),
        (
            "predicate-loop-call",
            include_str!("../spec/cases/verify/predicate-loop-call.nera"),
            1,
        ),
        (
            "predicate-loop-parameter",
            include_str!("../spec/cases/verify/predicate-loop-parameter.nera"),
            1,
        ),
        (
            "predicate-loop-expression",
            include_str!("../spec/cases/verify/predicate-loop-expression.nera"),
            1,
        ),
        (
            "predicate-loop-mixed-parameter",
            include_str!("../spec/cases/verify/predicate-loop-mixed-parameter.nera"),
            1,
        ),
        (
            "predicate-loop-difference",
            include_str!("../spec/cases/verify/predicate-loop-difference.nera"),
            1,
        ),
        (
            "predicate-loop-history",
            include_str!("../spec/cases/verify/predicate-loop-history.nera"),
            1,
        ),
        (
            "predicate-loop-boolean",
            include_str!("../spec/cases/verify/predicate-loop-boolean.nera"),
            1,
        ),
        (
            "predicate-loop-comparison",
            include_str!("../spec/cases/verify/predicate-loop-comparison.nera"),
            1,
        ),
        (
            "predicate-loop-zero",
            include_str!("../spec/cases/verify/predicate-loop-zero.nera"),
            1,
        ),
        (
            "predicate-loop-fixed-composite",
            include_str!("../spec/cases/verify/predicate-loop-fixed-composite.nera"),
            1,
        ),
        (
            "predicate-loop-overlapping-history",
            include_str!("../spec/cases/verify/predicate-loop-overlapping-history.nera"),
            1,
        ),
        (
            "predicate-loop-composite-history",
            include_str!("../spec/cases/verify/predicate-loop-composite-history.nera"),
            1,
        ),
        (
            "predicate-loop-prefix",
            include_str!("../spec/cases/verify/predicate-loop-prefix.nera"),
            1,
        ),
        (
            "predicate-opened-affine-loop",
            include_str!("../spec/cases/verify/predicate-opened-affine-loop.nera"),
            1,
        ),
        (
            "predicate-opened-symbolic-loop",
            include_str!("../spec/cases/verify/predicate-opened-symbolic-loop.nera"),
            1,
        ),
        (
            "predicate-opened-loop",
            include_str!("../spec/cases/verify/predicate-opened-loop.nera"),
            1,
        ),
        (
            "predicate-memory-coordinates",
            include_str!("../spec/cases/verify/predicate-memory-coordinates.nera"),
            1,
        ),
        (
            "predicate-logical-result",
            include_str!("../spec/cases/verify/predicate-logical-result.nera"),
            1,
        ),
        (
            "predicate-abstract-existential",
            include_str!("../spec/cases/verify/predicate-abstract-existential.nera"),
            1,
        ),
        (
            "predicate-logical-ensures",
            include_str!("../spec/cases/verify/predicate-logical-ensures.nera"),
            1,
        ),
        (
            "predicate-logical-requires",
            include_str!("../spec/cases/verify/predicate-logical-requires.nera"),
            1,
        ),
        (
            "predicate-logical-arguments",
            include_str!("../spec/cases/verify/predicate-logical-arguments.nera"),
            1,
        ),
        (
            "predicate-opened-witness",
            include_str!("../spec/cases/verify/predicate-opened-witness.nera"),
            1,
        ),
        (
            "predicate-explicit-witness",
            include_str!("../spec/cases/verify/predicate-explicit-witness.nera"),
            1,
        ),
        (
            "predicate-existential",
            include_str!("../spec/cases/verify/predicate-existential.nera"),
            1,
        ),
        (
            "predicate-stored-borrow",
            include_str!("../spec/cases/verify/predicate-stored-borrow.nera"),
            1,
        ),
        (
            "predicate-cursor-parameter",
            include_str!("../spec/cases/verify/predicate-cursor-parameter.nera"),
            1,
        ),
        (
            "predicate-multi-borrow",
            include_str!("../spec/cases/verify/predicate-multi-borrow.nera"),
            2,
        ),
        (
            "predicate-cursor-repeat",
            include_str!("../spec/cases/verify/predicate-cursor-repeat.nera"),
            1,
        ),
        (
            "predicate-cursor-step",
            include_str!("../spec/cases/verify/predicate-cursor-step.nera"),
            1,
        ),
        (
            "predicate-nested-cursor",
            include_str!("../spec/cases/verify/predicate-nested-cursor.nera"),
            1,
        ),
        (
            "predicate-cursor-return",
            include_str!("../spec/cases/verify/predicate-cursor-return.nera"),
            1,
        ),
        (
            "predicate-cursor-increment",
            include_str!("../spec/cases/verify/predicate-cursor-increment.nera"),
            1,
        ),
        (
            "predicate-cursor-observation",
            include_str!("../spec/cases/verify/predicate-cursor-observation.nera"),
            1,
        ),
        (
            "predicate-aggregate-result",
            include_str!("../spec/cases/verify/predicate-aggregate-result.nera"),
            1,
        ),
        (
            "predicate-aggregate-parameter",
            include_str!("../spec/cases/verify/predicate-aggregate-parameter.nera"),
            1,
        ),
        (
            "predicate-group-drop",
            include_str!("../spec/cases/verify/predicate-group-drop.nera"),
            2,
        ),
        (
            "predicate-aggregate-storage",
            include_str!("../spec/cases/verify/predicate-aggregate-storage.nera"),
            2,
        ),
        (
            "predicate-nested-borrow",
            include_str!("../spec/cases/verify/predicate-nested-borrow.nera"),
            1,
        ),
        (
            "predicate-partial-fields",
            include_str!("../spec/cases/verify/predicate-partial-fields.nera"),
            1,
        ),
        (
            "predicate-heap-start",
            include_str!("../spec/cases/verify/predicate-heap-start.nera"),
            1,
        ),
        (
            "predicate-heap-range",
            include_str!("../spec/cases/verify/predicate-heap-range.nera"),
            1,
        ),
        (
            "predicate-heap-prefix",
            include_str!("../spec/cases/verify/predicate-heap-prefix.nera"),
            1,
        ),
        (
            "predicate-returned-view",
            include_str!("../spec/cases/verify/predicate-returned-view.nera"),
            1,
        ),
        (
            "predicate-arena-slice",
            include_str!("../spec/cases/verify/predicate-arena-slice.nera"),
            1,
        ),
        (
            "predicate-in-place",
            include_str!("../spec/cases/verify/predicate-in-place.nera"),
            1,
        ),
        (
            "predicate-borrowed-arena",
            include_str!("../spec/cases/verify/predicate-borrowed-arena.nera"),
            1,
        ),
        (
            "predicate-borrow-calls",
            include_str!("../spec/cases/verify/predicate-borrow-calls.nera"),
            1,
        ),
        (
            "predicate-opaque-arena",
            include_str!("../spec/cases/verify/predicate-opaque-arena.nera"),
            1,
        ),
        (
            "predicate-calls",
            include_str!("../spec/cases/verify/predicate-calls.nera"),
            1,
        ),
        (
            "predicate-owner-abi",
            include_str!("../spec/cases/verify/predicate-owner-abi.nera"),
            1,
        ),
        (
            "predicate-move",
            include_str!("../spec/cases/verify/predicate-move.nera"),
            1,
        ),
        (
            "predicate-storage",
            include_str!("../spec/cases/verify/predicate-storage.nera"),
            1,
        ),
        (
            "resource-export",
            include_str!("../spec/cases/verify/resource-export.nera"),
            1,
        ),
        (
            "raw-node",
            include_str!("../spec/cases/verify/raw-node.nera"),
            3,
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output
            .vir()
            .unwrap_or_else(|| panic!("{:?}", output.issues()));
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn loop_review_fixes_preserve_native_execution_and_cleanup() {
    #[path = "support/loop_review.rs"]
    mod fixture;
    for (source, allocations) in [
        (fixture::MIXED, 0),
        (fixture::FOR_BOUND, 0),
        (fixture::READ_ONLY, 1),
    ] {
        for source in [source.to_owned(), fixture::erase_invariants(source)] {
            let output = analyze(&SourceFile::from_text("loop-review-native.nera", &source));
            let unit = output.vir().unwrap();
            assert_interpreter_matches_native("loop-review", unit);
            assert_program_resource_ledger(unit, allocations, None);
        }
    }
}

#[test]
fn loop_burden_variants_preserve_native_result_and_cleanup() {
    #[path = "support/loop_burden.rs"]
    mod burden;
    for src in burden::variants() {
        let preview = nera::verification::verify_source(
            &SourceFile::from_text("init.nera", &src),
            Default::default(),
        );
        assert!(preview.is_checked());
        assert!(preview.trust_report().unwrap().entries().is_empty());
        let unit = preview.validated_unit().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(58)]
        );
        assert_interpreter_matches_native("loop-burden", unit);
        assert_program_resource_ledger(unit, 1, Some(1));
    }
}

#[test]
fn loop_arena_initialization_and_views_preserve_native_resource_ledger() {
    #[path = "support/loop_arena.rs"]
    mod fixture;
    for (source, allocations) in [
        (fixture::INITIALIZE.to_owned(), 1),
        (fixture::erase_invariants(fixture::INITIALIZE), 1),
        (
            fixture::INITIALIZE.replacen("initialize(6usize)", "initialize(1usize)", 1),
            1,
        ),
        (
            fixture::INITIALIZE.replace("p[i] = 42;", "if i == 3usize { break; } p[i] = 42;"),
            1,
        ),
        (fixture::initialized_update(), 0),
        (fixture::ADJACENT_VIEWS.to_owned(), 1),
        (fixture::capacity_failure(), 0),
    ] {
        let output = analyze(&SourceFile::from_text("loop-arena-native.nera", &source));
        let unit = output.vir().unwrap();
        assert_interpreter_matches_native("loop-arena", unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn loop_contract_composition_matches_native_and_resource_ledger() {
    #[path = "support/loop_composition.rs"]
    mod fixture;
    for app in [
        fixture::APP.to_owned(),
        fixture::erase_invariants(fixture::APP),
    ] {
        let compiler = fixture::session(&app, fixture::OPS);
        assert!(compiler.verify("app").unwrap().is_checked());
        let analysis = compiler.analyze("app").unwrap();
        let unit = analysis.frontend().vir().unwrap();
        assert_interpreter_matches_native("loop-contract-composition", unit);
        assert_program_resource_ledger(unit, 0, None);
    }
}

#[test]
fn inferred_loop_candidates_preserve_native_execution_and_cleanup() {
    for (name, original) in [
        (
            "inferred-initialize",
            include_str!("../spec/cases/verify/loop-initialize-target.nera"),
        ),
        (
            "inferred-update",
            include_str!("../spec/cases/verify/loop-update-target.nera"),
        ),
    ] {
        let source = original
            .lines()
            .filter(|l| !l.trim_start().starts_with("invariant "))
            .collect::<Vec<_>>()
            .join("\n");
        let out = analyze(&SourceFile::from_text(name, &source));
        let unit = out.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native(name, unit);
        assert_resource_ledger(&source, usize::from(name == "inferred-initialize"), None);
    }
}

#[test]
fn structured_loop_control_and_cleanup_match_native() {
    for (name, source) in [
        (
            "nested-for",
            "fn main()->u64 {for i in 0..3 {invariant i<=3;
            for j in 0..4 {invariant j<=4; if j==1 {continue;} if i==2 {break;}}} return 42;}",
        ),
        (
            "loop-loan-cleanup",
            "fn main()->u64 {let mut x=7; for i in 0..3 {invariant i<=3;
            let r=&mut x; *r=42; continue;} return x;}",
        ),
        (
            "loop-owner-return",
            "fn main()->u64 {let p=alloc<u64>(1); *p=42;
            for i in 0..3 {invariant i<=3; if i==1 {return *p;}} return 0;}",
        ),
    ] {
        let out = analyze(&SourceFile::from_text(name, source));
        let unit = out.vir().unwrap();
        let report = verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        assert_interpreter_matches_native(name, unit);
        assert_resource_ledger(source, usize::from(name == "loop-owner-return"), None);
    }
}

#[test]
fn stable_resource_loop_invariants_preserve_native_runtime() {
    for (name, source) in [
        (
            "loop-initialize-invariant",
            include_str!("../spec/cases/verify/loop-initialize-target.nera"),
        ),
        (
            "loop-update-invariant",
            include_str!("../spec/cases/verify/loop-update-target.nera"),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native(name, unit);
    }
}

#[test]
fn scalar_loop_induction_preserves_native_runtime() {
    let source = "fn main()->u64 {return count(42);} fn count(n:u64)->u64 ensures result==n; {let mut i=0; while i<n {invariant i<=n; i=i+1;} return i;}";
    let output = analyze(&SourceFile::from_text("native-loop-induction.nera", source));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("scalar-loop-induction", unit);
}

#[test]
fn source_local_assertions_preserve_native_execution() {
    let output = nera::analyze(&nera::SourceFile::from_text(
        "native-local-assert.nera",
        local_assert::SOURCE,
    ));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("source-local-assert", unit);
}
#[path = "support/spec_memory.rs"]
mod spec_memory;
#[path = "support/spec_separation.rs"]
mod spec_separation;

#[test]
fn checked_spec_exists_preserves_native_execution() {
    let unit = spec_exists::checked_unit().into_validated().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("checked-spec-exists", &unit);
}

#[test]
fn checked_spec_separation_preserves_native_execution() {
    let unit = spec_separation::checked_unit().into_validated().unwrap();
    let resolved = unit.resolve().unwrap();
    assert!(
        verify_program(&resolved, nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(7)]
    );
    assert_interpreter_matches_native("checked-spec-separation", &unit);
}

#[test]
fn checked_spec_memory_preserves_native_execution() {
    let unit = spec_memory::checked_unit().into_validated().unwrap();
    let resolved = unit.resolve().unwrap();
    assert!(
        verify_program(&resolved, nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(7)]
    );
    assert_interpreter_matches_native("checked-spec-memory", &unit);
}

#[test]
fn checked_spec_arithmetic_preserves_native_arena_execution() {
    let unit = spec_arithmetic::unit(8).into_validated().unwrap();
    let resolved = unit.resolve().unwrap();
    assert!(
        verify_program(&resolved, nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(49)]
    );
    assert_interpreter_matches_native("checked-spec-arithmetic", &unit);
}
#[path = "../src/bin/fuzz_support/summary_cases.rs"]
mod summary_cases;

#[path = "support/auto_memory_cases.rs"]
mod auto_memory_cases;

#[path = "support/contract_baseline.rs"]
#[allow(dead_code)] // Arena stays unproved; this native check uses admitted baselines only.
mod contract_baseline;

#[test]
fn contract_baseline_runtime_and_raw_scalar_match_native() {
    for (name, source) in [
        ("contract-scalar-erased", contract_baseline::SCALAR),
        ("contract-cell-erased", contract_baseline::CELL),
    ] {
        let source = contract_baseline::erased(source);
        let output = analyze(&SourceFile::from_text(name, &source));
        let unit = output.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native(name, unit);
        assert_resource_ledger(&source, 0, None);
    }
    let raw = contract_baseline::scalar_unit(1, false)
        .into_validated()
        .unwrap();
    assert!(
        verify_program(&raw.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-raw-scalar", &raw);
}

#[test]
fn entry_contract_snapshots_are_checked_and_erased_by_native() {
    use nera::{
        VirContractPosition, VirSpecClauseId, VirSpecClauseKind, VirSpecClauseOrigin,
        VirSpecSnapshot, VirSpecTerm, VirSpecTermId, VirSpecTermKind, VirSpecType,
    };
    let mut raw = contract_baseline::scalar_unit(1, false);
    let before = raw.clone().into_validated().unwrap();
    let function = VirFunctionId::new(1);
    let origin = raw
        .source_map
        .origin_at(nera::VirLocation::FunctionEntry { function })
        .unwrap()
        .id;
    let clause = VirSpecClauseId::new(raw.specs.clauses().len() as u32);
    for (index, ty, kind) in [
        (
            0,
            VirSpecType::U64,
            VirSpecTermKind::Snapshot(VirSpecSnapshot::EntryParameter { function, slot: 0 }),
        ),
        (
            1,
            VirSpecType::U64,
            VirSpecTermKind::Snapshot(VirSpecSnapshot::Result { function, slot: 0 }),
        ),
        (
            2,
            VirSpecType::Bool,
            VirSpecTermKind::Equal {
                left: VirSpecTermId::new(0),
                right: VirSpecTermId::new(1),
            },
        ),
    ] {
        raw.specs.terms_mut().push(VirSpecTerm {
            id: VirSpecTermId::new(index),
            clause,
            ty,
            kind,
            origin,
        });
    }
    raw.specs
        .add_contract_clause(
            VirContractId::new(1),
            VirContractPosition::Ensures,
            VirSpecClauseOrigin::Explicit { origin },
            VirSpecClauseKind::Logic {
                root: VirSpecTermId::new(2),
            },
        )
        .unwrap();
    let after = raw.into_validated().unwrap();
    assert_eq!(
        before.runtime().stable_dump(),
        after.runtime().stable_dump()
    );
    assert!(
        verify_program(&after.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("entry-contract-snapshot", &after);
}

#[test]
fn pure_source_contracts_share_interpreter_and_native_execution() {
    let output = analyze(&SourceFile::from_text(
        "contract-pure.nera",
        include_str!("../spec/cases/verify/contract-pure.nera"),
    ));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-pure", unit);
}

#[test]
fn heap_contract_observations_preserve_native_execution() {
    let source = include_str!("../spec/cases/verify/contract-memory.nera");
    let output = analyze(&SourceFile::from_text("contract-memory.nera", source));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-memory", unit);
    let plain = source
        .replace(
            "requires *p == 41;",
            &" ".repeat("requires *p == 41;".len()),
        )
        .replace(
            "ensures *p == old(*p) + 1;",
            &" ".repeat("ensures *p == old(*p) + 1;".len()),
        );
    let plain = analyze(&SourceFile::from_text("contract-memory.nera", &plain));
    // Ghost clauses add source-map origins, so numeric origin IDs can move.
    // Preserve every runtime instruction, operand, span and ABI component.
    let without_origin_ids = |dump: String| {
        dump.split_whitespace()
            .map(|token| {
                if token.strip_prefix("origin").is_some_and(|suffix| {
                    !suffix.is_empty() && suffix.bytes().all(|b| b.is_ascii_digit())
                }) {
                    "origin#"
                } else {
                    token
                }
            })
            .collect::<Vec<_>>()
            .join(" ")
    };
    assert_eq!(
        without_origin_ids(unit.runtime().stable_dump()),
        without_origin_ids(plain.vir().unwrap().runtime().stable_dump())
    );
    assert_interpreter_matches_native("contract-memory-erased", plain.vir().unwrap());
}

#[test]
fn arena_contracts_restore_backing_and_match_the_resource_ledger() {
    let source = include_str!("../spec/cases/verify/contract-arena.nera");
    // This pilot uses initialized stack backing, not heap allocation per slice.
    assert_resource_ledger(source, 0, None);
}

#[test]
fn composed_module_contracts_and_erasure_preserve_native_execution() {
    #[path = "support/contract_composition.rs"]
    mod fixture;
    let compiler = fixture::session(&[
        ("app", fixture::APP),
        ("left", fixture::LEFT),
        ("right", fixture::RIGHT),
    ]);
    assert!(compiler.verify("app").unwrap().is_checked());
    let analysis = compiler.analyze("app").unwrap();
    assert_interpreter_matches_native("contract-composition", analysis.frontend().vir().unwrap());
    let erase = |source: &str| {
        source
            .lines()
            .map(|line| {
                if ["requires ", "ensures ", "reads ", "writes "]
                    .iter()
                    .any(|prefix| line.trim_start().starts_with(prefix))
                {
                    " ".repeat(line.len())
                } else {
                    line.to_owned()
                }
            })
            .collect::<Vec<_>>()
            .join("\n")
    };
    let left = erase(fixture::LEFT);
    let right = erase(fixture::RIGHT);
    let plain = fixture::session(&[("app", fixture::APP), ("left", &left), ("right", &right)])
        .analyze("app")
        .unwrap();
    assert_interpreter_matches_native(
        "contract-composition-erased",
        plain.frontend().vir().unwrap(),
    );
}

#[test]
fn recursive_contracts_use_the_ordinary_native_call_path() {
    let source = include_str!("../spec/cases/verify/contract-recursive.nera");
    let output = analyze(&SourceFile::from_text("contract-recursive.nera", source));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-recursive", unit);
}

#[test]
fn frame_contracts_are_erased_before_native_execution() {
    let source = include_str!("../spec/cases/verify/contract-frame.nera");
    let output = analyze(&SourceFile::from_text("contract-frame.nera", source));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-frame", unit);
    let erased = source
        .lines()
        .map(|line| {
            if ["reads ", "writes ", "requires "]
                .iter()
                .any(|p| line.starts_with(p))
            {
                " ".repeat(line.len())
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    let plain = analyze(&SourceFile::from_text("contract-frame.nera", &erased));
    assert_interpreter_matches_native("contract-frame-erased", plain.vir().unwrap());
}

#[test]
fn resource_contracts_preserve_interpreter_and_native_execution() {
    let source = include_str!("../spec/cases/verify/contract-resources.nera");
    let output = analyze(&SourceFile::from_text("contract-resources.nera", source));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("contract-resources", unit);
    let plain = source
        .lines()
        .map(|line| {
            if line.starts_with("requires ") || line.starts_with("ensures ") {
                " ".repeat(line.len())
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    let plain = analyze(&SourceFile::from_text("contract-resources.nera", &plain));
    assert_interpreter_matches_native("contract-resources-erased", plain.vir().unwrap());
}

#[path = "support/protocol_modules.rs"]
mod protocol_modules;

#[test]
fn public_products_execute_only_after_real_reissue_and_link() {
    use nera::{
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    #[path = "support/gate.rs"]
    mod gate;
    let db = |files: &[(&str, &str)]| {
        SourceDatabase::new(
            files
                .iter()
                .map(|(n, s)| SourceInput::new(*n, SourceFile::from_text(format!("{n}.nera"), *s)))
                .collect(),
        )
        .unwrap()
    };
    let issue = |s: &str| {
        CompilerSession::new(db(&[("gate", s)]), Default::default())
            .unwrap()
            .verify_provider("gate")
            .unwrap()
    };
    let old = issue(gate::LIB);
    let alt = gate::alternate();
    let new = issue(&alt);
    for (lib, client, p, order) in [
        (gate::LIB, gate::CLIENT.to_owned(), &old, 12),
        (gate::LIB, gate::split(), &old, 12),
        (&alt, gate::split(), &new, 21),
    ] {
        let a = CompilerSession::modules(db(&[("app", &client)]), Default::default(), "app::main")
            .unwrap()
            .verify_caller("app", &[old.root()])
            .unwrap();
        let full = CompilerSession::modules(
            db(&[("app", &client), ("gate", lib)]),
            Default::default(),
            "app::main",
        )
        .unwrap();
        let link = full.link_application(&a, &[], &[p]).unwrap();
        assert_program_resource_ledger(link.validated_unit(), 2, Some(order));
    }
}

#[test]
fn migrated_module_abis_execute_the_real_computation_and_cleanup() {
    use nera::{
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    use protocol_modules::*;
    // Execute the real closed sources, not the verification-only caller.
    for (lib, src, client, n, order) in [
        ("batch", batch(), BATCH, 7, 4_653_217),
        ("index", index(true), INDEX, 4, 4321),
        ("sharing", sharing(), SHARING, 14, 0x0034_68a9_b5dc_7e21),
    ] {
        let files = [(lib, src.as_str()), ("app", client)].map(|(name, text)| {
            SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
        });
        let s = CompilerSession::modules(
            SourceDatabase::new(files.into()).unwrap(),
            Default::default(),
            "app::main",
        )
        .unwrap();
        let preview = s.verify("app").unwrap();
        assert!(preview.is_checked());
        let unit = preview.validated_unit().unwrap();
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_program_resource_ledger(unit, n, Some(order));
    }
}

#[test]
fn multifile_spec_origins_preserve_native_execution() {
    use nera::session::CompilerSession;
    use nera::source::{SourceDatabase, SourceInput};
    let inputs = [
        (
            "app",
            "module app; use lib::answer; fn main()->u64 {assert true; return answer();}",
        ),
        (
            "lib",
            "module lib; pub fn answer()->u64 {let x=42; assert x == 42; return x;}",
        ),
    ]
    .into_iter()
    .map(|(name, text)| SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text)))
    .collect();
    let session = CompilerSession::modules(
        SourceDatabase::new(inputs).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let analysis = session.analyze("app").unwrap();
    assert!(session.verify("app").unwrap().is_checked());
    assert_interpreter_matches_native("multifile-spec-origins", analysis.frontend().vir().unwrap());
}

#[test]
fn ordinary_memory_corpus_matches_native_and_independent_resource_ledgers() {
    for case in auto_memory_cases::cases() {
        assert_resource_ledger(&case.source, case.allocations, None);
    }
}

#[test]
fn summary_acceptance_compositions_match_native_and_branch_release_ledgers() {
    for family in 0..4 {
        for entropy in [0, 3] {
            let allocations = if family == 2 {
                if entropy & 1 == 0 { 1 } else { 2 }
            } else {
                0
            };
            assert_resource_ledger(&summary_cases::source(family, entropy), allocations, None);
        }
    }
}

#[test]
fn summary_baseline_wrappers_and_mutual_recursion_preserve_native_resource_ledger() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/summary-baseline.nera"),
        1,
        None,
    );
}

#[test]
fn closed_summary_calls_preserve_native_results_and_two_fresh_lifetimes() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/summary-calls.nera"),
        2,
        None,
    );
}

#[test]
fn conditional_summary_owner_identity_and_replacement_free_exactly_once() {
    let source = include_str!("../spec/cases/verify/summary-conditional-payload.nera");
    assert_resource_ledger(source, 1, None);
    assert_resource_ledger(&source.replace("run(true)", "run(false)"), 2, None);
}

#[test]
fn recursive_summary_components_preserve_native_values_and_exact_owner_release() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/summary-recursive.nera"),
        3,
        None,
    );
}

#[test]
fn provenance_acceptance_families_match_native_with_exact_release_ledgers() {
    for family in 0..provenance_cases::POSITIVE_COUNT {
        for entropy in [0, 3] {
            let allocations = match family {
                1 => entropy as usize % 4 + 1,
                4 => 1,
                _ => 0,
            };
            assert_resource_ledger(
                &provenance_cases::source(family, entropy),
                allocations,
                None,
            );
        }
    }
}

#[test]
fn provenance_byte_address_baseline_matches_native_and_frees_once() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/provenance-baseline.nera"),
        1,
        None,
    );
}

#[test]
fn provenance_nested_subobjects_match_native_and_free_only_the_root() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/provenance-schema.nera"),
        1,
        None,
    );
}

#[test]
fn repeated_allocation_instances_match_native_with_exact_resource_ledger() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/provenance-instance.nera"),
        13,
        None,
    );
}

#[test]
fn raw_address_formation_matches_native_without_adding_owners() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/raw-address.nera"),
        1,
        None,
    );
}

#[test]
fn subobject_offsets_and_one_past_match_native_without_extra_allocations() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/pointer-domain.nera"),
        1,
        None,
    );
}

#[test]
fn pointer_comparisons_and_byte_distance_match_native() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/pointer-comparison.nera"),
        0,
        None,
    );
}

#[test]
fn cfg_loop_and_borrowed_call_provenance_match_native() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/provenance-flow.nera"),
        0,
        None,
    );
}

#[test]
fn address_model_stack_arguments_empty_results_and_fresh_heaps_match_native() {
    for condition in ["true", "false"] {
        let source = include_str!("../spec/cases/verify/native-address-model.nera")
            .replace("return true;", &format!("return {condition};"));
        assert_resource_ledger(&source, 3, Some(123));
    }
}

#[test]
fn deferred_local_initialization_matches_interpreter_and_native() {
    for (name, source) in [
        (
            "deferred-scalar",
            "fn main() -> u64 { let mut v: u64; if choose() { v = 1; }
          v = 42; return v; } fn choose() -> bool { return false; }",
        ),
        (
            "deferred-padded",
            "struct S { flag: bool, word: u64, }
          fn main() -> u64 { let mut v: S; v.flag = true; v.word = 42;
          let r = &v; return r.word; }",
        ),
        (
            "deferred-partial-replace",
            "fn main() -> u64 { let mut v: [u64; 2]; v[0] = 9;
          v = [40, 2]; v = v; return v[0] + v[1]; }",
        ),
        (
            "deferred-loop",
            "fn main() -> u64 { let mut count = 0; while count < 2 {
          let mut v: u64; v = count; count = v + 1; } return count; }",
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        assert_eq!(
            output.status(),
            FrontendStatus::AcceptedProposal,
            "{name}: {:?}",
            output.issues()
        );
        let program = output.vir().unwrap();
        assert!(
            verify_program(
                &program.resolve().unwrap(),
                nera::CfgAnalysisConfig::default()
            )
            .unwrap()
            .is_memory_checked_core0()
        );
        assert_interpreter_matches_native(name, program);
    }
}

#[test]
fn typed_field_and_index_addresses_match_interpreter_and_native() {
    let program = address_program::validated();
    assert_interpreter_matches_native("typed-address", &program);
}

#[test]
fn evaluated_symbolic_footprint_matches_native_and_interpreter() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/symbolic-footprint.nera"),
        0,
        None,
    );
}

#[test]
fn unknown_length_slice_checks_match_native_and_interpreter() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/relation-bounds.nera"),
        0,
        None,
    );
}

#[test]
fn loop_prefix_and_recursive_slice_calls_match_native_and_interpreter() {
    let source = include_str!("../spec/cases/verify/relation-composition.nera");
    let heap = source
        .replace("let mut a: [u64; 4];", "let a = alloc<[u64; 4]>(1);")
        .replace("&mut a[..n]", "&mut *a[..n]");
    assert_resource_ledger(&heap, 1, None);
}

#[test]
fn heap_prefix_three_children_and_calls_restore_and_free_exactly_once() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/relation-acceptance.nera"),
        1,
        None,
    );
}

#[test]
fn two_live_dynamic_element_loans_match_native_and_interpreter() {
    let source = include_str!("../spec/cases/verify/disjoint-elements.nera").replace(
        "update(0usize, 2usize)",
        "update(0usize, 2usize) + update(3usize, 1usize)",
    );
    assert_resource_ledger(&source, 0, None);
}

#[test]
fn checked_raw_borrow_offsets_and_field_loads_match_native() {
    for source in [
        "fn main()->u64 { let p=alloc<u64>(2); let address=p+8; *address=42; let r=&mut *address; let n=*r; free(p); return n; }",
        "struct Holder { address:ptr<u64>, } fn main()->u64 { let p=alloc<u64>(1); *p=42; let h=Holder { address:&raw mut *p }; let address=h.address; let r=&mut *address; let n=*r; free(p); return n; }",
    ] {
        let output = analyze(&SourceFile::from_text("checked-raw-borrow.nera", source));
        let unit = output.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native("checked-raw-borrow", unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn spec_arena_source_baseline_preserves_native_storage_and_release_ledger() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/spec-arena-baseline.nera"),
        0,
        None,
    );
}

#[test]
fn spec_local_arena_preserves_native_storage_and_release_ledger() {
    let source = include_str!("../spec/cases/verify/spec-arena-local.nera");
    let output = nera::analyze(&nera::SourceFile::from_text(
        "native-local-arena.nera",
        source,
    ));
    let unit = output.vir().unwrap();
    assert!(
        verify_program(&unit.resolve().unwrap(), nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_interpreter_matches_native("spec-local-arena", unit);
    assert_resource_ledger(source, 0, None);
}

#[test]
fn resource_assertion_schema_is_erased_by_interpreter_and_native() {
    use nera::{
        SpecAccess, SpecAssertionKind as A, SpecMemoryClaim, VirLocation, VirSpecAssertion,
        VirSpecAssertionId, VirSpecClause, VirSpecClauseId, VirSpecClauseKind, VirSpecClauseOrigin,
        VirSpecClauseOwner, VirSpecLocation, VirSpecProve, VirSpecProveId, VirSpecSnapshot,
        VirSpecTerm, VirSpecTermId, VirSpecTermKind, VirSpecType,
    };
    let mut unit = spec_arena::unit(1, 3, spec_arena::Mutation::None);
    let plain = unit.clone().into_validated().unwrap();
    let function = VirFunctionId::new(1);
    let point = VirLocation::Instruction {
        function,
        block: VirBlockId::new(0),
        ordinal: 1,
    };
    let origin = unit.source_map.origin_at(point).unwrap().id;
    let clause = VirSpecClauseId::new(unit.specs.clauses().len() as u32);
    for (id, value) in [(0, 0), (1, 8)] {
        unit.specs.terms_mut().push(VirSpecTerm {
            id: VirSpecTermId::new(id),
            clause,
            ty: VirSpecType::U64,
            kind: VirSpecTermKind::U64(value),
            origin,
        });
    }
    let snapshot = VirSpecSnapshot::Value {
        function,
        value: VirValueId::new(3),
    };
    unit.specs.assertions_mut().push(VirSpecAssertion {
        id: VirSpecAssertionId::new(0),
        clause,
        kind: A::Permission(SpecMemoryClaim {
            pointer: snapshot,
            authority: VirSpecSnapshot::Value {
                function,
                value: VirValueId::new(4),
            },
            start_bytes: VirSpecTermId::new(0),
            end_bytes: VirSpecTermId::new(1),
            layout: nera::VirMemoryAccess::core_u64(),
            access: SpecAccess::Write,
        }),
        origin,
    });
    let location = VirSpecLocation::Runtime(point);
    unit.specs.clauses_mut().push(VirSpecClause {
        id: clause,
        owner: VirSpecClauseOwner::Prove(VirSpecProveId::new(0)),
        location,
        origin: VirSpecClauseOrigin::Explicit { origin },
        kind: VirSpecClauseKind::Assertion {
            root: VirSpecAssertionId::new(0),
        },
    });
    unit.specs.proves_mut().push(VirSpecProve {
        id: VirSpecProveId::new(0),
        function,
        location,
        clause,
        origin,
    });
    let mut premature = unit.clone();
    let mut forged = unit.clone();
    if let A::Permission(memory) = &mut forged.specs.assertions_mut()[0].kind {
        memory.authority = snapshot;
    }
    assert!(
        forged.validate().is_err(),
        "a pointer is not permission authority"
    );
    let before_allocation = VirSpecLocation::Runtime(VirLocation::Instruction {
        function,
        block: VirBlockId::new(0),
        ordinal: 0,
    });
    premature.specs.clauses_mut()[clause.get() as usize].location = before_allocation;
    premature.specs.proves_mut()[0].location = before_allocation;
    assert!(
        premature.validate().is_err(),
        "pointer cannot be observed before its definition"
    );
    let unit = unit.into_validated().unwrap();
    assert_eq!(unit.runtime().stable_dump(), plain.runtime().stable_dump());
    let resolved = unit.resolve().unwrap();
    assert!(
        verify_program(&resolved, nera::CfgAnalysisConfig::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(49)]
    );
    assert_interpreter_matches_native("resource-assertion-erasure", &unit);
}

#[test]
fn sibling_slices_and_parameter_reborrows_match_native_and_interpreter() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/sibling-parameters.nera"),
        0,
        None,
    );
    for mid in [0, 4] {
        let source = format!(
            "fn main() -> u64 {{ return edit({mid}usize); }}
            fn edit(mid: usize) -> u64 {{ let mut a=[1,2,3,4]; if mid <= len(a) {{
            let p=&mut a[..]; let l=&mut p[..mid]; let r=&mut p[mid..];
            let size=len(l)+len(r); p[0]=42; return p[0]; }} return 0; }}"
        );
        assert_resource_ledger(&source, 0, None);
    }
}

#[test]
fn strided_regions_and_chunks_match_interpreter_and_native() {
    let grid = include_str!("../spec/cases/verify/strided-regions.nera");
    assert_resource_ledger(grid, 0, None);
    assert_resource_ledger(
        &grid.replace(
            "edit(0usize, 1usize, 1usize, 2usize)",
            "edit(2usize, 0usize, 3usize, 1usize)",
        ),
        0,
        None,
    );
    assert_resource_ledger(
        include_str!("../spec/cases/verify/strided-chunks.nera"),
        0,
        None,
    );
}

#[test]
fn partial_refill_native_releases_each_allocation_exactly_once() {
    let cases = [
        ("struct Inner { owner: Own<u64>, word: u64, } struct Outer { nested: Inner, sibling: Own<u64>, }
          fn main() -> u64 { let a = alloc<u64>(1); *a = 42; let b = alloc<u64>(1); *b = 2;
          let v = Outer { nested: Inner { owner: a, word: 9 }, sibling: b };
          let moved = v.nested; let answer = moved.owner; return *answer; }", 2),
        ("struct Inner { owner: Own<u64>, word: u64, } struct Outer { nested: Inner, sibling: Own<u64>, }
          fn main() -> u64 { let a = alloc<u64>(1); *a = 1; let b = alloc<u64>(1); *b = 2;
          let mut v = Outer { nested: Inner { owner: a, word: 9 }, sibling: b };
          let c = alloc<u64>(1); *c = 42; v.nested = Inner { owner: c, word: 0 };
          v = v; let answer = v.nested.owner; return *answer; }", 3),
    ];
    for (source, allocations) in cases {
        assert_resource_ledger(source, allocations, None);
    }
}

#[test]
fn private_protocol_erasure_preserves_machine_code_and_both_real_releases() {
    let src = include_str!("support/source-protocol.nera");
    let a = src.find("protocol Gate").unwrap();
    let z = src.find("fn main").unwrap();
    let bare = format!("{}{}", &src[..a], &src[z..]);
    let compile = |s: &str| {
        let output = analyze(&SourceFile::from_text("local.nera", s));
        let unit = output.vir().unwrap().resolve().unwrap();
        let checked = verify_program(&unit, Default::default()).unwrap();
        assert!(checked.is_memory_checked_core0());
        assert_eq!(checked.local_protocol().is_some(), s == src);
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(unit.runtime())
            .unwrap();
        let asm = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
        assert_eq!(run_resource_ledger(&asm, 2, Some(12)), 42);
        asm
    };
    assert_eq!(compile(src), compile(&bare));
}

#[test]
fn protocol_loop_preserves_the_held_fragment_until_either_cleanup_path() {
    let s = include_str!("support/protocol-loop.nera");
    for bound in [0, 4, 1000] {
        let src = s.replace("i<1000", &format!("i<{bound}"));
        assert_resource_ledger(&src, 2, Some(12));
    }
}

fn assert_resource_ledger(source: &str, allocations: usize, order: Option<u64>) {
    let output = analyze(&SourceFile::from_text("resource-ledger.nera", source));
    assert_eq!(
        output.status(),
        FrontendStatus::AcceptedProposal,
        "{:?}",
        output.issues()
    );
    assert_program_resource_ledger(output.vir().unwrap(), allocations, order);
}

fn assert_program_resource_ledger(
    program: &ValidatedVirUnit,
    allocations: usize,
    order: Option<u64>,
) {
    let resolved = program.resolve().unwrap();
    let verification = verify_program(&resolved, nera::CfgAnalysisConfig::default()).unwrap();
    assert!(
        verification.is_memory_checked_core0(),
        "{:?}",
        verification.diagnostics()
    );
    let expected = exact_process_status(interpret(resolved.runtime()).unwrap().values());
    let machine = X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(resolved.runtime())
        .unwrap();
    let assembly = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
    assert_eq!(run_resource_ledger(&assembly, allocations, order), expected);
    let omitted = assembly.replace("call free@PLT", "nop");
    assert_eq!(
        run_resource_ledger(&omitted, allocations, order),
        if allocations > 0 { 122 } else { expected }
    );
}

fn run_resource_ledger(assembly: &str, allocations: usize, order: Option<u64>) -> i32 {
    let artifact = NativeArtifact::create("resource-ledger");
    let asm = artifact.directory.join("program.s");
    std::fs::write(&asm, assembly).unwrap();
    let mut command = Command::new("cc");
    command.arg(format!("-DEXPECTED_ALLOCATIONS={allocations}"));
    if let Some(order) = order {
        command.arg(format!("-DEXPECTED_RELEASE_ORDER={order}"));
    }
    let build = command
        .args([
            "-no-pie",
            "-std=c11",
            "-Wl,--wrap=aligned_alloc",
            "-Wl,--wrap=free",
        ])
        .arg(&asm)
        .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/support/count_resource.c"))
        .arg("-o")
        .arg(artifact.executable())
        .output()
        .unwrap();
    std::fs::remove_file(&asm).unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    Command::new(artifact.executable())
        .status()
        .unwrap()
        .code()
        .expect("ledger process terminated by signal")
}

#[test]
fn partial_construction_native_cleanup_is_exact_and_ordered() {
    for condition in ["true", "false"] {
        let source = include_str!("../spec/cases/verify/partial-construction.nera")
            .replace("return true;", &format!("return {condition};"));
        assert_resource_ledger(&source, 1, Some(1));
    }
    assert_resource_ledger(
        include_str!("../spec/cases/verify/partial-construction-loop.nera"),
        2,
        Some(12),
    );
    assert_resource_ledger(
        "struct Pair { left: Own<u64>, right: Own<u64>, }
        fn main() -> u64 { let mut value: Pair; return 42; }",
        0,
        Some(0),
    );
    assert_resource_ledger(
        "struct Pair { left: Own<u64>, right: Own<u64>, }
        fn main() -> u64 { let mut value: Pair;
        let right = alloc<u64>(1); *right = 1; value.right = right;
        let left = alloc<u64>(1); *left = 2; value.left = left; return 42; }",
        2,
        Some(21),
    );
    assert_resource_ledger(
        "struct Slot { value: Own<u64>, }
        fn main() -> u64 { let mut value: Slot; let a = alloc<u64>(1); *a = 1;
        value.value = a; let moved = value; let b = alloc<u64>(1); *b = 42;
        value.value = b; return 42; }",
        2,
        Some(12),
    );
}

#[test]
fn enum_partial_construction_native_cleanup_matches_presence_and_order() {
    for present in [false, true] {
        let program = enum_construction_program::partial_unit(present)
            .into_validated()
            .unwrap();
        assert_program_resource_ledger(&program, usize::from(present), None);
    }
    let source = include_str!("../spec/cases/verify/enum-partial-construction.nera");
    assert_resource_ledger(source, 2, Some(21));
    assert_resource_ledger(
        &source.replace("    match packet", "    packet = packet;\n    match packet"),
        2,
        Some(21),
    );
    assert_resource_ledger(&source.replace("packet = Packet::Empty;", ""), 2, Some(12));
    assert_resource_ledger(
        "enum Item { Empty, Full(Own<u64>), }
      fn main() -> u64 { let a = alloc<u64>(1); *a = 1; let b = alloc<u64>(1); *b = 42;
      let mut value = Item::Full(a); value = Item::Full(b); value = Item::Empty; return 42; }",
        2,
        Some(12),
    );
}

#[test]
fn recursive_local_storage_matches_interpreter_and_native() {
    let program = local_storage_program::recursive_program();
    assert_interpreter_matches_native("recursive-local-storage", &program);
}

#[test]
fn heap_construction_releases_present_inner_payloads_before_outer_storage() {
    let source = include_str!("../spec/cases/verify/heap-construction.nera");
    assert_resource_ledger(source, 2, Some(21));
    assert_resource_ledger(&source.replace("free(storage);", ""), 2, Some(21));
    assert_resource_ledger(
        include_str!("../spec/cases/verify/heap-enum-construction.nera"),
        3,
        Some(231),
    );
    for body in [
        "",
        "*p = Item::Empty;",
        "let a = alloc<u64>(1); *a = 42; *p = Item::Full(a); let moved = *p;",
    ] {
        let allocations = if body.contains("alloc") { 2 } else { 1 };
        let order = if allocations == 2 { 12 } else { 1 };
        assert_resource_ledger(
            &format!(
                "enum Item {{ Empty, Full(Own<u64>), }} fn main() -> u64 {{ let p = alloc<Item>(1); {body} free(p); return 42; }}"
            ),
            allocations,
            Some(order),
        );
    }
    assert_resource_ledger(
        "struct Slot { owner: Own<u64>, word: u64, } fn main() -> u64 {
        let p = alloc<Slot>(1); let a = alloc<u64>(1); *a = 1; p.owner = a; p.word = 1;
        let moved = *p; let b = alloc<u64>(1); *b = 42; p.owner = b; free(p); return 42; }",
        3,
        Some(312),
    );
}

#[test]
fn loop_initialization_matches_native_and_preserves_resource_cleanup() {
    assert_resource_ledger(
        "fn main() -> u64 { let p = alloc<[u64; 64]>(1);
        for i in 2usize..64usize { p[i] = 42; }
        let answer = p[63]; free(p); return answer; }",
        1,
        Some(1),
    );
    assert_resource_ledger(
        include_str!("../spec/cases/verify/loop-initialization.nera"),
        0,
        None,
    );
    for body in [
        "for i in 0usize..8usize { p[i] = 42; } let whole = *p;",
        "let mut i = 0usize; while i < 8usize { p[i] = 42; i = i + 1usize; } let whole = *p;",
        "for i in 0usize..8usize { p[i] = 42; break; }",
    ] {
        assert_resource_ledger(
            &format!(
                "fn main() -> u64 {{ let p = alloc<[u64; 8]>(1); {body} let answer = p[0]; free(p); return answer; }}"
            ),
            1,
            Some(1),
        );
    }
    assert_resource_ledger("struct Batch { words: [u64; 8], owner: Own<u64>, }
        fn main() -> u64 { let p = alloc<Batch>(1); let a = alloc<u64>(1); *a = 1; p.owner = a;
        for i in 0usize..8usize { p.words[i] = 42; } let answer = p.words[7]; free(p); return answer; }", 2, Some(21));
}

#[test]
fn initialization_interfaces_preserve_values_padding_and_exact_cleanup() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/initialization-interfaces.nera"),
        0,
        None,
    );
    let owning = include_str!("../spec/cases/verify/initialization-interfaces-owning.nera");
    assert_resource_ledger(owning, 1, Some(1));
    assert_resource_ledger(
        &owning.replace("repair(p, true)", "repair(p, false)"),
        1,
        Some(1),
    );
    assert_resource_ledger("fn main() -> u64 { let p = alloc<[u64; 4]>(1);
      for i in 0usize..4usize { p[i] = 42; } let values = pass(*p, false); free(p); return values[3]; }
      fn pass(values: [u64; 4], stop: bool) -> [u64; 4] { if stop { return values; } return pass(values, true); }", 1, Some(1));
}

#[test]
fn initialization_acceptance_combines_calls_heap_loops_and_partial_cleanup() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/initialization-acceptance.nera"),
        8,
        None,
    );
}

#[test]
fn relation_evidence_baseline_does_not_change_native_execution() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/relation-baseline.nera"),
        0,
        None,
    );
}

#[test]
fn local_difference_query_matches_interpreter_and_native() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/difference-local.nera"),
        0,
        None,
    );
}

#[test]
fn cfg_difference_join_matches_interpreter_and_native() {
    assert_resource_ledger(
        include_str!("../spec/cases/verify/relation-cfg.nera"),
        0,
        None,
    );
}

#[test]
fn reference_refill_matches_interpreter_and_native() {
    for source in [
        "struct Slot { value: &u64, } fn main() -> u64 { let left = 20; let right = 22;
          let mut v = Slot { value: &left }; let alias = v.value; v.value = &right;
          v = v; let copy = v; let value = copy.value; return *alias + *value; }",
        "struct Inner { value: &mut u64, word: u64, } struct Outer { nested: Inner, sibling: u64, }
          fn main() -> u64 { let mut word = 40;
          let mut v = Outer { nested: Inner { value: &mut word, word: 2 }, sibling: 9 };
          let moved = v.nested; v.nested = moved; v = v;
          let reference = v.nested.value; return *reference + v.nested.word; }",
    ] {
        let output = analyze(&SourceFile::from_text("reference-refill.nera", source));
        assert_eq!(output.status(), FrontendStatus::AcceptedProposal);
        let vir = output.vir().unwrap();
        assert!(
            verify_program(&vir.resolve().unwrap(), nera::CfgAnalysisConfig::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native("reference-refill", vir);
    }
}

#[test]
fn object_effects_match_interpreter_and_native_processes() {
    for (name, program) in [
        (
            "object-record-copy",
            object_effect_program::validated_record(nera::VirObjectSourceMode::Copy),
        ),
        (
            "object-record-move",
            object_effect_program::validated_record(nera::VirObjectSourceMode::Move),
        ),
        (
            "object-enum-copy",
            object_effect_program::validated_enum(nera::VirObjectSourceMode::Copy),
        ),
        (
            "object-enum-move",
            object_effect_program::validated_enum(nera::VirObjectSourceMode::Move),
        ),
    ] {
        assert_interpreter_matches_native(name, &program);
    }
}

#[test]
fn owning_resource_move_matches_interpreter_and_native_processes() {
    let program = resource_payload_program::validated();
    let resolved = program
        .resolve()
        .expect("resource payload fixture resolves");
    let analysis = nera::analyze_function_cfg(&resolved, VirFunctionId::new(0))
        .expect("resource payload verification converges");
    assert!(analysis.all_obligations_proven());
    assert_interpreter_matches_native("owning-resource-move", &program);
}

#[test]
fn slice_range_matches_interpreter_and_native_processes() {
    assert_interpreter_matches_native("slice-range", &slice_program::validated());
}

#[test]
fn safe_source_corpus_matches_interpreter_and_native() {
    for (name, source) in [
        (
            "memory",
            include_bytes!("../spec/cases/vir/memory.nera").as_slice(),
        ),
        (
            "unit",
            include_bytes!("../spec/cases/vir/unit.nera").as_slice(),
        ),
        (
            "structured-control-flow",
            include_bytes!("../spec/cases/control-flow/structured.nera").as_slice(),
        ),
        (
            "while-control-flow",
            include_bytes!("../spec/cases/control-flow/while.nera").as_slice(),
        ),
        (
            "nested-loop-control-flow",
            include_bytes!("../spec/cases/control-flow/nested-loop.nera").as_slice(),
        ),
        (
            "for-range-control-flow",
            include_bytes!("../spec/cases/control-flow/for-range.nera").as_slice(),
        ),
        (
            "match-control-flow",
            include_bytes!("../spec/cases/control-flow/match.nera").as_slice(),
        ),
        (
            "direct-call",
            include_bytes!("../spec/cases/control-flow/direct-call.nera").as_slice(),
        ),
        (
            "recursive-call",
            include_bytes!("../spec/cases/control-flow/recursive-call.nera").as_slice(),
        ),
        (
            "recursive-owned-call",
            include_bytes!("../spec/cases/control-flow/recursive-owned-call.nera").as_slice(),
        ),
        (
            "owned-call",
            include_bytes!("../spec/cases/control-flow/owned-call.nera").as_slice(),
        ),
        (
            "aggregate-surface",
            include_bytes!("../spec/cases/aggregate/surface.nera").as_slice(),
        ),
        (
            "aggregate-dynamic-object",
            include_bytes!("../spec/cases/aggregate/dynamic-object.nera").as_slice(),
        ),
        (
            "aggregate-bounded-dynamic-object",
            include_bytes!("../spec/cases/aggregate/bounded-dynamic-object.nera").as_slice(),
        ),
        (
            "aggregate-abi-direct",
            include_bytes!("../spec/cases/aggregate/abi-direct.nera").as_slice(),
        ),
        (
            "aggregate-abi-indirect",
            include_bytes!("../spec/cases/aggregate/abi-indirect.nera").as_slice(),
        ),
        (
            "aggregate-abi-recursive",
            include_bytes!("../spec/cases/aggregate/abi-recursive.nera").as_slice(),
        ),
        (
            "aggregate-abi-register-stack",
            include_bytes!("../spec/cases/aggregate/abi-register-stack.nera").as_slice(),
        ),
        (
            "enum-surface",
            include_bytes!("../spec/cases/aggregate/enum-surface.nera").as_slice(),
        ),
        (
            "enum-switch",
            include_bytes!("../spec/cases/aggregate/enum-switch.nera").as_slice(),
        ),
        (
            "aggregate-copy-move",
            include_bytes!("../spec/cases/aggregate/copy-move.nera").as_slice(),
        ),
        (
            "aggregate-pattern-move",
            include_bytes!("../spec/cases/aggregate/pattern-move.nera").as_slice(),
        ),
        (
            "aggregate-owning-abi",
            include_bytes!("../spec/cases/aggregate/owning-abi.nera").as_slice(),
        ),
        (
            "stage7-resource-acceptance",
            include_bytes!("../spec/cases/verify/resource-acceptance.nera").as_slice(),
        ),
        (
            "stage7-local-shared-borrow",
            include_bytes!("../spec/cases/verify/local-shared-borrow.nera").as_slice(),
        ),
        (
            "stage7-local-mutable-borrow",
            include_bytes!("../spec/cases/verify/local-mutable-borrow.nera").as_slice(),
        ),
        (
            "stage7-local-reborrow",
            include_bytes!("../spec/cases/verify/local-reborrow.nera").as_slice(),
        ),
        (
            "stage7-local-nll",
            include_bytes!("../spec/cases/verify/local-nll.nera").as_slice(),
        ),
        (
            "stage7-guarded-loan-cfg",
            include_bytes!("../spec/cases/verify/guarded-loan-cfg.nera").as_slice(),
        ),
        (
            "stage7-reference-aggregate",
            include_bytes!("../spec/cases/verify/reference-aggregate.nera").as_slice(),
        ),
        (
            "stage7-safe-slice",
            include_bytes!("../spec/cases/verify/safe-slice.nera").as_slice(),
        ),
        (
            "stage7-borrow-calls",
            include_bytes!("../spec/cases/verify/borrow-calls.nera").as_slice(),
        ),
        (
            "stage7-borrow-acceptance",
            include_bytes!("../spec/cases/verify/borrow-acceptance.nera").as_slice(),
        ),
        (
            "stage7-runtime-semantics",
            include_bytes!("../spec/cases/verify/runtime-semantics.nera").as_slice(),
        ),
    ] {
        let output = analyze(&SourceFile::new(format!("{name}.nera"), source));
        assert_eq!(
            output.status(),
            FrontendStatus::AcceptedProposal,
            "{name} frontend issues: {:?}",
            output.issues()
        );
        let program = output.vir().expect("accepted source corpus has VIR");
        if matches!(
            name,
            "stage7-resource-acceptance"
                | "stage7-local-shared-borrow"
                | "stage7-local-mutable-borrow"
                | "stage7-local-reborrow"
                | "stage7-local-nll"
                | "stage7-guarded-loan-cfg"
                | "stage7-reference-aggregate"
                | "stage7-safe-slice"
                | "stage7-borrow-calls"
                | "stage7-borrow-acceptance"
                | "stage7-runtime-semantics"
        ) {
            let resolved = program.resolve().expect("checked stage 7 source resolves");
            let verification = verify_program(&resolved, nera::CfgAnalysisConfig::default())
                .expect("stage 7 verification converges");
            assert!(
                verification.is_memory_checked_core0(),
                "{name}: the stage 7 native differential must first be verified: {:?}",
                verification.diagnostics()
            );
        }
        assert_interpreter_matches_native(name, program);
    }
}

#[test]
fn complete_vir_v0_program_matches_native_on_both_cfg_arms() {
    let then_program = complete_program(VirIntegerPredicate::Equal);
    assert_complete_runtime_coverage(&then_program);
    let then_program = then_program
        .into_validated()
        .expect("complete then-arm VIR is structurally valid");
    assert_permission_values_are_erased(&then_program);
    assert_interpreter_matches_native("complete-then", &then_program);

    let else_program = complete_program(VirIntegerPredicate::NotEqual);
    assert_complete_runtime_coverage(&else_program);
    let else_program = else_program
        .into_validated()
        .expect("complete else-arm VIR is structurally valid");
    assert_permission_values_are_erased(&else_program);
    assert_interpreter_matches_native("complete-else", &else_program);
}

fn assert_interpreter_matches_native(name: &str, program: &ValidatedVirUnit) {
    let resolved = program.resolve().expect("acceptance VIR resolves");
    let execution = interpret(resolved.runtime()).expect("acceptance VIR executes safely");
    let expected_status = exact_process_status(execution.values());

    let machine = X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(resolved.runtime())
        .expect("acceptance VIR lowers to a complete machine plan");
    let assembly = X86_64_UNKNOWN_LINUX_GNU
        .emit_assembly(&machine)
        .expect("acceptance machine plan emits legal GNU assembly");
    let artifact = NativeArtifact::create(name);
    X86_64SystemToolchain::default()
        .build_executable(&assembly, artifact.executable())
        .expect("system as/cc build the acceptance executable");

    let status = Command::new(artifact.executable())
        .status()
        .expect("acceptance executable starts");
    assert_eq!(
        status.code(),
        Some(expected_status),
        "{name}: native process result differs from the VIR interpreter"
    );
}

fn exact_process_status(values: &[VirRuntimeValue]) -> i32 {
    let value = match values {
        [] => 0,
        [VirRuntimeValue::Bool(value)] => u64::from(*value),
        [VirRuntimeValue::U64(value)] => *value,
        other => panic!("native v0 process result cannot represent {other:?}"),
    };
    i32::try_from(value)
        .ok()
        .filter(|value| (0..=u8::MAX.into()).contains(value))
        .expect("acceptance values must fit the exact Unix process-status domain")
}

fn assert_permission_values_are_erased(program: &ValidatedVirUnit) {
    let resolved = program.resolve().expect("acceptance VIR resolves");
    let machine = X86_64_UNKNOWN_LINUX_GNU
        .codegen_program(resolved.runtime())
        .expect("acceptance VIR lowers");
    let frame = machine
        .planning()
        .function(VirFunctionId::new(0))
        .expect("entry plan exists")
        .frame();
    for id in [2, 8, 9, 10, 11, 22, 32, 42] {
        assert_eq!(
            frame.value_slot(VirValueId::new(id)),
            None,
            "permission %{id} must not receive a native frame slot"
        );
    }
    let callee_frame = machine
        .planning()
        .function(VirFunctionId::new(1))
        .expect("identity plan exists")
        .frame();
    assert_eq!(
        frame.value_slot(VirValueId::new(24)),
        None,
        "permission call result must not receive a native frame slot"
    );
    assert_eq!(
        callee_frame.value_slot(VirValueId::new(1)),
        None,
        "permission callee parameter must not receive a native frame slot"
    );
}

fn assert_complete_runtime_coverage(program: &VirUnit) {
    let instruction_kinds = program
        .runtime
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instructions)
        .map(|instruction| match instruction.instruction {
            VirInstruction::Constant { .. } => "constant",
            VirInstruction::WordAdd { .. } => "word-add",
            VirInstruction::Compare { .. } => "compare",
            VirInstruction::Allocate { .. } => "allocate",
            VirInstruction::LocalStorage { .. } => "local-storage",
            VirInstruction::Initialize { .. } => "initialize",
            VirInstruction::Write { .. } => "write",
            VirInstruction::Load { .. } => "load",
            VirInstruction::EnumDiscriminant { .. } => "enum-discriminant",
            VirInstruction::Store { .. } => "store",
            VirInstruction::ResourceInitialize { .. } => "resource-initialize",
            VirInstruction::ResourceTake { .. } => "resource-take",
            VirInstruction::DropOwn { .. } => "drop-own",
            VirInstruction::ObjectTransfer { .. } => "object-transfer",
            VirInstruction::ObjectDeinitialize { .. } => "object-deinitialize",
            VirInstruction::StorageReset { .. } => "storage-reset",
            VirInstruction::ResourceStorageReset { .. } => "resource-storage-reset",
            VirInstruction::ObjectDrop { .. } => "object-drop",
            VirInstruction::EnumSetDiscriminant { .. } => "enum-set-discriminant",
            VirInstruction::PointerOffset { .. } => "pointer-offset",
            VirInstruction::FieldAddress { .. } => "field-address",
            VirInstruction::TupleElementAddress { .. } => "tuple-element-address",
            VirInstruction::ObjectLeafAddress { .. } => "object-leaf-address",
            VirInstruction::IndexAddress { .. } => "index-address",
            VirInstruction::SliceRange { .. } => "slice-range",
            VirInstruction::SliceAddress { .. } => "slice-address",
            VirInstruction::Free { .. } => "free",
            VirInstruction::PermissionSplit { .. } => "permission-split",
            VirInstruction::PermissionJoin { .. } => "permission-join",
            VirInstruction::PermissionAttachAt { .. } => "permission-attach-at",
            VirInstruction::PermissionDetachAt { .. } => "permission-detach-at",
            VirInstruction::PermissionAttach { .. } => "permission-attach",
            VirInstruction::PermissionDetach { .. } => "permission-detach",
            VirInstruction::PermissionMove { .. } => "permission-move",
            VirInstruction::LoanBegin { .. } => "loan-begin",
            VirInstruction::LoanBeginChecked { .. } => "loan-begin-checked",
            VirInstruction::LoanAliasShared { .. } => "loan-alias-shared",
            VirInstruction::LoanReborrow { .. } => "loan-reborrow",
            VirInstruction::LoanReborrowAuthority { .. } => "loan-reborrow-authority",
            VirInstruction::LoanEnd { .. } => "loan-end",
            VirInstruction::LoanAliasAuthority { .. } => "loan-alias-authority",
            VirInstruction::LoanEndAuthority { .. } => "loan-end-authority",
            VirInstruction::Check { .. } => "check",
            VirInstruction::Call { .. } => "call",
            VirInstruction::RawAddress { .. } => "raw-address",
            VirInstruction::PointerCompare { .. } => "pointer-compare",
            VirInstruction::PointerDistance { .. } => "pointer-distance",
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(
        instruction_kinds,
        BTreeSet::from([
            "allocate",
            "check",
            "call",
            "compare",
            "constant",
            "free",
            "initialize",
            "load",
            "permission-join",
            "permission-move",
            "permission-split",
            "pointer-offset",
            "store",
            "word-add",
            "write",
        ])
    );

    let terminator_kinds = program
        .runtime
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .map(|block| match block.terminator.terminator {
            VirTerminator::Jump { .. } => "jump",
            VirTerminator::Branch { .. } => "branch",
            VirTerminator::Return { .. } => "return",
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(
        terminator_kinds,
        BTreeSet::from(["branch", "jump", "return"])
    );
}

fn complete_program(branch_predicate: VirIntegerPredicate) -> VirUnit {
    let pointer = VirType::Pointer {
        access: nera::VirMemoryAccess::core_u64(),
    };
    let identity_signature = VirSignature {
        parameters: vec![VirType::U64, VirType::Permission],
        results: vec![VirType::U64, VirType::Permission],
    };
    VirUnit::from_runtime(
        nera::VirMemorySchema::core_u64(),
        VirFunctionId::new(0),
        vec![
            VirFunction {
                id: VirFunctionId::new(0),
                name: "complete_entry".to_owned(),
                signature: VirSignature {
                    parameters: vec![],
                    results: vec![VirType::U64],
                },
                contract: VirContractId::new(0),
                entry: VirBlockId::new(0),
                blocks: vec![
                    VirBasicBlock {
                        id: VirBlockId::new(0),
                        parameters: vec![],
                        instructions: vec![
                            constant_u64(0, 8),
                            constant_u64(3, 41),
                            instruction(VirInstruction::Allocate {
                                pointer_result: value(1, pointer),
                                permission_result: value(2, VirType::Permission),
                                size_bytes: VirValueId::new(0),
                                alignment: 8,
                                region: VirRegionId::new(0),
                                element: nera::VirMemoryAccess::core_u64(),
                            }),
                            instruction(VirInstruction::Initialize {
                                pointer: VirValueId::new(1),
                                value: VirValueId::new(3),
                                permission: VirValueId::new(2),
                                access: nera::VirMemoryAccess::core_u64(),
                            }),
                            instruction(VirInstruction::Load {
                                result: value(4, VirType::U64),
                                pointer: VirValueId::new(1),
                                permission: VirValueId::new(2),
                                access: nera::VirMemoryAccess::core_u64(),
                            }),
                            constant_u64(5, 0),
                            instruction(VirInstruction::PointerOffset {
                                result: value(6, pointer),
                                base: VirValueId::new(1),
                                delta_bytes: VirValueId::new(5),
                            }),
                            instruction(VirInstruction::Store {
                                pointer: VirValueId::new(6),
                                value: VirValueId::new(4),
                                permission: VirValueId::new(2),
                                access: nera::VirMemoryAccess::core_u64(),
                            }),
                            instruction(VirInstruction::Write {
                                pointer: VirValueId::new(6),
                                value: VirValueId::new(4),
                                permission: VirValueId::new(2),
                                access: nera::VirMemoryAccess::core_u64(),
                            }),
                            instruction(VirInstruction::Compare {
                                result: value(7, VirType::Bool),
                                predicate: branch_predicate,
                                left: VirValueId::new(4),
                                right: VirValueId::new(3),
                            }),
                            constant_u64(12, 4),
                            instruction(VirInstruction::PermissionSplit {
                                left_result: value(8, VirType::Permission),
                                right_result: value(9, VirType::Permission),
                                source: VirValueId::new(2),
                                split_at_bytes: VirValueId::new(12),
                            }),
                            instruction(VirInstruction::PermissionJoin {
                                result: value(10, VirType::Permission),
                                left: VirValueId::new(8),
                                right: VirValueId::new(9),
                            }),
                            instruction(VirInstruction::PermissionMove {
                                result: value(11, VirType::Permission),
                                source: VirValueId::new(10),
                            }),
                            instruction(VirInstruction::Constant {
                                result: value(13, VirType::Bool),
                                value: VirConstant::Bool(true),
                            }),
                            instruction(VirInstruction::Check {
                                condition: VirValueId::new(13),
                            }),
                        ],
                        terminator: terminator(VirTerminator::Branch {
                            condition: VirValueId::new(7),
                            then_target: target(1, &[4, 1, 11]),
                            else_target: target(2, &[4, 1, 11]),
                        }),
                        source_span: span(),
                    },
                    VirBasicBlock {
                        id: VirBlockId::new(1),
                        parameters: vec![
                            value(20, VirType::U64),
                            value(21, pointer),
                            value(22, VirType::Permission),
                        ],
                        instructions: vec![instruction(VirInstruction::Call {
                            results: vec![value(23, VirType::U64), value(24, VirType::Permission)],
                            target: VirCallTarget {
                                symbol: "identity".to_owned(),
                                signature: identity_signature.clone(),
                                contract: VirContractId::new(1),
                                abi: None,
                            },
                            arguments: vec![VirValueId::new(20), VirValueId::new(22)],
                        })],
                        terminator: terminator(VirTerminator::Jump {
                            target: target(3, &[23, 21, 24]),
                        }),
                        source_span: span(),
                    },
                    VirBasicBlock {
                        id: VirBlockId::new(2),
                        parameters: vec![
                            value(30, VirType::U64),
                            value(31, pointer),
                            value(32, VirType::Permission),
                        ],
                        instructions: vec![instruction(VirInstruction::WordAdd {
                            result: value(33, VirType::U64),
                            left: VirValueId::new(30),
                            right: VirValueId::new(30),
                        })],
                        terminator: terminator(VirTerminator::Jump {
                            target: target(3, &[33, 31, 32]),
                        }),
                        source_span: span(),
                    },
                    VirBasicBlock {
                        id: VirBlockId::new(3),
                        parameters: vec![
                            value(40, VirType::U64),
                            value(41, pointer),
                            value(42, VirType::Permission),
                        ],
                        instructions: vec![instruction(VirInstruction::Free {
                            pointer: VirValueId::new(41),
                            permission: VirValueId::new(42),
                        })],
                        terminator: terminator(VirTerminator::Return {
                            values: vec![VirValueId::new(40)],
                        }),
                        source_span: span(),
                    },
                ],
                source_span: span(),
            },
            VirFunction {
                id: VirFunctionId::new(1),
                name: "identity".to_owned(),
                signature: identity_signature,
                contract: VirContractId::new(1),
                entry: VirBlockId::new(0),
                blocks: vec![VirBasicBlock {
                    id: VirBlockId::new(0),
                    parameters: vec![value(0, VirType::U64), value(1, VirType::Permission)],
                    instructions: vec![],
                    terminator: terminator(VirTerminator::Return {
                        values: vec![VirValueId::new(0), VirValueId::new(1)],
                    }),
                    source_span: span(),
                }],
                source_span: span(),
            },
        ],
    )
}

fn constant_u64(id: u32, constant: u64) -> SpannedVirInstruction {
    instruction(VirInstruction::Constant {
        result: value(id, VirType::U64),
        value: VirConstant::U64(constant),
    })
}

fn instruction(instruction: VirInstruction) -> SpannedVirInstruction {
    SpannedVirInstruction {
        instruction,
        source_span: span(),
    }
}

fn terminator(terminator: VirTerminator) -> SpannedVirTerminator {
    SpannedVirTerminator {
        terminator,
        source_span: span(),
    }
}

fn target(block: u32, arguments: &[u32]) -> VirBlockTarget {
    VirBlockTarget {
        block: VirBlockId::new(block),
        arguments: arguments.iter().copied().map(VirValueId::new).collect(),
    }
}

const fn value(id: u32, ty: VirType) -> VirValue {
    VirValue {
        id: VirValueId::new(id),
        ty,
    }
}

fn span() -> ByteSpan {
    ByteSpan::new(0, 1).expect("test span is valid")
}

struct NativeArtifact {
    directory: PathBuf,
    executable: PathBuf,
}

impl NativeArtifact {
    fn create(name: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let nonce = NEXT.fetch_add(1, Ordering::Relaxed);
        let directory = std::env::temp_dir().join(format!(
            "nera-native-acceptance-{}-{nonce}-{name}",
            std::process::id()
        ));
        std::fs::create_dir(&directory).expect("create native acceptance directory");
        let executable = directory.join("program");
        Self {
            directory,
            executable,
        }
    }

    fn executable(&self) -> &Path {
        &self.executable
    }
}

impl Drop for NativeArtifact {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.executable);
        let _ = std::fs::remove_dir(&self.directory);
    }
}

#[test]
fn runtime_assertions_execute_in_native_programs() {
    use std::os::unix::process::ExitStatusExt;
    for condition in ["true", "false"] {
        let source = format!(
            "fn main()->u64 {{ assert condition(); return 7; }} fn condition()->bool {{ return {condition}; }}"
        );
        let output = analyze(&SourceFile::from_text("native-runtime-assert.nera", source));
        let unit = output.vir().unwrap();
        if condition == "true" {
            assert_interpreter_matches_native("runtime-assert-success", unit);
            continue;
        }
        let resolved = unit.resolve().unwrap();
        assert_eq!(
            interpret(resolved.runtime()).unwrap_err().kind(),
            &nera::VirExecutionErrorKind::CheckFailed
        );
        let machine = X86_64_UNKNOWN_LINUX_GNU
            .codegen_program(resolved.runtime())
            .unwrap();
        let assembly = X86_64_UNKNOWN_LINUX_GNU.emit_assembly(&machine).unwrap();
        let artifact = NativeArtifact::create("runtime-assert-failure");
        X86_64SystemToolchain::default()
            .build_executable(&assembly, artifact.executable())
            .unwrap();
        // Disable core dumps for the intentionally aborting child.
        let status = Command::new("sh")
            .arg("-c")
            .arg("ulimit -c 0; exec \"$1\"")
            .arg("runtime-assert")
            .arg(artifact.executable())
            .status()
            .unwrap();
        assert_eq!(status.signal(), Some(6));
    }
}

#[test]
fn ordinary_reference_field_calls_match_native_and_interpreter() {
    let output = analyze(&SourceFile::from_text(
        "reference-fields.nera",
        include_str!("../spec/cases/verify/predicate-reference-fields.nera"),
    ));
    assert_eq!(
        output.status(),
        FrontendStatus::AcceptedProposal,
        "{:?}",
        output.issues()
    );
    let program = output.vir().unwrap();
    let resolved = program.resolve().unwrap();
    let report = verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let replay =
        nera::verifier::relation::audit::RelationReplayCache::new(&resolved, Default::default())
            .unwrap();
    for (&id, function) in report.functions() {
        assert_eq!(
            function.summary().state,
            nera::verifier::summary::SummaryState::Closed,
            "function {id:?} did not export a closed summary"
        );
        let cfg = function.cfg();
        assert!(replay.accepts_memory_trace(
            id,
            cfg.provenance_evidence(),
            cfg.relation_queries(),
            cfg.relation_evidence()
        ));
    }
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(192)]
    );
    assert_program_resource_ledger(program, 1, None);
}

#[test]
fn raw_aggregate_calls_preserve_native_addresses_without_allocating_resources() {
    let output = analyze(&SourceFile::from_text(
        "raw-aggregate-call.nera",
        include_str!("../spec/cases/verify/raw-aggregate-call.nera"),
    ));
    let unit = output.vir().expect("raw aggregate call lowers");
    let report = verify_program(&unit.resolve().unwrap(), Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    assert_interpreter_matches_native("raw-aggregate-call", unit);
    assert_program_resource_ledger(unit, 0, None);
}

#[test]
fn logical_initialization_contract_preserves_native_result_and_cleanup() {
    let source = include_str!("../spec/cases/verify/predicate-logical-initialization.nera");
    let output = analyze(&SourceFile::from_text(
        "logical-initialization.nera",
        source,
    ));
    let unit = output.vir().expect("logical initialization source lowers");
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    assert_interpreter_matches_native("logical-initialization", unit);
    assert_program_resource_ledger(unit, 1, None);
}

#[test]
fn arena_subviews_and_reset_preserve_native_result_and_cleanup() {
    let source = include_str!("../spec/cases/verify/predicate-arena-encapsulation.nera");
    let output = analyze(&SourceFile::from_text("arena-subviews.nera", source));
    let unit = output.vir().expect("arena source lowers");
    assert!(
        verify_program(&unit.resolve().unwrap(), Default::default())
            .unwrap()
            .is_memory_checked_core0()
    );
    assert_eq!(
        interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(49)]
    );
    assert_interpreter_matches_native("arena-subviews", unit);
    assert_program_resource_ledger(unit, 1, None);
}

#[test]
fn dynamic_prefix_call_alternatives_preserve_native_result_and_cleanup() {
    for (name, source) in [
        (
            "dynamic-prefix-cases",
            include_str!("../spec/cases/verify/predicate-dynamic-call.nera"),
        ),
        (
            "existential-call-cases",
            include_str!("../spec/cases/verify/predicate-call-alternatives.nera"),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("call alternatives source lowers");
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn aggregate_predicate_observations_preserve_native_result_and_cleanup() {
    for (name, source, allocations) in [
        (
            "predicate-multi-borrow",
            include_str!("../spec/cases/verify/predicate-multi-borrow.nera"),
            2,
        ),
        (
            "predicate-logical-result-field",
            include_str!("../spec/cases/verify/predicate-logical-result-field.nera"),
            1,
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("aggregate predicate source lowers");
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn predicate_branch_and_arithmetic_adapters_preserve_native_execution() {
    for (name, source, allocations) in [
        (
            "predicate-branch-boolean",
            include_str!("../spec/cases/verify/predicate-branch-boolean.nera"),
            1,
        ),
        (
            "predicate-branch-boolean-expression",
            include_str!("../spec/cases/verify/predicate-branch-boolean-expression.nera"),
            1,
        ),
        (
            "predicate-branch-boolean-equivalence",
            include_str!("../spec/cases/verify/predicate-branch-boolean-equivalence.nera"),
            1,
        ),
        (
            "predicate-branch-literal-disequality",
            include_str!("../spec/cases/verify/predicate-branch-literal-disequality.nera"),
            2,
        ),
        (
            "predicate-current-affine-facts",
            include_str!("../spec/cases/verify/predicate-current-affine-facts.nera"),
            1,
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("branch/arithmetic fixture lowers");
        let report = verify_program(&unit.resolve().unwrap(), Default::default()).expect(name);
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn logical_prefix_loop_and_dynamic_consumers_preserve_native_cleanup() {
    for (name, source) in [
        (
            "predicate-logical-prefix-loop",
            include_str!("../spec/cases/verify/predicate-logical-prefix-loop.nera"),
        ),
        (
            "predicate-logical-prefix-access",
            include_str!("../spec/cases/verify/predicate-logical-prefix-access.nera"),
        ),
        (
            "predicate-logical-prefix-borrow",
            include_str!("../spec/cases/verify/predicate-logical-prefix-borrow.nera"),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("logical prefix consumer lowers");
        let report = verify_program(&unit.resolve().unwrap(), Default::default()).expect(name);
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn predicate_qualified_inputs_and_bounded_reasoning_preserve_native_cleanup() {
    for (name, source) in [
        (
            "predicate-current-aggregate-parameter",
            include_str!("../spec/cases/verify/predicate-current-aggregate-parameter.nera"),
        ),
        (
            "predicate-refold-relations",
            include_str!("../spec/cases/verify/predicate-refold-relations.nera"),
        ),
        (
            "predicate-opened-current-relations",
            include_str!("../spec/cases/verify/predicate-opened-current-relations.nera"),
        ),
        (
            "predicate-opened-mixed-consequences",
            include_str!("../spec/cases/verify/predicate-opened-mixed-consequences.nera"),
        ),
        (
            "predicate-captured-comparison-type",
            include_str!("../spec/cases/verify/predicate-captured-comparison-type.nera"),
        ),
        (
            "predicate-opened-joint-numeric",
            include_str!("../spec/cases/verify/predicate-opened-joint-numeric.nera"),
        ),
        (
            "predicate-opened-numeric-models",
            include_str!("../spec/cases/verify/predicate-opened-numeric-models.nera"),
        ),
        (
            "predicate-branch-capture",
            include_str!("../spec/cases/verify/predicate-branch-capture.nera"),
        ),
        (
            "predicate-branch-parameter",
            include_str!("../spec/cases/verify/predicate-branch-parameter.nera"),
        ),
        (
            "predicate-branch-composite-history",
            include_str!("../spec/cases/verify/predicate-branch-composite-history.nera"),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("qualified predicate input lowers");
        let resolved = unit.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).expect(name);
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        let replay = nera::verifier::relation::audit::RelationReplayCache::new(
            &resolved,
            Default::default(),
        )
        .unwrap();
        for (&id, function) in report.functions() {
            assert_eq!(
                function.summary().state,
                nera::verifier::summary::SummaryState::Closed
            );
            let cfg = function.cfg();
            assert!(
                replay.accepts_memory_trace(
                    id,
                    cfg.provenance_evidence(),
                    cfg.relation_queries(),
                    cfg.relation_evidence()
                ),
                "{name}"
            );
        }
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn predicate_entry_boolean_histories_match_runtime_and_native_after_updates() {
    let source = include_str!("../spec/cases/verify/predicate-memory-coordinates.nera");
    let boolean = source
        .replace("cursor:usize", "cursor:bool")
        .replace("saved:usize", "saved:bool")
        .replace(
            "fn advance(p:&mut Cell)->usize",
            "fn advance(p:&mut Cell)->bool",
        )
        .replace(
            "if old<4usize { p.cursor=old+1usize; }",
            "if old { p.cursor=false; } else { p.cursor=true; }",
        )
        .replace("p.cursor=0usize;", "p.cursor=false;");
    for (name, source) in [
        ("entry-word", source.to_owned()),
        ("entry-bool-false", boolean.clone()),
        (
            "entry-bool-true",
            boolean.replace(
                "p.cursor=false;\n    p.value=42;",
                "p.cursor=true;\n    p.value=42;",
            ),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().expect("typed entry observation lowers");
        let resolved = unit.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        let replay = nera::verifier::relation::audit::RelationReplayCache::new(
            &resolved,
            Default::default(),
        )
        .unwrap();
        for (&id, function) in report.functions() {
            assert_eq!(
                function.summary().state,
                nera::verifier::summary::SummaryState::Closed,
                "{name}: {id:?}"
            );
            let cfg = function.cfg();
            assert!(replay.accepts_memory_trace(
                id,
                cfg.provenance_evidence(),
                cfg.relation_queries(),
                cfg.relation_evidence()
            ));
        }
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn returned_slice_contract_observations_survive_calls_replay_and_native() {
    let source = include_str!("../spec/cases/verify/contract-borrowed-cursor.nera");
    let forward = format!(
        "{}\nfn forward(p:&mut Buffer,count:usize)->&mut [u64]
        requires p.cursor<=4usize;
        requires count<=4usize;
        ensures len(result)==count;
        ensures p.cursor==old(p.cursor)+count;
        {{ return take(p,count); }}",
        source.replace("let view=take", "let view=forward")
    );
    for (name, source) in [
        ("borrowed-cursor", source),
        ("borrowed-cursor-forward", forward.as_str()),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output
            .vir()
            .unwrap_or_else(|| panic!("{name}: {:?}", output.issues()));
        let resolved = unit.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        let replay = nera::verifier::relation::audit::RelationReplayCache::new(
            &resolved,
            Default::default(),
        )
        .unwrap();
        for (&id, function) in report.functions() {
            assert_eq!(
                function.summary().state,
                nera::verifier::summary::SummaryState::Closed,
                "{name}: {id:?}"
            );
            let cfg = function.cfg();
            assert!(replay.accepts_memory_trace(
                id,
                cfg.provenance_evidence(),
                cfg.relation_queries(),
                cfg.relation_evidence()
            ));
        }
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 0, None);
    }
}

#[test]
fn mutable_owner_replacement_and_predicate_calls_preserve_native_cleanup() {
    let branch = include_str!("../spec/cases/verify/predicate-branch-call.nera");
    let order = include_str!("../spec/cases/verify/predicate-branch-order.nera");
    let cases = [
        ("owner-replacement", include_str!("../spec/cases/verify/mutable-owner.nera").to_owned(), 4),
        ("owner-loop-call", include_str!("../spec/cases/verify/predicate-loop-call.nera").to_owned(), 1),
        ("owner-branch-true", branch.to_owned(), 1),
        ("owner-branch-false", branch.replace("choose(p,true)", "choose(p,false)"), 1),
        ("owner-order-true", order.to_owned(), 2),
        ("owner-order-false", order.replace("choose(p,q,true)", "choose(p,q,false)"), 2),
        ("owner-refill", "fn main()->u64 {let mut p=alloc<u64>(1); *p=1; free(p); p=make(); return *p;} fn make()->Own<u64> {let q=alloc<u64>(1); *q=42; return q;}".to_owned(), 2),
    ];
    for (name, source, allocations) in cases {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output
            .vir()
            .unwrap_or_else(|| panic!("{name}: {:?}", output.issues()));
        let resolved = unit.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{name}: {:?}",
            report.diagnostics()
        );
        let replay = nera::verifier::relation::audit::RelationReplayCache::new(
            &resolved,
            Default::default(),
        )
        .unwrap();
        for (&id, function) in report.functions() {
            assert_eq!(
                function.summary().state,
                nera::verifier::summary::SummaryState::Closed,
                "{name}: {id:?}"
            );
            let cfg = function.cfg();
            assert!(replay.accepts_memory_trace(
                id,
                cfg.provenance_evidence(),
                cfg.relation_queries(),
                cfg.relation_evidence()
            ));
        }
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn branch_array_returns_preserve_deferred_cleanup_and_native_result() {
    let source = include_str!("../spec/cases/verify/borrow-array-branches.nera");
    for arguments in [
        "1usize,true,true",
        "0usize,true,true",
        "1usize,false,true",
        "1usize,true,false",
    ] {
        assert_resource_ledger(&source.replace("1usize,true,true", arguments), 1, None);
    }
}

#[test]
fn sealed_reserve_contracts_preserve_replay_native_and_cleanup() {
    let source = include_str!("../spec/cases/verify/predicate-arena-reserve.nera");
    let output = analyze(&SourceFile::from_text("sealed-reserve", source));
    let unit = output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()));
    let resolved = unit.resolve().unwrap();
    let report = verify_program(&resolved, Default::default()).unwrap();
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    let replay =
        nera::verifier::relation::audit::RelationReplayCache::new(&resolved, Default::default())
            .unwrap();
    for (&id, function) in report.functions() {
        assert_eq!(
            function.summary().state,
            nera::verifier::summary::SummaryState::Closed
        );
        let cfg = function.cfg();
        assert!(replay.accepts_memory_trace(
            id,
            cfg.provenance_evidence(),
            cfg.relation_queries(),
            cfg.relation_evidence()
        ));
    }
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
    assert_interpreter_matches_native("sealed-reserve", unit);
    assert_program_resource_ledger(unit, 1, None);
}

#[test]
fn predicate_query_contexts_preserve_replay_native_and_cleanup() {
    for (name, source) in [
        (
            "loop-fixed-composite",
            include_str!("../spec/cases/verify/predicate-loop-fixed-composite.nera"),
        ),
        (
            "opened-expression-inputs",
            include_str!("../spec/cases/verify/predicate-opened-expression-inputs.nera"),
        ),
        (
            "opened-arithmetic-query",
            include_str!("../spec/cases/verify/predicate-opened-arithmetic-query.nera"),
        ),
        (
            "opened-boolean-query",
            include_str!("../spec/cases/verify/predicate-opened-boolean-query.nera"),
        ),
        (
            "hidden-compound-cursor",
            include_str!("../spec/cases/verify/predicate-hidden-compound-cursor.nera"),
        ),
        (
            "compound-cursor-domain",
            include_str!("../spec/cases/verify/predicate-compound-cursor-domain.nera"),
        ),
        (
            "branch-dependent-history",
            include_str!("../spec/cases/verify/predicate-branch-dependent-history.nera"),
        ),
        (
            "loop-difference",
            include_str!("../spec/cases/verify/predicate-loop-difference.nera"),
        ),
        (
            "loop-history",
            include_str!("../spec/cases/verify/predicate-loop-history.nera"),
        ),
        (
            "loop-observation",
            include_str!("../spec/cases/verify/predicate-loop-observation.nera"),
        ),
        (
            "loop-composite-history",
            include_str!("../spec/cases/verify/predicate-loop-composite-history.nera"),
        ),
        (
            "loop-overlapping-history",
            include_str!("../spec/cases/verify/predicate-loop-overlapping-history.nera"),
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output
            .vir()
            .unwrap_or_else(|| panic!("{:?}", output.issues()));
        let resolved = unit.resolve().unwrap();
        let report = verify_program(&resolved, Default::default()).unwrap();
        assert!(
            report.is_memory_checked_core0(),
            "{:?}",
            report.diagnostics()
        );
        let replay = nera::verifier::relation::audit::RelationReplayCache::new(
            &resolved,
            Default::default(),
        )
        .unwrap();
        for (&id, function) in report.functions() {
            assert_eq!(
                function.summary().state,
                nera::verifier::summary::SummaryState::Closed
            );
            let cfg = function.cfg();
            assert!(replay.accepts_memory_trace(
                id,
                cfg.provenance_evidence(),
                cfg.relation_queries(),
                cfg.relation_evidence()
            ));
        }
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, 1, None);
    }
}

#[test]
fn predicate_resource_fields_preserve_native_result_and_cleanup() {
    let borrowed = include_str!("../spec/cases/verify/predicate-borrowed-exit-paths.nera");
    let group = include_str!("../spec/cases/verify/predicate-group-drop.nera");
    let variants = [
        ("owner-sealed-replacement", format!("predicate Cell(p:ptr<u64>) {{ owns(p); }}\n{}", group.replace("let moved=storage;", "let mut moved=storage; let replacement=alloc<u64>(1); fold Cell(replacement); moved.left=replacement;")), 3),
        (
            "borrowed-mixed-ssa-first",
            borrowed.replace("left.item=moved;", ""),
            4,
        ),
        (
            "borrowed-mixed-storage-first",
            borrowed
                .replace("let right=Storage {item:vb};", "")
                .replace("left.item=moved;", "let right=Storage {item:vb};"),
            4,
        ),
        (
            "borrowed-early-return",
            borrowed.replace("paths(false)", "paths(true)"),
            2,
        ),
        (
            "borrowed-normal-loop-exit",
            borrowed.replace("if iteration==2", "if iteration==4"),
            6,
        ),
        (
            "borrowed-branch-cleanup",
            borrowed
                .replace(
                    "fold Pair(a,b);\n        {",
                    "fold Pair(a,b);\n        if iteration<3 {",
                )
                .replace("if iteration==2", "if iteration==4"),
            6,
        ),
        (
            "borrowed-nested-group",
            borrowed
                .replace(
                    "let mut left=Storage {item:va};",
                    "let ca=&mut *va; let cb=&mut *vb; let mut left=Storage {item:ca};",
                )
                .replace(
                    "let right=Storage {item:vb};",
                    "let right=Storage {item:cb};",
                ),
            4,
        ),
        (
            "owner-mixed-carriers",
            group.replace(
                "let moved=storage;",
                "let moved=storage; let extracted=moved.left;",
            ),
            2,
        ),
        (
            "owner-partial-overwrite",
            group.replace(
                "let moved=storage;",
                "let mut moved=storage; let replacement=alloc<u64>(1); moved.left=replacement;",
            ),
            3,
        ),
    ];
    for (name, source, allocations) in [
        (
            "shared-field-exit",
            include_str!("../spec/cases/verify/predicate-shared-field-exit.nera"),
            0,
        ),
        (
            "shared-field-copies",
            include_str!("../spec/cases/verify/predicate-shared-field-copies.nera"),
            0,
        ),
        (
            "field-source-change",
            include_str!("../spec/cases/verify/predicate-field-source-change.nera"),
            2,
        ),
        (
            "borrowed-exit-paths",
            include_str!("../spec/cases/verify/predicate-borrowed-exit-paths.nera"),
            4,
        ),
        (
            "nested-reference-drop",
            include_str!("../spec/cases/verify/predicate-nested-reference-drop.nera"),
            1,
        ),
        (
            "exit-paths",
            include_str!("../spec/cases/verify/predicate-exit-paths.nera"),
            4,
        ),
        (
            "owner-field-return",
            include_str!("../spec/cases/verify/predicate-owner-field-return.nera"),
            1,
        ),
        (
            "shared-container-read",
            include_str!("../spec/cases/verify/predicate-shared-container-read.nera"),
            0,
        ),
        (
            "nested-owner-drop",
            include_str!("../spec/cases/verify/predicate-nested-owner-drop.nera"),
            4,
        ),
        (
            "split-borrow-drop",
            include_str!("../spec/cases/verify/predicate-split-borrow-drop.nera"),
            2,
        ),
        (
            "ghost-loan-end",
            include_str!("../spec/cases/verify/predicate-ghost-loan-end.nera"),
            1,
        ),
        (
            "split-group-drop",
            include_str!("../spec/cases/verify/predicate-split-group-drop.nera"),
            2,
        ),
        (
            "owner-field-predicate",
            include_str!("../spec/cases/verify/predicate-resource-fields.nera"),
            2,
        ),
        (
            "reference-field-predicate",
            include_str!("../spec/cases/verify/predicate-resource-reference-fields.nera"),
            1,
        ),
    ]
    .into_iter()
    .chain(
        variants
            .iter()
            .map(|(name, source, count)| (*name, source.as_str(), *count)),
    ) {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_eq!(
            interpret(unit.resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}

#[test]
fn inductive_loop_preserves_native_iterations_and_complete_cleanup() {
    let source = include_str!("../spec/cases/verify/inductive-loop.nera");
    for count in [0, 3] {
        let source = source
            .replace("i<3", &format!("i<{count}"))
            .replace("i<=3", &format!("i<={count}"));
        let output = analyze(&SourceFile::from_text("inductive-loop.nera", &source));
        let unit = output.vir().unwrap();
        assert!(
            nera::verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native("inductive-loop", unit);
        assert_program_resource_ledger(unit, 3, None);
    }
}

#[test]
fn auxiliary_specs_preserve_native_results_and_real_resource_cleanup() {
    for (name, source, allocations) in [
        (
            "auxiliary-node",
            include_str!("../spec/cases/verify/auxiliary-node.nera"),
            1,
        ),
        (
            "auxiliary-empty",
            include_str!("../spec/cases/verify/auxiliary-empty.nera"),
            1,
        ),
        (
            "auxiliary-pure",
            include_str!("../spec/cases/verify/auxiliary-pure.nera"),
            0,
        ),
        (
            "auxiliary-concat",
            include_str!("../spec/cases/verify/auxiliary-concat.nera"),
            0,
        ),
        (
            "auxiliary-concat-call",
            include_str!("../spec/cases/verify/auxiliary-concat-call.nera"),
            2,
        ),
        (
            "auxiliary-loop",
            include_str!("../spec/cases/verify/auxiliary-loop.nera"),
            0,
        ),
        (
            "auxiliary-concat-apply",
            include_str!("../spec/cases/verify/auxiliary-concat-apply.nera"),
            2,
        ),
        (
            "auxiliary-split-return",
            include_str!("../spec/cases/verify/auxiliary-split-return.nera"),
            2,
        ),
        (
            "auxiliary-split-apply",
            include_str!("../spec/cases/verify/auxiliary-split-apply.nera"),
            2,
        ),
        (
            "auxiliary-split",
            include_str!("../spec/cases/verify/auxiliary-split.nera"),
            0,
        ),
    ] {
        let output = analyze(&SourceFile::from_text(name, source));
        let unit = output.vir().unwrap();
        assert!(
            verify_program(&unit.resolve().unwrap(), Default::default())
                .unwrap()
                .is_memory_checked_core0()
        );
        assert_interpreter_matches_native(name, unit);
        assert_program_resource_ledger(unit, allocations, None);
    }
}
