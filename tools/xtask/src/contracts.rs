//! Stage 8.2 extends the 8.1 union without rerunning overlapping targets.
use std::{error::Error, path::Path};

pub(super) fn test_commands() -> Vec<Vec<&'static str>> {
    let mut commands = super::spec_local::test_commands();
    commands[1].push("--no-fail-fast");
    commands[0].extend([
        "module_interface::",
        "session::provider::",
        "session::caller::",
        "session::link::",
        "session::protocol::",
        "frontend::caller::protocol::migration::",
        "verifier::cfg::resource_steps::",
        "verifier::resource::owner_sets::",
        "verifier::resource::algebra::",
        "predicate_logic::sets::",
        "predicate_logic::models::",
        "verifier::resource::ticket_access::",
        "frontend::baseline::",
        "verification::diagnostics::",
        "verification::facts::",
        "verification::costs::",
        "verification::identity::",
        "verifier::relation::audit::",
        "verifier::cfg::loops::candidates::",
        "verifier::contract",
        "verifier::summary",
        "verification::scale_tests::",
        "verifier::verify",
        "verifier::transfer::call",
        "verifier::resource::inductive",
        "verifier::resource::predicate::tests::",
        "verifier::cfg::predicate::inductive::tests::",
        "frontend::hir::validation::spec",
        "vir::validate::spec",
    ]);
    for target in [
        "auxiliary_specs",
        "auxiliary_induction",
        "auxiliary_split",
        "auxiliary_local",
        "auxiliary_split_local",
        "node_relink",
        "loop_burden",
        "interface_artifact",
        "contract_baseline",
        "contract_schema",
        "pure_contracts",
        "memory_contracts",
        "resource_contracts",
        "frame_contracts",
        "contract_recursive",
        "contract_composition",
        "contract_arena",
        "contract_acceptance",
        "stage8_contracts",
        "stage8_resources",
        "stage8_instances",
        "stage8_diagnostics",
        "stage8_readiness",
        "stage9_modules",
        "provenance_audit",
        "ghost_non_interference",
        "scalar_memory",
        "summary_audit",
        "summary_calls",
        "summary_recursive",
        "summary_borrows",
        "summary_conditional",
        "summary_projection",
        "summary_architecture",
        "summary_baseline",
        "module_program",
        "predicate_source",
        "inductive_predicate",
        "inductive_definition",
        "inductive_local",
        "inductive_guards",
        "inductive_call",
        "inductive_segment",
        "inductive_move",
        "inductive_borrow",
        "inductive_borrow_call",
        "inductive_branch",
        "inductive_open",
        "inductive_empty_call",
        "inductive_write_restore",
        "inductive_tail",
        "inductive_raw_borrow",
        "inductive_tail_read",
        "inductive_tail_write",
        "inductive_child_open",
        "inductive_deep_borrow",
        "inductive_branch_close",
        "inductive_loop",
        "raw_field_observation",
        "raw_address",
        "pointer_domain",
        "provenance_baseline",
        "resource_export",
        "opaque_arena",
        "bump",
        "pool",
        "buddy",
        "intrusive",
        "graph",
        "regions",
        "borrow_interface_mapping",
        "borrow_source_scc",
        "implicit_borrow_acceptance",
        "vir_contracts",
        "verifier_contracts",
    ] {
        assert!(!commands[1].contains(&target));
        commands[1].extend(["--test", target]);
    }
    commands[2].extend([
        "resource_exports_and_raw_nodes_preserve_native_execution_and_cleanup",
        "predicate_resource_fields_preserve_native_result_and_cleanup",
        "auxiliary_specs_preserve_native_results_and_real_resource_cleanup",
        "node_relink_native_execution_is_distinct_from_resource_proof",
        "module_cleanup_order_is_observable_even_when_owner_roles_and_sum_are_unchanged",
        "n01_node_window_erases_proof_actions_and_keeps_native_cleanup",
        "n02_detached_node_has_its_original_native_allocation",
        "n04_ended_node_loans_allow_detached_then_remaining_cleanup",
        "n05_native_replacements_check_cleanup_independently_of_return_value",
        "inductive_relays_preserve_hidden_tail_and_exact_cleanup",
        "contract_baseline_runtime_and_raw_scalar_match_native",
        "entry_contract_snapshots_are_checked_and_erased_by_native",
        "pure_source_contracts_share_interpreter_and_native_execution",
        "heap_contract_observations_preserve_native_execution",
        "arena_contracts_restore_backing_and_match_the_resource_ledger",
        "loop_burden_variants_preserve_native_result_and_cleanup",
        "sealed_reserve_contracts_preserve_replay_native_and_cleanup",
        "composed_module_contracts_and_erasure_preserve_native_execution",
        "recursive_contracts_use_the_ordinary_native_call_path",
        "frame_contracts_are_erased_before_native_execution",
        "resource_contracts_preserve_interpreter_and_native_execution",
        "opaque_arena_modules_preserve_native_results_and_real_cleanup",
        "bump_migration_and_cancellation_preserve_native_cleanup",
        "pool_reuses_slots_without_extra_allocations_or_releases",
        "buddy_split_and_coalescing_share_one_backing_per_heap",
        "intrusive_removal_and_live_transfer_preserve_owner_release_order",
        "intrusive_members_survive_moves_and_tokens_retire_in_order",
        "intrusive_packages_keep_both_owner_groups_across_moves",
        "intrusive_splice_transfers_the_original_member_without_releasing_it",
        "intrusive_enclosed_recursion_releases_the_original_nodes_on_each_public_path",
        "intrusive_stream_preserves_attachment_order_across_public_owner_calls",
        "intrusive_double_returns_the_original_spines_after_both_walk_exits",
        "intrusive_search_releases_only_actual_hits_before_the_remaining_spines",
        "intrusive_relocate_preserves_the_original_member_through_public_reinsertion",
        "intrusive_acceptance_releases_the_original_front_middle_or_back_between_sentinels",
        "parent_tree_one_edge_controls_keep_the_sibling_outside_the_destroy_call",
        "composed_permissions_erase_but_all_children_and_grandchildren_are_released",
        "inferred_owner_transport_keeps_the_real_releases_through_reassembly",
        "intrusive_tree_moves_the_original_branch_with_both_descendants",
        "intrusive_tree_empty_has_no_sentinel_and_never_frees_a_null_owner",
        "intrusive_tree_destroy_releases_each_subtree_before_its_parent",
        "intrusive_tree_public_readers_keep_both_packages_until_their_respective_drains",
        "intrusive_tree_product_moves_both_original_roots_through_the_indirect_result",
        "intrusive_tree_graft_moves_only_the_original_guarded_branch_between_live_inputs",
        "intrusive_tree_walk_keeps_the_original_owners_on_all_three_exits",
        "intrusive_tree_factory_transplants_the_original_branch_between_two_results",
        "runtime_permission_chain_destroys_nodes_in_forward_order",
        "membership_edits_preserve_the_detached_allocation_through_the_next_scan",
        "restoring_segment_windows_leave_the_original_release_order",
        "recovered_owners_follow_the_new_chain_or_are_released_independently",
        "recursive_extraction_returns_the_original_nodes_in_the_new_order",
        "recursive_reinsertion_changes_membership_without_replacing_the_owner",
        "checked_consuming_cut_releases_each_attached_owner_in_order",
        "cyclic_graph_laps_and_pool_coordinates_preserve_real_cleanup",
        "finite_owner_partition_keeps_the_explicit_physical_release_order",
        "inferred_reset_preserves_native_code_and_both_original_frees",
        "nonadjacent_owner_transport_preserves_each_physical_free",
        "moving_a_range_then_walking_backwards_releases_the_same_eight_original_nodes",
        "strong_graph_releases_each_vertex_once_not_once_per_incoming_edge",
        "field_hooks_share_the_original_three_tasks_even_with_simultaneous_loans",
        "unequal_range_exchange_retires_seven_jobs_in_age_order",
        "composition_baselines_release_the_original_allocations_in_order",
        "symbolic_pool_loop_preserves_original_owners_through_each_exit",
        "ordered_tree_repair_returns_and_releases_the_original_nodes",
        "dynamic_bucket_growth_keeps_nodes_through_both_backing_releases",
        "joint_index_and_usage_retire_exactly_one_original_for_each_entry",
        "shared_dag_releases_each_handle_and_only_the_last_original",
        "migrated_module_abis_execute_the_real_computation_and_cleanup",
        "deinterleaving_preserves_both_channels_and_retires_in_reverse_arrival_order",
        "dynamic_regions_and_slot_swaps_preserve_native_results_and_cleanup",
        "local_inductive_packages_preserve_native_result_and_real_cleanup",
        "inductive_unknown_tail_call_preserves_native_result_and_real_cleanup",
        "inductive_segment_preserves_native_links_and_real_cleanup",
        "inductive_moves_preserve_native_result_and_all_hidden_cleanup",
        "inductive_borrows_preserve_native_result_and_all_hidden_cleanup",
        "inductive_borrow_calls_preserve_native_result_and_all_hidden_cleanup",
        "inductive_branches_preserve_native_result_and_all_hidden_cleanup",
        "inductive_opaque_head_reads_preserve_native_result_and_hidden_cleanup",
        "inductive_empty_calls_preserve_uninitialized_endpoint_and_real_cleanup",
        "inductive_head_write_restore_preserves_values_and_real_cleanup",
        "inductive_independent_tail_preserves_native_links_and_complete_cleanup",
        "inductive_checked_raw_borrow_preserves_native_access_and_cleanup",
        "inductive_deep_borrow_preserves_native_result_and_three_allocation_cleanup",
        "inductive_branch_close_preserves_both_native_paths_and_complete_cleanup",
        "inductive_loop_preserves_native_iterations_and_complete_cleanup",
    ]);
    commands
}

pub(super) fn run(root: &Path) -> Result<(), Box<dyn Error>> {
    super::require_native_acceptance_host()?;
    super::run_cargo(root, &["fmt", "--all", "--", "--check"])?;
    super::stage4::check(root)?;
    for args in test_commands() {
        println!("==> cargo {}", args.join(" "));
        super::run_cargo(root, &args)?;
    }
    super::run_cargo(root, &["check", "--workspace", "--all-targets"])?;
    super::run_cargo(
        root,
        &[
            "clippy",
            "--workspace",
            "--all-targets",
            "--",
            "-D",
            "warnings",
        ],
    )
}

#[cfg(test)]
mod tests {
    #[test]
    fn union_has_unique_targets_and_does_not_invoke_full_gate() {
        let commands = super::test_commands();
        assert!(commands[0].contains(&"module_interface::"));
        assert!(commands[0].contains(&"session::provider::"));
        assert!(commands[0].contains(&"session::caller::"));
        assert!(commands[0].contains(&"session::link::"));
        assert!(commands[0].contains(&"frontend::baseline::"));
        assert!(commands[0].contains(&"verification::diagnostics::"));
        assert!(commands[0].contains(&"verification::facts::"));
        assert!(commands[0].contains(&"verification::costs::"));
        assert!(commands[0].contains(&"verifier::cfg::loops::candidates::"));
        assert!(commands[0].contains(&"verification::scale_tests::"));
        assert!(commands[2].contains(&"loop_burden_variants_preserve_native_result_and_cleanup"));
        assert!(
            commands[2].contains(&"sealed_reserve_contracts_preserve_replay_native_and_cleanup")
        );
        assert!(commands[0].contains(&"verifier::cfg::predicate::inductive::tests::"));
        let targets: Vec<_> = commands[1]
            .windows(2)
            .filter(|pair| pair[0] == "--test")
            .map(|pair| pair[1])
            .collect();
        assert_eq!(
            targets.len(),
            targets
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len()
        );
        assert!(targets.contains(&"node_relink"));
        assert!(commands.iter().flatten().any(|s| *s
            == "module_cleanup_order_is_observable_even_when_owner_roles_and_sum_are_unchanged"));
        assert!(targets.contains(&"interface_artifact"));
        assert!(targets.contains(&"contract_arena"));
        assert!(targets.contains(&"opaque_arena"));
        assert!(targets.contains(&"loop_burden"));
        assert!(targets.contains(&"stage8_contracts"));
        assert!(targets.contains(&"stage8_resources"));
        assert!(targets.contains(&"stage8_instances"));
        assert!(targets.contains(&"stage8_diagnostics"));
        assert!(targets.contains(&"stage8_readiness"));
        assert!(targets.contains(&"stage9_modules"));
        assert!(targets.contains(&"provenance_audit"));
        assert!(targets.contains(&"ghost_non_interference"));
        assert!(commands[0].contains(&"verifier::resource::predicate::tests::"));
        assert!(
            commands
                .iter()
                .flatten()
                .any(|s| *s
                    == "resource_exports_and_raw_nodes_preserve_native_execution_and_cleanup")
        );
        assert!(
            commands
                .iter()
                .flatten()
                .any(|s| *s == "predicate_resource_fields_preserve_native_result_and_cleanup")
        );
        assert!(targets.contains(&"predicate_source"));
        assert!(targets.contains(&"inductive_predicate"));
        assert!(targets.contains(&"inductive_definition"));
        for target in ["raw_address", "pointer_domain", "provenance_baseline"] {
            assert!(
                targets.contains(&target),
                "checked raw access consumer {target}"
            );
        }
        for target in [
            "inductive_call",
            "inductive_segment",
            "inductive_move",
            "inductive_borrow",
            "inductive_borrow_call",
            "inductive_branch",
            "inductive_open",
            "inductive_empty_call",
            "inductive_write_restore",
            "inductive_tail",
            "inductive_raw_borrow",
            "inductive_tail_read",
            "inductive_tail_write",
            "inductive_child_open",
            "inductive_deep_borrow",
            "inductive_branch_close",
            "inductive_loop",
        ] {
            assert!(targets.contains(&target), "missing {target}");
        }
        assert!(
            commands[2].contains(
                &"inductive_empty_calls_preserve_uninitialized_endpoint_and_real_cleanup"
            )
        );
        assert!(
            commands[2].contains(&"inductive_head_write_restore_preserves_values_and_real_cleanup")
        );
        assert!(
            commands[2].contains(
                &"inductive_independent_tail_preserves_native_links_and_complete_cleanup"
            )
        );
        assert!(targets.contains(&"raw_field_observation"));
        assert!(
            commands[2]
                .contains(&"inductive_checked_raw_borrow_preserves_native_access_and_cleanup")
        );
        assert!(commands[2].contains(
            &"inductive_deep_borrow_preserves_native_result_and_three_allocation_cleanup"
        ));
        assert!(
            commands[2].contains(
                &"inductive_branch_close_preserves_both_native_paths_and_complete_cleanup"
            )
        );
        assert!(targets.contains(&"inductive_loop"));
        assert!(
            commands[2]
                .contains(&"inductive_loop_preserves_native_iterations_and_complete_cleanup")
        );
        assert!(commands[0].contains(&"verifier::resource::inductive"));
        assert!(targets.contains(&"resource_export"));
        assert!(targets.contains(&"spec_diagnostics"));
        assert!(
            commands[2].contains(&"opaque_arena_modules_preserve_native_results_and_real_cleanup")
        );
        for command in commands {
            assert_eq!(command.first(), Some(&"test"));
            assert!(!command.contains(&"--workspace"));
            assert!(!command.iter().any(|arg| arg.contains("fuzz")
                || *arg == "lean"
                || arg.starts_with("check-lean")));
        }
    }
}
