#[path = "support/frontend_checks.rs"]
mod frontend_checks;

#[test]
fn source_owner_node_fields_move_and_release_without_following_raw_links() {
    frontend_checks::checked(
        "own-node-carrier.nera",
        include_str!("../spec/cases/verify/own-node-carrier.nera"),
        42,
    );
}

#[test]
fn owning_node_field_drop_and_partial_initialization_use_real_ownership() {
    for body in [
        "let node=alloc<Node>(1); node.value=42; node.next=null<Node>(); let box=alloc<Box>(1); box.item=node; free(box); return 42;",
        "let node=alloc<Node>(1); let box=alloc<Box>(1); box.item=node; free(box); return 42;",
        "let node=alloc<Node>(1); node.value=42; node.next=null<Node>(); let box=alloc<Box>(1); box.item=node; let owner=box.item; let answer=owner.value; free(owner); free(box); return answer;",
    ] {
        frontend_checks::checked(
            "own-node-cleanup.nera",
            &format!(
                "struct Node {{ value:u64,next:ptr<Node>, }} struct Box {{ item:Own<Node>, }} fn main()->u64 {{ {body} }}"
            ),
            42,
        );
    }
}

#[test]
fn finite_owner_pointees_can_contain_inline_structs_arrays_and_tuples() {
    frontend_checks::checked(
        "inline-node-owner.nera",
        "struct Meta { flag:bool, }
         struct Node { meta:Meta, values:[u64;2], links:(ptr<Node>,ptr<Node>), }
         struct Box { item:Own<Node>, }
         fn main()->u64 {
             let node=alloc<Node>(1);
             node.meta.flag=true; node.values[0]=42;
             node.links.0=null<Node>();
             let box=alloc<Box>(1); box.item=node;
             let owner=box.item; let answer=owner.values[0];
             free(owner); free(box); return answer;
         }",
        42,
    );
}

#[test]
fn owner_node_storage_does_not_create_initialization_or_duplicate_ownership() {
    use nera::{ObligationStatus, ResourceObligationKind, VirExecutionErrorKind};
    for body in [
        "let node=alloc<Node>(1); let box=alloc<Box>(1); box.item=node; let a=box.item; let b=box.item; free(a); free(b); free(box); return 0;",
        "let node=alloc<Node>(1); let box=alloc<Box>(1); box.item=node; let a=box.item; let answer=a.value; free(a); free(box); return answer;",
    ] {
        let output = frontend_checks::accepted(
            "invalid-node-owner.nera",
            &format!(
                "struct Node {{ value:u64,next:ptr<Node>, }} struct Box {{ item:Own<Node>, }} fn main()->u64 {{ {body} }}"
            ),
        );
        let resolved = output.vir().unwrap().resolve().unwrap();
        let analysis = nera::analyze_function_cfg(&resolved, nera::VirFunctionId::new(0)).unwrap();
        assert!(
            analysis.obligations().iter().any(|record| {
                matches!(
                    record.obligation().kind(),
                    ResourceObligationKind::ResourcePayloadAvailable { .. }
                        | ResourceObligationKind::MemoryInitialized { .. }
                ) && record.obligation().status() == ObligationStatus::Refuted
            }),
            "{:?}",
            analysis.obligations()
        );
        // Execute independently of the verifier result: bits are not an owner,
        // and moving an uninitialized allocation does not initialize its contents.
        let error = nera::interpret(resolved.runtime()).unwrap_err();
        assert!(
            matches!(
                error.kind(),
                VirExecutionErrorKind::UninitializedRead { .. }
                    | VirExecutionErrorKind::MissingResourcePayload { .. }
            ),
            "{error:?}"
        );
    }
}

#[test]
fn node_owner_admission_keeps_recursive_ownership_and_repeated_storage_gated() {
    for (definitions, allocation) in [
        (
            "struct Node { value:&u64, } struct Box { item:Own<Node>, }",
            "alloc<Box>(1)",
        ),
        (
            "enum Node { Empty, Full { value:u64, }, } struct Box { item:Own<Node>, }",
            "alloc<Box>(1)",
        ),
        (
            "struct Node { child:Own<Node>, } struct Box { item:Own<Node>, }",
            "alloc<Box>(1)",
        ),
        (
            "struct Node { child:Own<u64>, } struct Box { item:Own<Node>, }",
            "alloc<Box>(1)",
        ),
        (
            "struct Node { value:u64,next:ptr<Node>, } struct Box { item:Own<Node>, }",
            "alloc<Box>(2)",
        ),
    ] {
        let output = nera::analyze(&nera::SourceFile::from_text(
            "unsupported-node-owner.nera",
            format!(
                "{definitions} fn main()->u64 {{ let box={allocation}; free(box); return 0; }}"
            ),
        ));
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|issue| issue.diagnostic().message().contains("alloc requires")),
            "{:?}",
            output.issues()
        );
    }
}
