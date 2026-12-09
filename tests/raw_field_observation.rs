#[path = "support/frontend_checks.rs"]
mod frontend_checks;

use nera::{CfgAnalysisConfig, ObligationStatus, ResourceObligationKind, verify_program};

fn source(body: &str) -> String {
    format!(
        "struct Link {{ next: ptr<u64>, prev: ptr<u64>, }}
        fn main() -> u64 {{ let mut values = [20, 22]; {body} return 42; }}"
    )
}

#[test]
fn actual_field_stores_loads_and_object_copies_preserve_address_equality() {
    for body in [
        "let node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         assert node.next == &raw mut values[1]; assert node.prev == &raw mut values[0];",
        "let node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         let copy = node; assert copy.next == &raw mut values[1]; assert copy.prev == &raw mut values[0];",
        "let mut node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         node.next = &raw mut values[0]; assert node.next == node.prev;",
        "let mut node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         let old = node.next; node.next = &raw mut values[0];
         assert old == &raw mut values[1]; assert node.next != old;",
        "let node = alloc<Link>(1); *node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         assert node.next == &raw mut values[1]; free(node);",
    ] {
        frontend_checks::checked("raw-field.nera", &source(body), 42);
    }
}

#[test]
fn recursive_node_layout_binds_actual_next_and_prev_fields() {
    frontend_checks::checked(
        "raw-node-observations.nera",
        "
        struct Node { value: u64, next: ptr<Node>, prev: ptr<Node>, }
        fn main() -> u64 {
            let a = alloc<Node>(1); let b = alloc<Node>(1);
            let pa = &raw mut *a; let pb = &raw mut *b;
            a.value = 20; a.next = pb; a.prev = pa;
            b.value = 22; b.next = pb; b.prev = pa;
            assert a.next == pb; assert b.prev == pa;
            let answer = a.value + b.value;
            free(b); free(a); return answer;
        }",
        42,
    );
}

fn check_status(source: &str, expected: ObligationStatus) {
    let output = frontend_checks::accepted("raw-field-negative.nera", source);
    let resolved = output.vir().unwrap().resolve().unwrap();
    let report = verify_program(&resolved, CfgAnalysisConfig::default()).unwrap();
    assert!(!report.is_memory_checked_core0());
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| f.cfg().obligations())
            .any(|o| matches!(
                o.obligation().kind(),
                ResourceObligationKind::CheckTrue { .. }
            ) && o.obligation().status() == expected),
        "{:#?}",
        report.diagnostics()
    );
}

#[test]
fn overwrites_and_wrong_endpoints_fail_the_actual_check() {
    for body in [
        "let node = Link { next: &raw mut values[1], prev: &raw mut values[0] }; assert node.next == node.prev;",
        "let mut node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         node.next = &raw mut values[0]; assert node.next == &raw mut values[1];",
        "let mut node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
         node = Link { next: &raw mut values[0], prev: &raw mut values[1] };
         assert node.next == &raw mut values[1];",
    ] {
        check_status(&source(body), ObligationStatus::Refuted);
    }
}

#[test]
fn calls_and_retired_referents_do_not_reuse_current_field_observations() {
    check_status(
        &format!(
            "{}
        fn change(node: &mut Link, address: ptr<u64>) {{ node.next = address; return; }}",
            source(
                "let mut node = Link { next: &raw mut values[1], prev: &raw mut values[0] };
            change(&mut node, &raw mut values[0]); assert node.next == &raw mut values[1];"
            )
        ),
        ObligationStatus::Unknown,
    );
    check_status(
        "struct Link { next: ptr<u64>, }
        fn main() -> u64 { let owner = alloc<u64>(1); *owner = 42;
        let old = &raw mut *owner; let node = Link { next: old }; free(owner);
        assert node.next == old; return 42; }",
        ObligationStatus::Unknown,
    );
}

#[test]
fn distinct_allocation_ids_do_not_prove_machine_address_inequality() {
    check_status(
        "struct Link { next: ptr<u64>, prev: ptr<u64>, }
        fn main() -> u64 { let mut a = 20; let mut b = 22;
        let node = Link { next: &raw mut a, prev: &raw mut b };
        assert node.next != node.prev; return 42; }",
        ObligationStatus::Unknown,
    );
}

#[test]
fn ordinary_cfg_edges_preserve_only_the_current_stored_addresses() {
    frontend_checks::checked(
        "raw-field-cfg.nera",
        "
        struct Link { next: ptr<u64>, }
        fn main() -> u64 { return observe(false); }
        fn observe(choose: bool) -> u64 {
            let mut values = [20, 22];
            let mut node = Link { next: &raw mut values[0] };
            if choose { node.next = &raw mut values[1]; }
            else { node.next = &raw mut values[1]; }
            assert node.next == &raw mut values[1]; return 42;
        }",
        42,
    );
}

#[test]
fn a_loaded_address_does_not_create_dereference_authority() {
    let output = nera::analyze(&nera::SourceFile::from_text(
        "raw-authority.nera",
        source(
            "let node = Link { next: &raw mut values[1], prev: &raw mut values[0] }; let address = node.next; let value = *address;",
        ),
    ));
    assert!(output.vir().is_none());
    assert!(
        output.issues().iter().any(|issue| issue
            .diagnostic()
            .message()
            .contains("no access permission")),
        "{:?}",
        output.issues()
    );
}

#[test]
fn typed_null_constants_fields_copies_and_replacements_preserve_current_addresses() {
    for body in [
        "let a = null<u64>(); let b = null<u64>(); assert a == b;",
        "let node = Link {next:null<u64>(),prev:null<u64>()}; assert node.next == null<u64>(); assert node.next == node.prev;",
        "let node = Link {next:null<u64>(),prev:null<u64>()}; let copy = node; assert copy.next == null<u64>();",
        "let mut node = Link {next:&raw mut values[0],prev:null<u64>()}; node.next = null<u64>(); assert node.next == node.prev;",
        "let mut node = Link {next:null<u64>(),prev:null<u64>()}; let old = node.next; node.next = &raw mut values[0]; assert old == null<u64>(); assert node.next != old; assert null<u64>() != node.next;",
        "let node = alloc<Link>(1); *node = Link {next:null<u64>(),prev:null<u64>()}; assert node.next == null<u64>(); free(node);",
    ] {
        frontend_checks::checked("raw-null-field.nera", &source(body), 42);
    }
    frontend_checks::checked(
        "raw-null-join.nera",
        "
        struct Link { next:ptr<u64>, }
        fn main()->u64 { return observe(false); }
        fn observe(choose:bool)->u64 { let mut value = 42;
            let mut node = Link {next:&raw mut value};
            if choose {node.next = null<u64>();} else {node.next = null<u64>();}
            assert node.next == null<u64>(); return 42;
        }",
        42,
    );
}

#[test]
fn false_null_guards_are_refuted_and_calls_cannot_keep_stale_null_facts() {
    for body in [
        "let node = Link {next:null<u64>(),prev:null<u64>()}; assert node.next != null<u64>();",
        "let node = Link {next:null<u64>(),prev:&raw mut values[0]}; assert node.next == node.prev;",
        "let mut node = Link {next:null<u64>(),prev:null<u64>()}; node.next = &raw mut values[0]; assert node.next == null<u64>();",
    ] {
        check_status(&source(body), ObligationStatus::Refuted);
    }
    check_status(
        &format!(
            "{}
        fn change(node:&mut Link, address:ptr<u64>) {{node.next = address; return;}}",
            source(
                "let mut node = Link {next:null<u64>(),prev:null<u64>()}; change(&mut node,&raw mut values[0]); assert node.next == null<u64>();"
            )
        ),
        ObligationStatus::Unknown,
    );
    check_status(
        "fn main()->u64 {return observe(null<u64>());}
        fn observe(p:ptr<u64>)->u64 {assert p == null<u64>(); return 42;}",
        ObligationStatus::Unknown,
    );
    check_status(
        "fn main()->u64 {let owner = alloc<u64>(1); let old = &raw mut *owner;
        free(owner); assert old != null<u64>(); return 42;}",
        ObligationStatus::Unknown,
    );
}

#[test]
fn stored_null_never_grants_dereference_authority() {
    let output = nera::analyze(&nera::SourceFile::from_text(
        "null-authority.nera",
        source(
            "let node = Link {next:null<u64>(),prev:null<u64>()}; let address = node.next; let value = *address;",
        ),
    ));
    assert!(output.vir().is_none());
    assert!(
        output
            .issues()
            .iter()
            .any(|i| i.diagnostic().message().contains("no access permission")),
        "{:?}",
        output.issues()
    );
}
