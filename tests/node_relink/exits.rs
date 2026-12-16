//! Review R1: a later consumer may overwrite a bad edge. Check the actual
//! producer's last structural assertions, independently of any consumer.
use super::*;

fn reject_exit(
    function: &str,
    field: &str,
    expected: &str,
    status: ObligationStatus,
    edit: impl FnOnce(&str) -> String,
) {
    let start = NODES.find(&format!("pub fn {function}(")).unwrap();
    let end = start + NODES[start..].find("\n}").unwrap();
    let body = &NODES[start..end];
    let changed = edit(body);
    assert_ne!(body, changed, "{function}: {field}");
    let claim = format!("assert {field} == {expected};");
    let site = start + changed.rfind(&claim).unwrap();
    let mut nodes = NODES.to_owned();
    nodes.replace_range(start..end, &changed);
    let unit = fixture::modules(&nodes);
    let resolved = unit.resolve().unwrap();
    let report = nera::verify_program(&resolved, Default::default()).unwrap();
    let symbol = format!("nodes::{function}");
    let id = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == symbol)
        .unwrap()
        .id;
    assert!(!report.is_memory_checked_core0(), "{symbol}: {claim}");
    assert!(
        report.functions()[&id].cfg().obligations().iter().any(|o| {
            matches!(o.obligation().kind(), K::CheckTrue { .. })
                && o.finding().source_span().start() == site
                && o.obligation().status() == status
        }),
        "{symbol}: expected {status:?} at {claim}"
    );
}

#[test]
fn review_r1_producers_reject_each_wrong_edge_before_returning_owners() {
    let null = "null<Node>()";
    let left = "&raw mut *left";
    let item = "&raw mut *item";
    let right = "&raw mut *right";
    for (function, field, expected, wrong) in [
        ("single", "p.prev", null, "&raw mut *p"),
        ("single", "p.next", null, "&raw mut *p"),
        ("adjacent", "left.prev", null, right),
        ("adjacent", "right.next", null, left),
        ("adjacent", "left.next", right, null),
        ("adjacent", "right.prev", left, null),
        ("insert", "left.prev", null, right),
        ("insert", "right.next", null, left),
        ("insert", "left.next", item, right),
        ("insert", "right.prev", item, left),
        ("insert", "item.prev", left, right),
        ("insert", "item.next", right, left),
        ("remove", "left.prev", null, right),
        ("remove", "right.next", null, left),
        ("remove", "left.next", right, item),
        ("remove", "right.prev", left, item),
        ("remove", "item.prev", null, left),
        ("remove", "item.next", null, right),
    ] {
        // A failed refinement returns the generic report. Distinct symbolic
        // input bases need not be provably unequal there, unlike null vs base.
        let status = if expected != null && wrong != null {
            ObligationStatus::Unknown
        } else {
            ObligationStatus::Refuted
        };
        reject_exit(function, field, expected, status, |body| {
            // Insert the bad store after all legitimate updates, not before
            // remove's input checks. Keep all other fields and owners intact.
            let marker = if function == "single" {
                "assert p.prev"
            } else {
                "assert left.prev"
            };
            body.replacen(marker, &format!("{field}={wrong};\n    {marker}"), 1)
        });
    }
}

#[test]
fn review_r1_adjacent_cannot_omit_a_link_that_insert_would_overwrite() {
    for (field, target) in [
        ("left.next", "&raw mut *right"),
        ("right.prev", "&raw mut *left"),
    ] {
        reject_exit(
            "adjacent",
            field,
            target,
            ObligationStatus::Refuted,
            |body| body.replace(&format!("{field}={target};"), ""),
        );
    }
}
