//! Keep the frozen 8.6.1 HIR overlay independent from the new VIR inventory.
use super::*;
use crate::verification::costs::SourceCost;
use std::collections::BTreeSet;

pub(super) fn row(s: SourceCost, hir: &HirProgram, module: Option<&str>) -> String {
    let ids: BTreeSet<_> = hir
        .functions()
        .iter()
        .filter(|f| {
            module
                .is_none_or(|name| hir.module(f.module).unwrap().path.segments().join("::") == name)
        })
        .map(|f| f.id)
        .collect();
    assert_eq!(
        ids.len(),
        s.functions,
        "baseline requires concrete non-generic functions"
    );
    let specs = hir.specs();
    let uses = specs
        .predicate_interfaces
        .iter()
        .filter(|p| ids.contains(&p.function))
        .count();
    let assertions = hir
        .contracts()
        .iter()
        .filter(|c| ids.contains(&c.function))
        .flat_map(|c| &c.clauses)
        .filter(|id| {
            matches!(
                specs.clauses[id.index()].root,
                hir::HirSpecRoot::Assertion(_)
            )
        })
        .count();
    assert_eq!(s.lifetimes, 0);
    format!(
        "{} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        s.functions,
        s.statements,
        s.asserts,
        s.requires,
        s.ensures,
        s.frames,
        s.invariants,
        s.predicates,
        s.witnesses,
        s.actions,
        s.helpers,
        s.applications,
        s.lifetimes,
        uses,
        assertions
    )
}
#[test]
fn syntax_counts_ignore_trivia_and_keep_runtime_asserts() {
    let read =
        |text| SourceCost::parse(&SourceFile::from_text("sample.nera", text), false).unwrap();
    let s = read("fn main()->u64 { if true { assert true; } return 1; }");
    assert_eq!(
        s,
        read("// requires x; invariant true; 'a\nfn main()->u64{if true{assert true;}return 1;}")
    );
    assert_eq!(
        (s.statements, s.asserts, s.requires, s.lifetimes),
        (3, 1, 0, 0)
    );
}
