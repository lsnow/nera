//! Standalone Base proofs are linear even though all physical values are null.
use super::{
    parent_tree::{EMPTY, empty_only},
    *,
};
use VirInstruction as I;
use nera::verifier::{
    PredicateHolder,
    summary::{Knowledge, SummaryValue},
};

fn check(source: &str, n: usize) {
    let v = preview(source);
    assert!(
        v.is_checked(),
        "{:?} {:?}",
        v.frontend_issues(),
        v.diagnostics()
    );
    let vir = v.validated_unit().unwrap();
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    for f in report.functions().values() {
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.cfg().all_obligations_proven() && f.summary().audit_complete);
    }
    let [main, empty, ..] = vir.as_unit().runtime.functions.as_slice() else {
        panic!()
    };
    assert!(matches!(
        empty.signature.results.as_slice(),
        [VirType::Pointer { .. }]
    ));
    assert!(
        empty.blocks[0]
            .instructions
            .iter()
            .all(|i| matches!(i.instruction, I::Constant { .. }))
    );
    let summary = report.functions()[&empty.id].summary();
    let Knowledge::Known(alts) = &summary.normal_returns else {
        panic!()
    };
    let [world] = alts[0].worlds.as_slice() else {
        panic!()
    };
    assert_eq!(world.values[0].value, SummaryValue::Null);
    assert!(world.links.is_empty() && world.resources.is_empty());
    assert_eq!(summary.effects.may_read, Knowledge::Known(vec![]));
    assert_eq!(summary.effects.may_write, Knowledge::Known(vec![]));
    assert_eq!(summary.effects.may_free, Knowledge::Known(vec![]));
    let f = &report.functions()[&main.id];
    let mut count = 0;
    for call in &f.summary().call_uses {
        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
        if call.symbol != empty.name {
            continue;
        }
        count += 1;
        let [w] = call.observation.worlds.as_slice() else {
            panic!()
        };
        assert!(w.resources.is_empty() && w.exit_links.is_empty() && w.entry_links.is_empty());
        assert!(matches!(w.results.as_slice(),[AbstractValue::Pointer(p)] if p.is_exact_null()));
    }
    assert_eq!(count, if n == 0 { 1 } else { 2 });
    let [exit] = f.cfg().returns() else { panic!() };
    assert_eq!(exit.state().predicate_instance_count(), 0);
    assert_eq!(exit.state().allocations().len(), n);
    assert_eq!(run(vir), 42);
}

#[test]
fn no_allocation_no_owner_and_no_hidden_sentinel_even_after_refold() {
    let src = empty_only();
    check(&src, 0);
    check(
        &src.replace(
            "finish Tree(first,nil,nil);",
            "fold Tree(first,nil,nil); unfold Tree(first,nil,nil); finish Tree(first,nil,nil);",
        )
        .replace("Tree", "Branch")
        .replace("empty", "origin"),
        0,
    );
    let local = src.replace(
        "let first=empty();",
        "let first=null<Node>(); fold Tree(first,nil,nil);",
    );
    let v = preview(local.split_once("fn empty()").unwrap().0);
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 42);
}

#[test]
fn a_null_result_still_needs_every_base_constraint_and_grants_no_owner() {
    let src = empty_only().replace("==end) { }", "==end) { exists p:ptr<Node>=prior; p==end; }");
    check(&src, 0);
    let bad = src.replace("p==end;", "p!=end;");
    let v = preview(&bad);
    assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
    assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==bad.find("fold Tree(root").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))));
    for (replacement, site, msg) in [
        (
            "free(first);",
            "free(first);",
            "`free` requires an owner pointer at allocation base",
        ),
        (
            "let v=&*first; let k=v.key; finish Tree(first,nil,nil);",
            "&*first",
            "checked raw borrowing requires one unambiguous existing Own carrier of the pointee type",
        ),
    ] {
        let bad = src.replace("finish Tree(first,nil,nil);", replacement);
        let v = preview(&bad);
        let [issue] = v.frontend_issues() else {
            panic!()
        };
        assert_eq!(
            issue.diagnostic().primary_span().unwrap().start(),
            bad.find(site).unwrap()
        );
        assert_eq!(issue.diagnostic().message(), msg);
        assert!(v.validated_unit().is_none());
    }
}

#[test]
fn equal_null_results_keep_distinct_generations_around_an_owning_call() {
    check(EMPTY, 2);
    let v = preview(EMPTY);
    let main = &v.validated_unit().unwrap().as_unit().runtime.functions[0];
    let block = &main.blocks[0];
    let states = v.verification().unwrap().functions()[&main.id]
        .cfg()
        .blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let mut empties = block.instructions.iter().enumerate().filter_map(|(i, op)| {
        let I::Call { results, .. } = &op.instruction else {
            return None;
        };
        let [slot] = results.as_slice() else {
            return None;
        };
        Some((PredicateHolder(slot.id.get()), &states[i]))
    });
    let (first, before) = empties.next().unwrap();
    let (second, after) = empties.next().unwrap();
    let a = before.empty_predicate_instance(first).unwrap();
    let b = after.empty_predicate_instance(second).unwrap();
    assert!(a.is_folded() && b.is_folded());
    assert_ne!(first, second);
    assert_ne!(a.id(), b.id());
    assert_eq!(after.empty_predicate_instance(first), Some(a));
    assert_eq!(after.predicate_instance_count(), 4);
    assert_eq!(after.allocations().len(), 2);
}

#[test]
fn a_vacant_child_equal_raw_address_or_another_call_cannot_pay_a_base_debt() {
    for (old, new, site) in [
        (
            "unfold Tree(tree,nil,nil)",
            "let vacant=tree.left; unfold Tree(vacant,nil,nil); unfold Tree(tree,nil,nil)",
            "unfold Tree(vacant",
        ),
        ("unfold Tree(first", "unfold Tree(nil", "unfold Tree(nil"),
        (
            "unfold Tree(first",
            "unfold Tree(second",
            "unfold Tree(second",
        ),
        ("unfold Tree(first,nil,nil);", "", "finish Tree(first"),
        (
            "unfold Tree(first",
            "fold Tree(first,nil,nil); unfold Tree(first",
            "fold Tree(first,nil,nil); unfold",
        ),
        (
            "let value=child.key;",
            "let value=child.key; fold Tree(address,nil,nil);",
            "fold Tree(address",
        ),
        (
            "let value=child.key;",
            "let value=child.key; fold Tree(address,address,address);",
            "fold Tree(address",
        ),
    ] {
        let src = EMPTY.replace(old, new);
        let v = preview(&src);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved, "{new}");
        let at = src.rfind(site).unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..}))),"{new}");
        // Erased actions do not make this a verified executable.
        assert_eq!(run(v.validated_unit().unwrap()), 42);
    }
}

#[test]
fn folded_and_open_base_obligations_are_checked_at_real_boundaries() {
    for (src, site, exit) in [
        (
            EMPTY.replace("finish Tree(first,nil,nil);", ""),
            "return value;",
            true,
        ),
        (
            EMPTY
                .replace("unfold Tree(first,nil,nil);", "")
                .replace("finish Tree(first,nil,nil);", ""),
            "return value;",
            true,
        ),
        (
            EMPTY.replace("unfold Tree(first,nil,nil);", "").replace(
                "let tree=make();",
                "unfold Tree(first,nil,nil); let tree=make();",
            ),
            "make();",
            false,
        ),
    ] {
        let v = preview(&src);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==src.find(site).unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateBoundaryRestored{function_exit,..} if function_exit==exit))));
    }
}

#[test]
fn the_factory_must_return_its_only_proved_ssa_not_just_any_null() {
    for ret in [
        "return null<Node>();",
        "let spare=null<Node>(); fold Tree(spare,root,root); return root;",
    ] {
        let src = empty_only().replace("return root;", ret);
        let v = preview(&src);
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
        let at = src.rfind("return ").unwrap();
        assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:true,..}))));
        let main = v.validated_unit().unwrap().as_unit().runtime.entry;
        assert_eq!(
            v.verification().unwrap().functions()[&main]
                .summary()
                .call_uses[0]
                .outcome,
            CallSummaryOutcome::NotClosed
        );
        assert_eq!(run(v.validated_unit().unwrap()), 42);
    }
}
