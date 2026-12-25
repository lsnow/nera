use super::*;
use crate::verifier::summary::{Knowledge, SummaryState};

const DESTROY: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/intrusive-tree-destroy.nera"
));

#[test]
fn consumption_keeps_the_original_external_forest_and_publishes_only_a_complete_transition() {
    let src=DESTROY.replace("let first=make();","let nil=null<Node>();let base=empty();let other=make();let first=make();")
        .replace("return value;","let done=destroy(other); unfold Tree(base,nil,nil);finish Tree(base,nil,nil); return value;")
        +"\nfn empty()->ptr<Node>{let zero=null<Node>();fold Tree(zero,zero,zero);return zero;}\n";
    let v = crate::verification::verify_source(
        &crate::SourceFile::from_text("forest.nera", src),
        Default::default(),
    );
    assert!(
        v.is_checked(),
        "{:?}",
        v.diagnostics().and_then(|d| d.first())
    );
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let [entry, _, drain, _] = u.runtime().functions else {
        panic!()
    };
    let report = v.verification().unwrap();
    let s = report.functions()[&drain.id].summary();
    assert_eq!(s.state, SummaryState::Closed);
    assert!(s.segment_exit().is_none() && crate::verifier::summary::drain::authorized(s));
    assert_eq!(
        s.tree_exit(),
        Some(crate::verifier::summary::TreeExit::Released)
    );
    for mutation in 0..10 {
        let mut bad = s.clone();
        let p = bad.drain.as_mut().unwrap();
        match mutation {
            0 => p.orders[3].swap(0, 1),
            1 => p.orders[2].clear(),
            2 => p.fields.swap(0, 1),
            3 => p.descents.clear(),
            4 => bad.call_uses[0].observation.worlds.clear(),
            5 => bad.effects.may_free = Knowledge::Unknown,
            6 => bad.recursion.as_mut().unwrap().final_recheck = false,
            7 => bad.drain = None,
            8 => {
                std::sync::Arc::make_mut(&mut bad.recursion.as_mut().unwrap().final_candidates)[0]
                    .drain = None
            }
            _ => p.exits.clear(),
        }
        assert!(
            bad.validate_structure(&u, drain.id, Default::default())
                .is_err(),
            "{mutation}"
        );
        assert!(!crate::verifier::summary::drain::authorized(&bad));
        assert!(bad.tree_exit().is_none());
    }
    let b = &entry.blocks[0];
    let states = report.functions()[&entry.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let (i, args, results) = b
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| {
            let I::Call {
                arguments, results, ..
            } = &op.instruction
            else {
                return None;
            };
            (!arguments.is_empty()).then_some((i, arguments, results))
        })
        .unwrap();
    let before = &states[i - 1];
    let after = &states[i];
    let holder = PredicateHolder(args[0].get());
    let selected = reader::Selection::select(before, holder, &mut Default::default()).unwrap();
    assert_eq!(before.predicates.compositions.len(), 10);
    assert_eq!(selected.members.len(), 5);
    assert_eq!(before.predicates.inductive.len(), 1);
    let mut retained = before.predicates.clone();
    for (h, _, id) in &selected.members {
        retained.compositions.remove(h).unwrap();
        assert_eq!(
            after.allocation(*id).unwrap().liveness(),
            LivenessState::Dead
        );
    }
    for n in retained.compositions.values() {
        assert_eq!(
            before.allocation(n.allocation),
            after.allocation(n.allocation)
        );
    }
    assert_eq!(after.predicates, retained);
    assert_eq!(before.next_predicate_scope, after.next_predicate_scope);
    let proof = s.drain.as_ref().unwrap();
    let mut left = LogicBudget::default();
    let ok = consume(before, args, results, proof, &mut left).unwrap();
    assert_eq!(ok.state.predicates, after.predicates);
    assert_eq!(ok.state.allocations, after.allocations);
    assert!(consume(after, args, results, proof, &mut Default::default()).is_err());
    let outside = *retained
        .compositions
        .iter()
        .find(|(_, n)| n.parent.is_none())
        .unwrap()
        .0;
    let nodes = &before.predicates.compositions;
    let child = nodes[&holder].children[0].target.unwrap().0;
    for mutation in 0..9 {
        let mut bad = before.clone();
        let mut args = args.clone();
        let mut proof = proof.clone();
        let mut budget = LogicBudget::default();
        let group = &mut bad.predicates.compositions;
        match mutation {
            0 => args[1] = nodes[&outside].binding.unwrap().permission,
            1 => group.get_mut(&child).unwrap().children[1].slot = None,
            2 => group.get_mut(&outside).unwrap().children[1].slot = None,
            3 => group.get_mut(&holder).unwrap().children.swap(0, 1),
            4 => group.get_mut(&child).unwrap().id = nodes[&holder].id,
            5 => bad.predicates.inductive.values_mut().next().unwrap().folded = false,
            6 => proof.orders[3].pop().map(|_| ()).unwrap(),
            7 => proof.orders[3][1] = proof.orders[3][0],
            _ => budget.charge(left.remaining() + 1).unwrap(),
        }
        let saved = bad.clone();
        let result = bad.try_replace(|input| {
            consume(input, &args, results, &proof, &mut budget).map(|c| c.state)
        });
        assert!(result.is_err(), "{mutation}");
        assert_eq!(bad, saved);
    }
}
