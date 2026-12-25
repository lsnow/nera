use super::*;
use crate::verifier::summary::Knowledge;

const WALK: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/intrusive-tree-walk.nera"
));

#[test]
fn the_reader_rebinds_one_root_and_rechecks_its_siblings_and_the_outside_frame() {
    let src = WALK
        .replace(
            "let original=make();",
            "let base=empty(); let other=make(); let original=make();",
        )
        .replace(
            "return answer;",
            "unfold Tree(other,nil,nil) as (a,b); let p=&raw mut *other;
        unfold Tree(a,nil,p) as (_,c); let q=&raw mut *a;
        unfold Tree(c,nil,q) as (d,_); let r=&raw mut *c;
        unfold Tree(d,nil,r); unfold Tree(b,nil,p);
        free(d); free(c); free(a); free(b); free(other);
        unfold Tree(base,nil,nil); finish Tree(base,nil,nil); return answer;",
        )
        + "\nfn empty()->ptr<Node> {let zero=null<Node>(); fold Tree(zero,zero,zero); return zero;}\n";
    let v = crate::verification::verify_source(
        &crate::SourceFile::from_text("walk.nera", src),
        Default::default(),
    );
    assert!(
        v.is_checked(),
        "{:?}",
        v.diagnostics().and_then(|d| d.first())
    );
    let u = v.validated_unit().unwrap().resolve().unwrap();
    let [entry, _, walk, _] = u.runtime().functions else {
        panic!()
    };
    let report = v.verification().unwrap();
    let s = report.functions()[&walk.id].summary();
    assert!(s.segment_exit().is_none());
    assert_eq!(
        s.tree_exit(),
        Some(crate::verifier::summary::TreeExit::Returned)
    );
    assert_eq!(s.effects.may_write, Knowledge::Known(vec![]));
    assert_eq!(s.effects.may_free, Knowledge::Known(vec![]));
    assert!(matches!(&s.effects.may_read,Knowledge::Known(rs) if !rs.is_empty()));
    for case in 0..6 {
        let mut bad = s.clone();
        let p = bad.inductive.as_mut().unwrap();
        match case {
            0 => p.branching = false,
            1 => p.consumes_segment = true,
            2 => bad.effects.may_write = Knowledge::Unknown,
            3 => bad.effects.may_free = Knowledge::Unknown,
            4 => {
                p.returns.pop();
            }
            _ => {
                let Knowledge::Known(alts) = &mut bad.normal_returns else {
                    panic!()
                };
                alts.last_mut().unwrap().worlds.pop();
            }
        }
        assert!(bad.tree_exit().is_none());
        assert!(
            bad.validate_structure(&u, walk.id, Default::default())
                .is_err(),
            "{case}"
        );
    }
    let b = &entry.blocks[0];
    let states = report.functions()[&entry.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let mut calls = 0;
    for (i, op) in b.instructions.iter().enumerate() {
        let I::Call {
            arguments, results, ..
        } = &op.instruction
        else {
            continue;
        };
        if arguments.is_empty() {
            continue;
        }
        calls += 1;
        let before = &states[i - 1];
        let after = &states[i];
        let holder = PredicateHolder(arguments[0].get());
        let dest = PredicateHolder(results[0].id.get());
        let binding = PredicateBinding {
            pointer: results[0].id,
            permission: results[1].id,
        };
        let select =
            |state: &ResourceState| Selection::select(state, holder, &mut Default::default());
        let prepared = select(before).unwrap();
        assert_eq!(prepared.members.len(), 5);
        let nodes = &before.predicates.compositions;
        assert_eq!(nodes.len(), 10);
        assert_eq!(before.predicates.inductive.len(), 1);
        assert_eq!(before.predicates.inductive, after.predicates.inductive);
        assert_eq!(before.allocations(), after.allocations());
        assert_eq!(before.next_predicate_scope, after.next_predicate_scope);
        let mut original = before.predicates.clone();
        let mut root = original.compositions.remove(&holder).unwrap();
        root.binding = Some(binding);
        original.compositions.insert(dest, root);
        assert_eq!(after.predicates, original);
        let mut budget = LogicBudget::default();
        let replay = prepared
            .resume(before, holder, binding, &mut budget)
            .unwrap();
        assert_eq!(replay.predicates, after.predicates);
        let mut short = LogicBudget::default();
        short.charge(budget.remaining() + 1).unwrap();
        assert!(
            select(before)
                .unwrap()
                .resume(before, holder, binding, &mut short)
                .is_err()
        );
        let other = *nodes
            .iter()
            .find(|(h, n)| **h != holder && n.parent.is_none())
            .unwrap()
            .0;
        let child = nodes[&holder].children[0].target.unwrap().0;
        assert!(Selection::select(before, child, &mut Default::default()).is_err());
        for case in 0..5 {
            let mut bad = before.clone();
            let group = &mut bad.predicates.compositions;
            match case {
                0 => group.get_mut(&holder).unwrap().children.swap(0, 1),
                1 => group.get_mut(&child).unwrap().children[1].slot = None,
                2 => group.get_mut(&other).unwrap().children[1].slot = None,
                3 => group.get_mut(&holder).unwrap().binding = nodes[&other].binding,
                _ => bad.predicates.inductive.values_mut().next().unwrap().folded = false,
            }
            let saved = bad.clone();
            assert!(select(&bad).is_err());
            assert!(
                select(before)
                    .unwrap()
                    .resume(&bad, holder, binding, &mut Default::default())
                    .is_err()
            );
            assert_eq!(bad, saved);
        }
    }
    assert_eq!(calls, 2);
}
