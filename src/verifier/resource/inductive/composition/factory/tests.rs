use super::*;
use crate::verifier::inductive::boundary::caller::factory::Factory;
mod product;
const INPUT: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/spec/cases/verify/intrusive-tree-factory.nera"
));

#[test]
fn import_rechecks_both_frames_and_the_entire_private_substitution_before_publication() {
    let v = crate::verification::verify_source(
        &crate::SourceFile::from_text("factory.nera", INPUT),
        Default::default(),
    );
    assert!(v.is_checked());
    let vir = v.validated_unit().unwrap().as_unit();
    let [main, make] = vir.runtime.functions.as_slice() else {
        panic!()
    };
    let report = v.verification().unwrap();
    let summary = report.functions()[&make.id].summary();
    assert!(summary.segment_exit().is_none());
    assert_eq!(
        summary.tree_exit(),
        Some(crate::verifier::summary::TreeExit::Created)
    );
    for mutation in 0..4 {
        use crate::verifier::summary::Knowledge;
        let mut bad = summary.clone();
        let Knowledge::Known(alts) = &mut bad.normal_returns else {
            panic!()
        };
        let world = &mut alts[0].worlds[0];
        match mutation {
            0 => world.links.clear(),
            1 => world.resources.swap(1, 2),
            2 => bad.effects.may_free = Knowledge::Unknown,
            _ => bad.results.clear(),
        }
        assert!(bad.tree_exit().is_none());
    }
    let Some(Factory::Positions(group)) = &summary.factory else {
        panic!()
    };
    let b = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&b.id]
        .instruction_states()
        .unwrap();
    let (index, results) = b
        .instructions
        .iter()
        .enumerate()
        .filter_map(|(i, op)| {
            if let I::Call { results, .. } = &op.instruction {
                Some((i, results))
            } else {
                None
            }
        })
        .nth(1)
        .unwrap();
    let before = &states[index - 1];
    let after = &states[index];
    let root = PredicateHolder(results[0].id.get());
    let node = &after.predicates.compositions[&root];
    let Id::SummaryInstance {
        call_site,
        resource: 0,
    } = node.allocation
    else {
        panic!()
    };
    let mut resources = vec![];
    let mut todo = vec![root];
    while let Some(h) = todo.pop() {
        let n = &after.predicates.compositions[&h];
        assert_eq!(n.binding.is_some(), h == root);
        assert_eq!(n.attached, h != root);
        assert_eq!(
            n.allocation,
            Id::SummaryInstance {
                call_site,
                resource: resources.len() as u32
            }
        );
        resources.push((
            n.allocation,
            after.allocation(n.allocation).unwrap().size_bytes(),
        ));
        todo.extend(
            n.children
                .iter()
                .rev()
                .filter_map(|e| e.target.map(|(h, _)| h)),
        );
    }
    assert_eq!(resources.len(), 4);
    let mut mapped = after.clone();
    mapped.predicates = before.predicates.clone();
    mapped.next_predicate_scope = before.next_predicate_scope;
    *mapped.value_mut(results[1].id).unwrap() = AbstractValue::Permission(node.permission);
    assert!(preserves_frame(before, &mapped, &resources));
    let mut lost = mapped.clone();
    lost.predicates.compositions.clear();
    // Even a locally valid empty ledger cannot replace a retained forest.
    check_frame(&lost).unwrap();
    assert!(!preserves_frame(before, &lost, &resources));
    let accepted = group
        .import(&mapped, &resources, results, call_site)
        .unwrap();
    assert_eq!(&accepted, after);
    assert!(
        group
            .import(&accepted, &resources, results, call_site)
            .is_err()
    );
    let mut links = group.links.clone();
    links.pop();
    assert!(!group.covers(&links));
    links.push(links[0].clone());
    assert!(!group.covers(&links));
    for case in 0..13 {
        let mut map = resources.clone();
        let mut g = group.clone();
        let mut input = mapped.clone();
        let mut site = call_site;
        match case {
            0 => map.swap(1, 3),
            1 => map[3] = map[2],
            2 => map[3].1 -= 1,
            3 => {
                map.pop();
            }
            4 => site += 1,
            5 => g.nodes[0].1.children[1].slot = None,
            6 => g.nodes[0].1.children.swap(0, 1),
            7 => g.nodes[2].1.parent = g.nodes[3].1.parent,
            8 => g.nodes[3].1.frozen.as_mut().unwrap()[2] = AbstractPointer::null(),
            9 => g.nodes[3].1.permission.mark_consumed(),
            10 => g.nodes[1].1.children[1].slot.as_mut().unwrap().source = None,
            11 => {
                input
                    .predicates
                    .compositions
                    .values_mut()
                    .find(|n| n.parent.is_none())
                    .unwrap()
                    .children[1]
                    .slot = None
            }
            _ => {
                let link = g
                    .links
                    .iter()
                    .find(|l| {
                        l.source == ResourceName::Fresh(3)
                            && l.target == LinkTarget::Base(ResourceName::Fresh(0))
                    })
                    .unwrap();
                input
                    .allocation_mut(map[3].0)
                    .unwrap()
                    .record_address_content(link.range, link.access, AbstractPointer::null());
            }
        }
        let original = input.clone();
        assert!(
            g.import(&input, &map, results, site).is_err(),
            "case {case}"
        );
        assert_eq!(input, original);
    }
}
