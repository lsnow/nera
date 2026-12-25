use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
    verifier::summary::{Knowledge, TreeExit},
};

#[test]
fn product_substitution_checks_the_physical_roots_last_slot_and_entire_second_branch() {
    let db = SourceDatabase::new(
        [
            (
                "orchard",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/orchard.nera"
                )),
            ),
            (
                "harvest",
                include_str!(concat!(
                    env!("CARGO_MANIFEST_DIR"),
                    "/spec/cases/modules/intrusive/harvest.nera"
                )),
            ),
        ]
        .into_iter()
        .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)))
        .collect(),
    )
    .unwrap();
    let session = CompilerSession::modules(db, Default::default(), "harvest::main").unwrap();
    let preview = session.verify("harvest").unwrap();
    assert!(preview.is_checked());
    let report = preview.verification().unwrap();
    let runtime = &preview.validated_unit().unwrap().as_unit().runtime;
    let main = runtime
        .functions
        .iter()
        .find(|f| f.id == runtime.entry)
        .unwrap();
    let make = runtime
        .functions
        .iter()
        .find(|f| report.functions()[&f.id].summary().factory.is_some())
        .unwrap();
    let summary = report.functions()[&make.id].summary();
    assert_eq!(summary.tree_exit(), Some(TreeExit::PairCreated));
    assert!(summary.segment_exit().is_none());
    let Some(Factory::Positions(group)) = &summary.factory else {
        panic!()
    };
    let created = make.blocks[0]
        .instructions
        .iter()
        .filter_map(|op| match op.instruction {
            I::Allocate { pointer_result, .. } => Some(Id::VirAllocationSite(pointer_result.id)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        group.allocations().collect::<Vec<_>>(),
        [1, 5, 6, 7, 2, 3, 4].map(|i| created[i - 1])
    );
    let [(0, k0), (2, k1)] = group.pair.unwrap() else {
        panic!()
    };
    for mutation in 0..7 {
        let mut bad = summary.clone();
        let Knowledge::Known(worlds) = &mut bad.normal_returns else {
            panic!()
        };
        let world = &mut worlds[0].worlds[0];
        match mutation {
            0 => world.resources[0].payloads.swap(0, 1),
            1 => world.resources[0].payloads[1] = world.resources[0].payloads[0].clone(),
            2 => world.resources.swap(1, 3),
            3 => world.links.clear(),
            4 => bad.effects.may_write = Knowledge::Unknown,
            5 => bad.input_resources.clear(),
            _ => bad.results.clear(),
        }
        assert!(bad.tree_exit().is_none(), "mutation {mutation}");
    }
    let block = &main.blocks[0];
    let states = report.functions()[&main.id].cfg().blocks()[&block.id]
        .instruction_states()
        .unwrap();
    let (index, results) = block
        .instructions
        .iter()
        .enumerate()
        .find_map(|(i, op)| match &op.instruction {
            I::Call { results, .. } => Some((i, results)),
            _ => None,
        })
        .unwrap();
    let before = &states[index - 1];
    let after = &states[index];
    let mut mapped = after.clone();
    mapped.predicates = before.predicates.clone();
    mapped.next_predicate_scope = before.next_predicate_scope;
    let mut resources = vec![];
    let mut buffers = BTreeSet::new();
    for n in after.predicates.compositions.values() {
        resources.push((
            n.allocation,
            after.allocation(n.allocation).unwrap().size_bytes(),
        ));
        assert!(n.binding.is_none());
        if let Some((storage, key)) = n.storage {
            buffers.insert(storage);
            assert_eq!(n.parent, None);
            mapped
                .allocation_mut(storage)
                .unwrap()
                .set_resource_payload(
                    key,
                    MovePathState::available(TypedResourcePayload::new(n.pointer, n.permission)),
                )
                .unwrap();
        }
    }
    resources.sort();
    let Id::SummaryInstance { call_site, .. } = resources[0].0 else {
        panic!()
    };
    assert_eq!(buffers.len(), 1);
    let storage = *buffers.first().unwrap();
    assert!(matches!(storage, Id::VirLocalStorageSite(_)));
    let payload = |k| mapped.allocation(storage).unwrap().resource_payload(k);
    assert_ne!(payload(k0), payload(k1));
    assert_eq!(
        &group
            .import(&mapped, &resources, results, call_site)
            .unwrap(),
        after
    );
    for case in 0..8 {
        let mut g = group.clone();
        let mut map = resources.clone();
        let mut state = mapped.clone();
        let buffer = state.allocation_mut(storage).unwrap();
        match case {
            0 => assert!(buffer.set_resource_payload(k1, payload(k0)).unwrap()),
            1 => assert!(
                buffer
                    .set_resource_payload(k1, MovePathState::Moved)
                    .unwrap()
            ),
            2 => {
                buffer.set_resource_payload(k1, payload(k0)).unwrap();
                buffer.set_resource_payload(k0, payload(k1)).unwrap();
            }
            3 => g.pair = Some([(0, k0), (1, k1)]),
            4 => g.pair = Some([(0, k0), (2, k0)]),
            5 => map.swap(0, 2),
            6 => g.nodes[5].1.children[0].slot = None,
            _ => g.nodes[6].1.frozen.as_mut().unwrap()[2] = AbstractPointer::null(),
        }
        let original = state.clone();
        assert!(
            g.import(&state, &map, results, call_site).is_err(),
            "case {case}"
        );
        assert_eq!(state, original);
    }
}
