use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    session::protocol::{Buffer, Case as Arm, Failure, Flow, Operation, Resource, Slot},
    verification::costs::measure,
};

#[path = "protocols/selection.rs"]
mod selection;

// Same module order as the original R.1 inventory. Count static sites,
// unreachable sites, and guarded applications separately.
const PROFILE: [(usize, usize, usize, usize, usize, usize); 11] = [
    (7, 20, 0, 69, 31, 220),
    (5, 35, 0, 132, 23, 345),
    (5, 43, 0, 165, 23, 419),
    (5, 5, 0, 5, 40, 95),
    (1, 1, 0, 1, 4, 11),
    (5, 8, 0, 8, 20, 64),
    (6, 8, 0, 8, 25, 74),
    (3, 7, 0, 7, 17, 55),
    (5, 13, 5, 8, 25, 79),
    (3, 5, 0, 5, 16, 47),
    (4, 7, 0, 7, 21, 63),
];

#[test]
fn all_public_exits_rebuild_the_original_independent_proofs() {
    let mut count = 0;
    let mut calls = 0;
    let mut cases = (0, 0);
    for ((lib, source, client, app), profile) in architecture::CASES.into_iter().zip(PROFILE) {
        let signed = provider(lib, source);
        let only = caller(client, app, "main");
        let proof = only.verify_caller(client, &[signed.root()]).unwrap();
        let (got, cost) = measure(|| proof.replay_protocols(&mut LogicBudget::default()));
        let got = got.unwrap_or_else(|e| panic!("{lib}: {e:?}"));
        assert_eq!(cost.programs, 1);
        assert_eq!(got.calls, proof.calls().len());
        assert_eq!(Some(&got), proof.protocols());
        count += got.operations.len();
        calls += got.calls;
        let full = CompilerSession::modules(
            db(&[(lib, source), (client, app)]),
            Default::default(),
            format!("{client}::main"),
        )
        .unwrap();
        let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
        let checked = linked
            .replay_protocols(&full, &mut LogicBudget::default())
            .unwrap_or_else(|e| panic!("{lib}: {e:?}"));
        authority::routes(lib, client, &linked, &checked);
        assert_eq!(checked.sites, got.calls);
        assert_eq!(checked.caller, got);
        cases.0 += checked.unreachable;
        cases.1 += checked.observations;
        if matches!(lib, "chain" | "splice" | "nursery") {
            let prod = linked.checked_protocols().unwrap();
            assert_eq!(prod.caller, got);
            assert_eq!(
                (prod.sites, prod.unreachable, prod.observations),
                (checked.sites, checked.unreachable, checked.observations)
            );
            let mut counts = prod.conservation.values().copied().collect::<Vec<_>>();
            counts.sort();
            if lib == "chain" {
                assert_eq!(counts, [(1, 238), (1, 254), (2, 52), (2, 82), (2, 564)]);
                assert_eq!(prod.logic_steps, 1233);
            } else if lib == "splice" {
                assert_eq!(
                    counts,
                    [(1, 22), (1, 35), (1, 36), (1, 309), (2, 52), (2, 514)]
                );
                assert_eq!(prod.logic_steps, 1016);
            } else {
                assert_eq!(counts, [(1, 172)]);
                assert_eq!(prod.logic_steps, 213);
            }
            assert!(checked.conservation.is_empty());
        }
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(if lib == "bump" { 49 } else { 42 })]
        );
        assert_eq!(
            (
                got.operations.len(),
                got.calls,
                checked.unreachable,
                checked.observations,
                got.logic_steps,
                checked.logic_steps
            ),
            profile,
            "{lib}"
        );
        for (key, op) in &got.operations {
            assert!(proof.calls().iter().any(|c| c.target == *key));
            let InterfaceDeclarationIdentity::Named { name, .. } = key else {
                panic!()
            };
            roles(lib, name, op);
        }
    }
    assert_eq!((count, calls, cases), (49, 152, (5, 415)));
}

fn roles(lib: &str, name: &str, op: &Operation) {
    use Flow::*;
    use Resource::*;
    if (lib, name) == ("relocate", "take") {
        assert_eq!(op.branches.len(), 2);
        let (miss, hit) = (&op.branches[0], &op.branches[1]);
        assert_eq!((miss.case, hit.case), (Arm::Miss, Arm::Hit));
        let [Deliver { inputs, outputs }] = miss.flows.as_slice() else {
            panic!()
        };
        assert_eq!(inputs, &[0]);
        assert_eq!(outputs[0].resource, op.inputs[&0]);
        assert_eq!(outputs[0].root, Some(0));
        let [Deliver { inputs, outputs }] = hit.flows.as_slice() else {
            panic!()
        };
        assert_eq!(inputs, &[0]);
        let [rest, item] = outputs.as_slice() else {
            panic!()
        };
        assert_eq!((&rest.slot, &item.slot), (&Slot::Remainder, &Slot::Member));
        assert_eq!((rest.root, item.root), (Some(0), None));
        assert!(matches!((&rest.resource,&item.resource),(Segment(a),Detached(b)) if a==b));
        return;
    }
    assert_eq!(op.branches.len(), 1);
    let flows = op.branches[0].flows.as_slice();
    match (lib, name) {
        ("bump", "reserve") | ("buddy", "view") => assert!(matches!(
            flows,
            [Restore {
                parameter: 0,
                view: true
            }]
        )),
        ("regions", _) => {
            assert!(matches!(op.inputs[&0], MutableRecord(_)));
            assert!(matches!(
                flows,
                [Restore {
                    parameter: 0,
                    view: false
                }]
            ));
        }
        ("pool", "take") => {
            assert!(matches!(op.buffers.as_slice(), [Buffer::Result(_)]));
            assert!(matches!(
                flows,
                [Restore {
                    parameter: 0,
                    view: false
                }]
            ));
        }
        ("bump", "grow") => {
            let [Release(0), Deliver { inputs, outputs }] = flows else {
                panic!()
            };
            assert!(inputs.is_empty());
            assert_ne!(op.inputs[&0], outputs[0].resource);
        }
        ("splice", "insert") => {
            assert!(matches!(
                op.buffers.as_slice(),
                [
                    Buffer::Argument { parameter: 0, .. },
                    Buffer::Argument { parameter: 1, .. },
                    Buffer::Result(_)
                ]
            ));
            let [Deliver { inputs, outputs }] = flows else {
                panic!()
            };
            assert_eq!(inputs, &[0, 1]);
            assert_eq!(outputs.len(), 1);
            assert!(matches!(outputs[0].resource, Package(_)));
        }
        ("nursery", "graft") | ("orchard", "transplant") => {
            assert!(matches!(op.buffers.as_slice(), [Buffer::Result(_)]));
            let [Deliver { inputs, outputs }] = flows else {
                panic!()
            };
            assert_eq!(outputs.len(), 2);
            for (i, result) in outputs.iter().enumerate() {
                assert!(matches!(result.resource, Tree(_)));
                assert!(matches!(result.slot,Slot::Field{ordinal,..} if ordinal==i));
                assert_eq!(result.root, if name == "graft" { Some(i) } else { None });
            }
            assert_eq!(inputs.len(), if name == "graft" { 2 } else { 0 });
        }
        ("relocate", "insert") => assert!(matches!(op.inputs[&1], Detached(_))),
        ("graph", "walk") => {
            assert!(flows.is_empty() && op.inputs.is_empty() && op.buffers.is_empty())
        }
        _ => {}
    }
}
