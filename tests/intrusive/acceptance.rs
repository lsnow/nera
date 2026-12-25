//! One real client of the combined protocol. The five constructor worlds,
//! not the finite factory, establish the result for an arbitrary spine.
use super::{relocate_tests::output, stream_tests::owners, *};
use nera::{
    interface_contract::SealedExit,
    predicate_logic::LogicBudget,
    verifier::inductive::extraction::{
        Case,
        sequence::{Selector, SequenceSpec},
    },
};
use std::collections::BTreeSet;

fn client(src: &str) -> CompilerSession {
    CompilerSession::modules(db(&[("rehome", src)]), Default::default(), "rehome::main").unwrap()
}

#[test]
fn one_opaque_client_edits_each_logical_position_and_returns_to_empty() {
    let lib = acceptance_library();
    let issuer = CompilerSession::new(db(&[("relocate", &lib)]), Default::default()).unwrap();
    let signed = issuer.verify_provider("relocate").unwrap();
    assert_eq!(signed.verified_function_count(), 6);
    let mut budget = LogicBudget::default();
    let take = issuer
        .verify_provider_sequence(
            &signed,
            "take",
            SequenceSpec::first_internal(Selector::Field("key")),
            &mut budget,
        )
        .unwrap();
    let insert = issuer
        .verify_provider_sequence(&signed, "insert", SequenceSpec::after_root(), &mut budget)
        .unwrap();
    assert_eq!((take.equations.len(), insert.equations.len()), (5, 2));
    for (key, position) in [(11, Some(1)), (22, Some(2)), (42, Some(3)), (0, None)] {
        let app = ACCEPTANCE.replace("let key=22;", &format!("let key={key};"));
        let only = client(&app);
        let proof = only.verify_caller("rehome", &[signed.root()]).unwrap();
        let imports = &proof.assumptions()["relocate"];
        for (kind, count) in [
            (SealedExit::SegmentCreated, 2),
            (SealedExit::SegmentReturned, 4),
            (SealedExit::SegmentExtracted, 3),
            (SealedExit::SegmentInserted, 1),
            (SealedExit::SegmentReleased, 7),
        ] {
            assert_eq!(
                proof
                    .calls()
                    .iter()
                    .filter(|c| imports.exits[&c.target] == kind)
                    .count(),
                count
            );
        }
        let full = rehome(&lib, &app);
        let analysis = full.analyze("rehome").unwrap();
        let c = analysis.source_costs().unwrap()["rehome"];
        assert_eq!(
            (
                c.contracts(),
                c.actions,
                c.predicates,
                c.lifetimes,
                c.asserts
            ),
            (0, 0, 0, 0, 0)
        );
        let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
        linked.replay(&full).unwrap();
        let unit = linked.validated_unit();
        let report = linked.preview().verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        assert!(report.functions().values().all(|f| f.is_verified()
            && f.summary().audit_complete
            && f.summary().state == SummaryState::Closed));
        let extract = report
            .functions()
            .values()
            .find_map(|f| f.summary().extraction.as_ref())
            .unwrap();
        let entry = &report.functions()[&unit.as_unit().runtime.entry];
        let [left, right, early, empty, first, tail @ ..] = entry.summary().call_uses.as_slice()
        else {
            panic!()
        };
        let mut a = owners(left, true);
        let b = owners(right, true);
        let all = a.iter().chain(&b).copied().collect::<BTreeSet<_>>();
        assert_eq!((a.len(), b.len(), all.len()), (5, 2, 7));
        assert_eq!(owners(early, false), a);
        assert_eq!(owners(empty, false), b);
        assert_eq!(owners(first, false), a);
        let case = |c: &nera::verifier::summary::CallSummaryUse| {
            extract.exits[c.observation.worlds[0].return_evidence].0
        };
        if let Some(i) = position {
            let [place, single, old, discard, repeated, final_walk, release] = tail else {
                panic!()
            };
            let x = a.remove(i);
            assert_eq!(output(first), x);
            assert_eq!(
                case(first),
                if i == 1 { Case::Here } else { Case::ThereHit }
            );
            assert_eq!(output(place), b[0]);
            let actual = place.observation.worlds[0]
                .resources
                .iter()
                .map(|r| r.allocation)
                .collect::<Vec<_>>();
            assert_eq!(actual, [b[0], b[1], x]);
            for call in [single, repeated] {
                assert_eq!(owners(call, false), [b[0], x, b[1]]);
            }
            for call in [old, discard] {
                assert_eq!(owners(call, false), a);
            }
            assert_eq!((case(old), output(old)), (Case::ThereMiss, a[0]));
            assert_eq!((case(repeated), output(repeated)), (Case::Here, x));
            for call in [final_walk, release] {
                assert_eq!(owners(call, false), b);
            }
        } else {
            // Both endpoints have key zero and neither is a member.
            let [discard, release] = tail else { panic!() };
            assert_eq!((case(first), output(first)), (Case::ThereMiss, a[0]));
            assert_eq!(owners(discard, false), a);
            assert_eq!(owners(release, false), b);
        }
        let [exit] = entry.cfg().returns() else {
            panic!()
        };
        for id in all {
            let obj = exit.state().allocation(id).unwrap();
            assert_eq!(
                (obj.liveness(), obj.ownership()),
                (LivenessState::Dead, OwnershipState::Unowned)
            );
        }
        let resolved = unit.resolve().unwrap();
        let run = interpret(resolved.runtime()).unwrap();
        assert_eq!(
            run.values(),
            [VirRuntimeValue::U64(if position.is_some() {
                42
            } else {
                0
            })]
        );
        let mut views = 0;
        for event in run.trace() {
            if let VirTracePoint::Instruction(i) = event.point {
                let f = resolved
                    .runtime()
                    .functions
                    .iter()
                    .find(|f| f.id == event.function)
                    .unwrap();
                let b = f.blocks.iter().find(|b| b.id == event.block).unwrap();
                views += usize::from(matches!(
                    b.instructions[i as usize].instruction,
                    VirInstruction::LoanBeginChecked { .. }
                ));
            }
        }
        assert_eq!(
            views,
            if position.is_some() {
                2 + 2 + 3 + 2
            } else {
                2 + 2
            }
        );
        eprintln!(
            "key {key}: {} steps, {} calls, {views} views",
            run.steps(),
            proof.calls().len()
        );
    }
}
