use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

#[test]
fn every_exit_must_restore_the_actual_loan_and_initialize_the_exact_copy_storage() {
    let file = |name: &str, source: &str| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source))
    };
    for (path, lib, client, op, expected) in [
        (
            "regions",
            include_str!("../../../../../spec/cases/modules/regions/regions.nera"),
            include_str!("../../../../../spec/cases/modules/regions/app.nera"),
            "scatter",
            SealedExit::InitializedInput,
        ),
        (
            "pool",
            include_str!("../../../../../spec/cases/modules/pool/pool.nera"),
            include_str!("../../../../../spec/cases/modules/pool/app.nera"),
            "take",
            SealedExit::InitializedResult,
        ),
    ] {
        let issuer = CompilerSession::new(
            SourceDatabase::new(vec![file(path, lib)]).unwrap(),
            Default::default(),
        )
        .unwrap();
        let signed = issuer.verify_provider(path).unwrap();
        let module = signed.root().summary().module();
        let signature = module
            .functions
            .iter()
            .find(|f| matches!(&f.identity,Key::Named{name,..} if name==op))
            .unwrap();
        let full = CompilerSession::modules(
            SourceDatabase::new(vec![file(path, lib), file("app", client)]).unwrap(),
            Default::default(),
            "app::main",
        )
        .unwrap();
        let preview = full.verify("app").unwrap();
        let runtime = &preview.validated_unit().unwrap().as_unit().runtime;
        let id = runtime
            .functions
            .iter()
            .find(|f| f.name == format!("{path}::{op}"))
            .unwrap()
            .id;
        let abi = &runtime.abis.function(id).unwrap().signature;
        let original = preview.verification().unwrap().functions()[&id].summary();
        let check = |body: &FunctionSummary| disposition(module, signature, abi, body);
        assert_eq!(check(original), Some(expected));
        let indirect = expected == SealedExit::InitializedResult;
        let binding = if indirect {
            &abi.results()[0]
        } else {
            &abi.parameters()[0]
        };
        let name = ResourceName::Input {
            parameter: binding.parameter_slots()[0] as usize,
            payload_offsets: vec![],
        };
        let index = binding.result_slots()[0] as usize;
        for case in 0..if indirect { 17 } else { 15 } {
            let mut changed = original.clone();
            let Knowledge::Known(alts) = &mut changed.normal_returns else {
                panic!()
            };
            let worlds = &mut alts.last_mut().unwrap().worlds;
            let mut bad = worlds.last().unwrap().clone();
            let r = bad.resources.iter_mut().find(|r| r.name == name).unwrap();
            let SummaryValue::Permission(q) = &mut bad.values[index].value else {
                panic!()
            };
            match case {
                0 => r.initialization = crate::InitializationState::unknown(),
                1 => r
                    .validity
                    .remove(ByteRange::new(r.size - 1, r.size).unwrap()),
                2 => r.object_precise = false,
                3 => r.liveness = LivenessState::Dead,
                4 => r.ownership = OwnershipState::Owned,
                5 => r.alignment *= 2,
                6 => r.size -= 1,
                7 => q.range = SummaryRange::Exact(ByteRange::new(0, r.size - 1).unwrap()),
                8 => q.availability = PermissionAvailability::Consumed,
                9 => q.free = FreeCapability::Yes,
                10 => q.authority = SummaryAuthority::InputLoan(0),
                11 => bad.values[index].coordinate.epoch = ValueEpoch::Pre,
                12 => bad.values[index].coordinate.coordinate = ValueCoordinate::Result(1 - index),
                13 => bad.values.push(bad.values[index].clone()),
                14 => bad.resources.retain(|r| r.name != name),
                15 => r.payloads[0].state = SummaryMovePath::Unknown,
                _ => {
                    bad.values
                        .remove(abi.parameters()[0].result_slots()[0] as usize);
                }
            }
            worlds.push(bad);
            assert_eq!(check(&changed), None, "{op} mutation {case}");
        }
    }
}
