use super::*;
use crate::{
    LivenessState,
    source::SourceInput,
    verifier::summary::{
        Knowledge, ResourceName, SummaryAuthority, SummaryValidationError, SummaryValue,
    },
};

fn session() -> CompilerSession {
    let sources = SourceDatabase::new(vec![SourceInput::new(
        "arena",
        SourceFile::from_text(
            "arena.nera",
            include_str!("../../../spec/cases/modules/arena/arena.nera"),
        ),
    )])
    .unwrap();
    CompilerSession::new(sources, Default::default()).unwrap()
}

#[test]
fn same_vir_cannot_exchange_application_and_provider_bindings() {
    let session = session();
    let verified = session.verify_provider("arena").unwrap();
    let analysis = &verified.analysis;
    assert!(
        !analysis
            .input()
            .same_analysis_input(&session.input("arena").unwrap())
    );
    let unit = analysis.frontend().vir().unwrap().resolve().unwrap();
    let provider = unit.clone().for_provider();
    let config = session.effective().analysis();
    let app = crate::verify_program(&unit, config).unwrap();
    for (&id, function) in verified.report.functions() {
        assert_eq!(
            function.summary().validate_structure(&unit, id, config),
            Err(SummaryValidationError::Binding)
        );
        assert_eq!(
            app.functions()[&id]
                .summary()
                .validate_structure(&provider, id, config),
            Err(SummaryValidationError::Binding)
        );
    }
}

#[test]
fn actual_provider_worlds_bind_fresh_owner_slice_and_release() {
    let verified = session().verify_provider("arena").unwrap();
    let runtime = &verified
        .analysis
        .frontend()
        .vir()
        .unwrap()
        .as_unit()
        .runtime;
    let input = ResourceName::Input {
        parameter: 0,
        payload_offsets: vec![],
    };
    for f in &runtime.functions {
        let summary = verified.report.functions()[&f.id].summary();
        let Knowledge::Known(alternatives) = &summary.normal_returns else {
            panic!()
        };
        let mut worlds = alternatives.iter().flat_map(|a| &a.worlds).peekable();
        assert!(worlds.peek().is_some());
        for world in worlds {
            let resource =
                |name: &ResourceName| world.resources.iter().find(|r| &r.name == name).unwrap();
            match f.name.as_str() {
                "arena::make" => {
                    let SummaryValue::Pointer(pointer) = &world.values[0].value else {
                        panic!()
                    };
                    let Knowledge::Known(fresh @ ResourceName::Fresh(_)) = &pointer.resource else {
                        panic!()
                    };
                    assert_eq!(resource(fresh).liveness, LivenessState::Live);
                    assert!(world.values.iter().any(|v|matches!(&v.value, SummaryValue::Permission(p) if p.authority==SummaryAuthority::Owner && p.resource==pointer.resource)));
                }
                "arena::reserve" => {
                    assert_eq!(resource(&input).liveness, LivenessState::Live);
                    assert!(world.values.iter().any(|v|matches!(&v.value,SummaryValue::Pointer(p) if p.resource==Knowledge::Known(input.clone()))));
                    assert!(world.values.iter().any(|v|matches!(&v.value,SummaryValue::Permission(p) if matches!(p.authority,SummaryAuthority::InputLoan(_)) && p.resource==Knowledge::Known(input.clone()))));
                }
                "arena::reset" => assert_eq!(resource(&input).liveness, LivenessState::Live),
                "arena::destroy" => {
                    assert_eq!(resource(&input).liveness, LivenessState::Dead);
                    assert_eq!(
                        world.effects.may_free,
                        Knowledge::Known(vec![input.clone()])
                    );
                }
                _ => panic!("unexpected body {}", f.name),
            }
        }
    }
}
