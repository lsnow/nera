use super::*;
use crate::{
    LivenessState,
    source::SourceInput,
    verifier::summary::{
        Knowledge, ResourceName, SummaryAuthority, SummaryValidationError, SummaryValue,
    },
};

mod trust;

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
fn earlier_protocol_and_summary_versions_are_not_the_current_issuance() {
    let session = session();
    let mut p = session.verify_provider("arena").unwrap();
    assert!(p.matches_session(&session, "arena"));
    p.versions.public_summary = crate::InterfaceArtifactVersion::V2;
    assert!(!p.matches_session(&session, "arena"));
    p.versions.public_summary = crate::InterfaceArtifactVersion::V3;
    assert!(!p.matches_session(&session, "arena"));
    p.versions = CompilerVersions::CURRENT;
    for (version, profile) in [
        (212, "nera-resource-summary-v212"),
        (213, "nera-resource-summary-v213"),
        (214, "nera-resource-summary-v214"),
        (215, "nera-resource-summary-v215"),
        (216, "nera-resource-summary-v216"),
        (217, "nera-resource-summary-v217"),
        (218, "nera-resource-summary-v218"),
        (219, "nera-resource-summary-v219"),
        (220, "nera-resource-summary-v220"),
        (221, "nera-resource-summary-v221"),
        (222, "nera-resource-summary-v222"),
        (223, "nera-resource-summary-v223"),
        (224, "nera-resource-summary-v224"),
        (225, "nera-resource-summary-v225"),
        (226, "nera-resource-summary-v226"),
        (227, "nera-resource-summary-v227"),
        (228, "nera-resource-summary-v228"),
        (229, "nera-resource-summary-v229"),
        (230, "nera-resource-summary-v230"),
        (231, "nera-resource-summary-v231"),
        (232, "nera-resource-summary-v232"),
        (233, "nera-resource-summary-v233"),
        (234, "nera-resource-summary-v234"),
        (235, "nera-resource-summary-v235"),
        (236, "nera-resource-summary-v236"),
        (237, "nera-resource-summary-v237"),
        (238, "nera-resource-summary-v238"),
        (239, "nera-resource-summary-v239"),
        (240, "nera-resource-summary-v240"),
        (241, "nera-resource-summary-v241"),
        (242, "nera-resource-summary-v242"),
        (243, "nera-resource-summary-v243"),
        (244, "nera-resource-summary-v244"),
        (245, "nera-resource-summary-v245"),
        (246, "nera-resource-summary-v246"),
        (247, "nera-resource-summary-v247"),
        (248, "nera-resource-summary-v248"),
        (249, "nera-resource-summary-v249"),
        (250, "nera-resource-summary-v250"),
        (251, "nera-resource-summary-v251"),
        (252, "nera-resource-summary-v252"),
        (253, "nera-resource-summary-v253"),
        (254, "nera-resource-summary-v254"),
        (255, "nera-resource-summary-v255"),
        (256, "nera-resource-summary-v256"),
        (257, "nera-resource-summary-v257"),
        (258, "nera-resource-summary-v258"),
        (260, "nera-resource-summary-v260"),
        (261, "nera-resource-summary-v261"),
        (262, "nera-resource-summary-v262"),
        (263, "nera-resource-summary-v263"),
        (259, "nera-resource-summary-v259"),
    ] {
        p.versions.summary_schema = version;
        p.versions.summary_profile = profile;
        assert!(!p.matches_session(&session, "arena"));
    }
    p.versions = CompilerVersions::CURRENT;
    p.versions.hir = crate::HirVersion::V70;
    assert!(!p.matches_session(&session, "arena"));
    p.versions = CompilerVersions::CURRENT;
    p.versions.vir = crate::VirUnitVersion::V74;
    assert!(!p.matches_session(&session, "arena"));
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
fn closed_reports_cannot_be_exchanged_between_provider_budgets() {
    let original = session();
    let mut request = original.requested().clone();
    request.analysis.max_block_visits -= 1;
    let changed = CompilerSession::new(original.sources().clone(), request).unwrap();
    let a = original.verify_provider("arena").unwrap();
    let b = changed.verify_provider("arena").unwrap();
    assert_eq!(a.root(), b.root());
    assert_eq!(a.analysis.frontend().vir(), b.analysis.frontend().vir());
    let program = provider_program(a.analysis.frontend().vir().unwrap()).unwrap();
    let first = program.runtime().functions.first().unwrap();
    for (own, other, context) in [(&a, &b, &original), (&b, &a, &changed)] {
        let config = context.effective().analysis();
        check_closure(&program, &own.report, config).unwrap();
        assert!(!other.matches_session(context, "arena"));
        assert_eq!(
            other.report.functions()[&first.id]
                .summary()
                .validate_structure(&program, first.id, config),
            Err(SummaryValidationError::Binding)
        );
        assert!(
            matches!(check_closure(&program, &other.report, config), Err(ProviderError::Unclosed(name)) if name == first.name)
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
