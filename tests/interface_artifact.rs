#[path = "interface_artifact/contracts.rs"]
mod contracts;
#[path = "interface_artifact/public_summary.rs"]
mod public_summary;

use nera::session::{CompilerSession, SessionRequest};
use nera::source::{SourceDatabase, SourceInput};
use nera::verification::render_text;
use nera::{
    BorrowAccess, FrontendStatus, InterfaceArtifact, InterfaceArtifactError,
    InterfaceArtifactVersion, InterfaceDeclarationIdentity, InterfaceMemoryRole,
    InterfaceNominalKind, InterfacePrecondition, InterfaceType, SourceFile,
};

const APP: &str = include_str!("../spec/cases/modules/generic-app.nera");
const VALUES: &str = include_str!("../spec/cases/modules/generic-values.nera");
const BORROW: &str = include_str!("../spec/cases/modules/generic-borrow.nera");

fn session(files: &[(&str, &str)], request: SessionRequest) -> CompilerSession {
    let sources = files
        .iter()
        .map(|(name, text)| {
            SourceInput::new(*name, SourceFile::from_text(format!("{name}.nera"), text))
        })
        .collect();
    CompilerSession::modules(SourceDatabase::new(sources).unwrap(), request, "app::main").unwrap()
}

fn artifact(files: &[(&str, &str)]) -> (nera::session::SourceAnalysis, InterfaceArtifact) {
    let analysis = session(files, Default::default()).analyze("app").unwrap();
    assert_eq!(
        analysis.frontend().status(),
        FrontendStatus::AcceptedProposal
    );
    let artifact = analysis.interface_artifact().unwrap();
    (analysis, artifact)
}

#[test]
fn projection_uses_semantic_module_declaration_and_instance_identities() {
    let (analysis, artifact) = artifact(&[("app", APP), ("values", VALUES), ("borrow", BORROW)]);
    assert_eq!(artifact.version(), InterfaceArtifactVersion::V1);
    assert_eq!(artifact.input().capability_profile, "system-v1");
    let versions = nera::CompilerVersions::CURRENT;
    let profile = analysis.input().effective().profile();
    let hir = analysis.frontend().hir().unwrap().version();
    let vir = analysis.frontend().vir().unwrap().as_unit().version;
    assert_eq!(artifact.version(), versions.interface);
    assert_eq!((hir, vir), (versions.hir, versions.vir));
    assert_eq!(artifact.input().hir_schema, hir.schema_number());
    assert_eq!(artifact.input().vir_schema, vir.schema_number());
    assert_eq!(artifact.input().hir_schema, profile.hir_schema());
    assert_eq!(artifact.input().vir_schema, profile.vir_schema());
    assert_eq!(artifact.input().sources.len(), 3);
    assert!(artifact.matches_input(analysis.input()));
    assert!(artifact.matches_analysis(&analysis));

    let paths: Vec<_> = artifact
        .modules()
        .iter()
        .map(|module| module.identity.path.join("::"))
        .collect();
    assert_eq!(paths, ["app", "borrow", "values"]);
    assert_eq!(artifact.instances().len(), 3);
    assert!(
        artifact
            .instances()
            .iter()
            .all(|instance| !instance.definition.contains('$'))
    );

    let hold = artifact
        .modules()
        .iter()
        .flat_map(|module| &module.functions)
        .find(|function| {
            matches!(
                &function.identity,
                InterfaceDeclarationIdentity::ConcreteInstance(instance)
                    if instance.definition == "borrow::hold"
            )
        })
        .unwrap();
    let relation = hold.borrow_result.unwrap();
    assert_eq!(relation.parameter, 0);
    assert_eq!(relation.access, BorrowAccess::Shared);
    assert!(matches!(
        hold.parameters[0],
        InterfaceType::Reference { .. }
    ));
    assert_eq!(
        hold.effects.parameters[0].memory,
        InterfaceMemoryRole::SharedBorrow
    );
    assert!(
        hold.effects
            .preconditions
            .contains(&InterfacePrecondition::LiveBorrow {
                parameter: 0,
                mutability: nera::HirMutability::Const,
            })
    );

    let buffer = artifact
        .modules()
        .iter()
        .flat_map(|module| &module.types)
        .find(|definition| {
            matches!(
                &definition.identity,
                InterfaceDeclarationIdentity::ConcreteInstance(instance)
                    if instance.definition == "values::Buffer"
            )
        })
        .unwrap();
    let InterfaceNominalKind::Struct { fields } = &buffer.kind else {
        panic!("Buffer instance must remain a struct");
    };
    assert_eq!(fields[0].name, "values");
    assert!(matches!(
        fields[0].ty,
        InterfaceType::Array { length: 2, .. }
    ));
}

#[test]
fn guarded_borrow_worlds_are_projected_without_region_table_ids() {
    let source = "module app;
        pub fn choose(flag:bool,left:&u64,right:&u64)->&u64 {
            if flag { return left; } else { return right; }
        }
        fn main()->u64 { let a=20;let b=22;let r=choose(false,&a,&b);return *r; }";
    let (_, artifact) = artifact(&[("app", source)]);
    let choose = &artifact.modules()[0].functions[0];
    assert!(choose.borrow_result.is_none());
    assert_eq!(choose.borrow_result_alternatives.len(), 2);
    assert!(
        choose
            .borrow_result_alternatives
            .iter()
            .any(|alternative| alternative.relation.parameter == 1)
    );
    assert!(
        choose
            .borrow_result_alternatives
            .iter()
            .any(|alternative| alternative.relation.parameter == 2)
    );
}

#[test]
fn source_order_and_dense_assignment_do_not_change_the_projection() {
    let (_, first) = artifact(&[("app", APP), ("values", VALUES), ("borrow", BORROW)]);
    let (_, reordered) = artifact(&[("borrow", BORROW), ("app", APP), ("values", VALUES)]);
    assert_eq!(first, reordered);
}

#[test]
fn explicit_module_mapping_is_part_of_input_and_semantic_identity() {
    let app = "module app; use lib::value; pub fn main()->u64{return value();}";
    let library = "module lib; pub fn value()->u64{return 42;}";
    let (_, original) = artifact(&[("app", app), ("lib", library)]);

    let remapped_app = app.replace("lib::value", "util::value");
    let remapped_library = library.replace("module lib", "module util");
    let (remapped_analysis, remapped) =
        artifact(&[("app", &remapped_app), ("util", &remapped_library)]);

    let original_modules: Vec<_> = original
        .modules()
        .iter()
        .map(|module| module.identity.path.join("::"))
        .collect();
    let remapped_modules: Vec<_> = remapped
        .modules()
        .iter()
        .map(|module| module.identity.path.join("::"))
        .collect();
    assert_eq!(original_modules, ["app", "lib"]);
    assert_eq!(remapped_modules, ["app", "util"]);
    assert_ne!(original.input(), remapped.input());
    assert_ne!(original.modules(), remapped.modules());
    assert!(!original.matches_analysis(&remapped_analysis));
}

#[test]
fn exact_input_binding_and_semantic_interface_mutations_are_distinct() {
    let (original_analysis, original) =
        artifact(&[("app", APP), ("values", VALUES), ("borrow", BORROW)]);

    // Private implementation bytes change, while the projected public interface does not.
    let private_change = APP.replace("21", "20");
    let (private_analysis, private) = artifact(&[
        ("app", &private_change),
        ("values", VALUES),
        ("borrow", BORROW),
    ]);
    assert_eq!(original.modules(), private.modules());
    assert_ne!(original.input(), private.input());
    assert!(!original.matches_input(private_analysis.input()));
    assert!(!original.matches_analysis(&private_analysis));

    // A concrete instance argument changes semantic identity and public layout.
    let app_three = APP.replace("1 + 1", "3").replace("[u64; 2]", "[u64; 3]");
    let (_, different_instance) =
        artifact(&[("app", &app_three), ("values", VALUES), ("borrow", BORROW)]);
    assert_ne!(original.public_shape(), different_instance.public_shape());
    assert_ne!(original.instances(), different_instance.instances());
    assert_ne!(original.modules(), different_instance.modules());

    // A public representation change is reflected independently of dense type IDs.
    let renamed_values = VALUES.replace("values:", "items:");
    let renamed_app = APP.replace("buffer.values", "buffer.items");
    let (_, different_field) = artifact(&[
        ("app", &renamed_app),
        ("values", &renamed_values),
        ("borrow", BORROW),
    ]);
    assert_ne!(original.public_shape(), different_field.public_shape());
    assert_ne!(original.modules(), different_field.modules());
    assert!(original.matches_analysis(&original_analysis));
}

#[test]
fn analysis_budget_is_part_of_identity_but_not_semantic_projection() {
    let (_, normal) = artifact(&[("app", APP), ("values", VALUES), ("borrow", BORROW)]);
    let mut analysis_config = nera::CfgAnalysisConfig::default();
    analysis_config.max_block_visits += 1;
    let requested = SessionRequest {
        analysis: analysis_config,
        ..Default::default()
    };
    let changed_analysis = session(
        &[("app", APP), ("values", VALUES), ("borrow", BORROW)],
        requested,
    )
    .analyze("app")
    .unwrap();
    let changed = changed_analysis.interface_artifact().unwrap();
    assert_eq!(normal.modules(), changed.modules());
    assert_ne!(normal.input(), changed.input());
    assert!(!normal.matches_input(changed_analysis.input()));
}

#[test]
fn equal_public_shape_cannot_bind_evidence_to_a_changed_dependency() {
    let app = "module app; use lib::value; pub fn main()->u64{return value();}";
    let lib = "module lib; fn inner()->u64{return 42;} pub fn value()->u64{return inner();}";
    let build = |text: &str| {
        let compiler = session(&[("app", app), ("lib", text)], Default::default());
        let a = compiler.analyze("app").unwrap();
        let i = a.interface_artifact().unwrap();
        (a, i, compiler.verify("app").unwrap())
    };
    let (a, old, p) = build(lib);
    let (b, current, q) = build(&lib.replace("42", "43"));
    assert_eq!(old.public_shape(), current.public_shape());
    assert_ne!(a.implementation_identity(), b.implementation_identity());
    assert_ne!(
        p.checked_interface_evidence(&a, &old).unwrap(),
        q.checked_interface_evidence(&b, &current).unwrap()
    );
    assert!(q.checked_interface_evidence(&b, &old).is_none());
    assert!(p.checked_interface_evidence(&b, &current).is_none());
}

#[test]
fn opaque_types_must_not_be_projected_as_transparent_structs_in_v1() {
    let project = |lib: &str| {
        session(
            &[
                (
                    "app",
                    "module app; use lib::make; fn main()->u64 {return make();}",
                ),
                ("lib", lib),
            ],
            Default::default(),
        )
        .analyze("app")
        .unwrap()
        .interface_artifact()
    };
    let source = "module lib; pub opaque struct Hidden { private_value:u64, } pub fn make()->u64 {return 42;}";
    let transparent = project(&source.replace("opaque ", "")).unwrap();
    let ty = transparent
        .modules()
        .iter()
        .flat_map(|m| &m.types)
        .next()
        .unwrap();
    let InterfaceNominalKind::Struct { fields } = &ty.kind else {
        panic!()
    };
    assert_eq!(fields[0].name, "private_value");
    assert_eq!(
        project(source),
        Err(InterfaceArtifactError::Inconsistent(
            "opaque types are not part of artifact v1"
        ))
    );
}

#[test]
fn explicit_contracts_bind_local_evidence_but_remain_outside_v1() {
    use nera::verifier::summary::SummaryValidationError;
    let app = include_str!("../spec/cases/modules/arena/app.nera");
    let forward = include_str!("../spec/cases/modules/arena/forward.nera");
    let library = include_str!("../spec/cases/modules/arena/arena.nera");
    let build = |lib: &str| {
        let compiler = session(
            &[("app", app), ("arena", lib), ("forward", forward)],
            Default::default(),
        );
        let analysis = compiler.analyze("app").unwrap();
        assert_eq!(
            analysis.interface_artifact(),
            Err(InterfaceArtifactError::Inconsistent(
                "explicit interface contracts are not part of artifact v1"
            ))
        );
        let preview = compiler.verify("app").unwrap();
        assert!(
            preview.is_checked(),
            "{}",
            render_text(&preview, Default::default())
        );
        (analysis, preview)
    };
    let (old, checked) = build(library);
    let evidence = checked.checked_evidence_identity(&old).unwrap();
    let (repeat, replay) = build(library);
    // Formatting may fill a diagnostic cache, never a semantic identity.
    let (_, first) = checked
        .verification()
        .unwrap()
        .functions()
        .first_key_value()
        .unwrap();
    let _ = first.summary().stable_dump();
    assert_eq!(Some(evidence), replay.checked_evidence_identity(&repeat));
    for change in [
        library.replace("backing[i]=0;", "backing[i]=1;"),
        library.replace("used", "seen"),
        library.replace(
            "ensures result.cursor==0usize;",
            "ensures result.cursor<=0usize;",
        ),
    ] {
        assert_ne!(change, library);
        let (new, rechecked) = build(&change);
        assert_ne!(old.implementation_identity(), new.implementation_identity());
        assert!(checked.checked_evidence_identity(&new).is_none());
        assert_ne!(evidence, rechecked.checked_evidence_identity(&new).unwrap());
        let resolved = new.frontend().vir().unwrap().resolve().unwrap();
        for (&id, function) in checked.verification().unwrap().functions() {
            assert_eq!(
                function
                    .summary()
                    .validate_structure(&resolved, id, checked.config()),
                Err(SummaryValidationError::Binding)
            );
        }
    }
}

#[test]
fn proof_context_is_stricter_than_implementation_or_raw_unit_equality() {
    let source = "module app; pub fn main()->u64{return 42;} // A";
    let build = |text: &str, request| {
        let compiler = session(&[("app", text)], request);
        let analysis = compiler.analyze("app").unwrap();
        let artifact = analysis.interface_artifact().unwrap();
        (analysis, artifact, compiler.verify("app").unwrap())
    };
    let (a, artifact, p) = build(source, SessionRequest::default());
    let evidence = p.checked_interface_evidence(&a, &artifact).unwrap();
    let mut request = SessionRequest::default();
    request.analysis.max_block_visits += 1;
    let (b, other, q) = build(source, request);
    assert_eq!(artifact.public_shape(), other.public_shape());
    assert_eq!(a.implementation_identity(), b.implementation_identity());
    assert_ne!(evidence, q.checked_interface_evidence(&b, &other).unwrap());
    assert!(p.checked_interface_evidence(&b, &other).is_none());
    let (c, changed, _) = build(&source.replace("// A", "// B"), Default::default());
    let unit = c.frontend().vir().unwrap().as_unit();
    assert!(p.matches_unit(unit, p.config()));
    assert_ne!(a.implementation_identity(), c.implementation_identity());
    assert!(p.checked_interface_evidence(&c, &changed).is_none());
    let raw = nera::verification::verify_unit(unit.clone(), p.config());
    assert!(raw.is_checked());
    assert!(raw.checked_interface_evidence(&a, &artifact).is_none());
}

#[test]
fn artifact_creation_is_not_a_memory_checked_conclusion() {
    let bad = "module app; pub fn main()->u64{let p=alloc<u64>(1);free(p);return *p;}";
    let compiler = session(&[("app", bad)], Default::default());
    let analysis = compiler.analyze("app").unwrap();
    assert_eq!(
        analysis.frontend().status(),
        FrontendStatus::AcceptedProposal
    );
    let artifact = analysis.interface_artifact().unwrap();
    assert_eq!(artifact.modules()[0].functions.len(), 1);
    let preview = compiler.verify("app").unwrap();
    assert!(
        !preview.is_checked(),
        "{}",
        render_text(&preview, Default::default())
    );

    assert!(analysis.implementation_identity().is_some());
    assert!(
        preview
            .checked_interface_evidence(&analysis, &artifact)
            .is_none()
    );

    let invalid = session(&[("app", "module app; fn main( {")], Default::default())
        .analyze("app")
        .unwrap();
    assert!(invalid.implementation_identity().is_none());
    assert_eq!(
        invalid.interface_artifact(),
        Err(InterfaceArtifactError::FrontendNotAccepted)
    );
}
