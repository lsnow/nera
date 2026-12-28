use super::*;
use nera::{InterfaceBinder, PublicModuleSummary};

fn project(files: &[(&str, &str)], module: &str) -> PublicModuleSummary {
    let analysis = session(files, Default::default()).analyze("app").unwrap();
    assert_eq!(
        analysis.frontend().status(),
        FrontendStatus::AcceptedProposal,
        "{:?}",
        analysis.frontend().issues()
    );
    analysis.public_module_summary(module).unwrap()
}

#[test]
fn detached_projection_is_module_scoped_and_not_a_source_or_evidence_identity() {
    let app = "module app; use lib::read; fn main()->u64{return read(3);}";
    let lib = "module lib; fn secret_helper()->u64{return 39;} pub fn read(param_secret:u64)->u64 {let local_secret=secret_helper();return local_secret+param_secret;} // PRIVATE_BYTES";
    let old = session(&[("app", app), ("lib", lib)], Default::default());
    let a = old.analyze("app").unwrap();
    let summary = a.public_module_summary("lib").unwrap();
    assert_eq!(summary.profile().version, InterfaceArtifactVersion::V4);
    assert_ne!(summary.profile().version, InterfaceArtifactVersion::V2);
    assert_eq!(
        summary.profile().version,
        nera::CompilerVersions::CURRENT.public_summary
    );
    assert_eq!(
        a.interface_artifact().unwrap().version(),
        InterfaceArtifactVersion::V1
    );
    assert_eq!(summary.module().identity.path, ["lib"]);
    assert_eq!(summary.module().functions.len(), 1);
    assert!(summary.required_types().is_empty());
    assert!(a.public_module_summary("absent").is_err());
    let dump = format!("{summary:?}");
    for private in [
        "PRIVATE_BYTES",
        "secret_helper",
        "local_secret",
        "param_secret",
        "app.nera",
        "lib.nera",
        "CompilationInput",
        "CfgAnalysisConfig",
        "VirUnit",
        "SummaryBinding",
    ] {
        assert!(!dump.contains(private), "{private}: {dump}");
    }
    // Move dense IDs by changing declaration order and inserting a private
    // type. Neither an unrelated module nor the analysis budget is public.
    let changed = "module lib; struct Private { field:u64, } pub fn read(x:u64)->u64 {return x+hidden();} fn hidden()->u64{return 40;}";
    let mut request = SessionRequest::default();
    request.analysis.max_block_visits += 1;
    let b = session(&[("lib", changed), ("app", app), ("extra", "module extra; pub opaque struct Unrelated { hidden:u64, } pub fn other()->u64{return 7;}")], request).analyze("app").unwrap();
    assert_ne!(a.implementation_identity(), b.implementation_identity());
    assert!(b.interface_artifact().is_err());
    let extra = b.public_module_summary("extra").unwrap();
    assert_eq!(extra.opaque_types().len(), 1);
    assert!(extra.module().types.is_empty());
    assert!(!format!("{extra:?}").contains("hidden"));
    assert_eq!(summary, b.public_module_summary("lib").unwrap());
    assert_ne!(
        summary,
        project(
            &[
                (
                    "lib",
                    &lib.replace("read(param_secret:u64)", "read(param_secret:u64, more:u64)")
                ),
                ("app", &app.replace("read(3)", "read(3,4)"))
            ],
            "lib"
        )
    );
}

#[test]
fn parameter_and_result_coordinates_bind_borrow_sources_not_local_names() {
    let source = "module app; pub fn pick(left:&u64,right:&u64)->&u64 {return left;} fn main()->u64{return 42;}";
    let base = project(&[("app", source)], "app");
    let pick = &base.module().functions[0];
    assert_eq!(
        pick.binder_type(InterfaceBinder::Parameter(0)),
        Some(&pick.parameters[0])
    );
    assert_eq!(pick.binder_type(InterfaceBinder::Parameter(2)), None);
    assert_eq!(
        pick.binder_type(InterfaceBinder::Result),
        Some(&pick.result)
    );
    assert_eq!(pick.borrow_result.unwrap().parameter, 0);
    let renamed = source.replace("left", "x").replace("right", "y");
    assert_eq!(base, project(&[("app", &renamed)], "app"));
    let other = project(
        &[("app", &source.replace("return left", "return right"))],
        "app",
    );
    assert_eq!(pick.parameters, other.module().functions[0].parameters);
    assert_eq!(
        other.module().functions[0].borrow_result.unwrap().parameter,
        1
    );
    assert_ne!(base, other);
}

#[test]
fn concrete_instances_use_normalized_arguments_not_generated_numbers() {
    let values = |app: &str| {
        project(
            &[("app", app), ("values", VALUES), ("borrow", BORROW)],
            "values",
        )
    };
    let original = values(APP);
    let reordered = APP
        .replace(
            "let buffer =",
            "let first=1; let ignored=hold<u64>(&first); let buffer =",
        )
        .replace("1 + 1", "2");
    assert_eq!(original, values(&reordered));
    assert!(!format!("{original:?}").contains('$'));
    assert_ne!(
        original,
        values(&APP.replace("1 + 1", "3").replace("[u64; 2]", "[u64; 3]"))
    );
    let source =
        "module app; pub fn value<T>()->u64 { return 42; } fn main()->u64 {return value<u64>();}";
    let one = project(&[("app", source)], "app");
    let two = project(
        &[("app", &source.replace("value<u64>", "value<bool>"))],
        "app",
    );
    assert_eq!(
        one.module().functions[0].result,
        two.module().functions[0].result
    );
    assert_ne!(one, two);
}

#[test]
fn required_layouts_close_transitively_without_reexporting_unrelated_declarations() {
    let leaf = "module leaf; pub struct Data { value:u64, } pub struct Extra { other:u64, }";
    let mid = "module mid; use leaf::Data; pub struct Wrap { data:Data, }";
    let api = "module api; use mid::Wrap; pub fn take(w:Wrap)->u64 {return w.data.value;}";
    let app = "module app; fn main()->u64{return 42;}";
    let make = |leaf: &str| {
        project(
            &[("app", app), ("api", api), ("mid", mid), ("leaf", leaf)],
            "api",
        )
    };
    let one = make(leaf);
    assert!(one.module().types.is_empty());
    assert_eq!(one.required_types().len(), 2);
    assert_eq!(one, make(&leaf.replace("other:u64", "other:bool")));
    assert_ne!(one, make(&leaf.replace("value:u64", "tag:u64, value:u64")));
}

#[test]
fn nested_phantom_arguments_retain_their_external_layout() {
    let lib = "module lib; pub fn tag<T>()->u64 {return 42;}";
    let app = "module app; use lib::tag; use values::Buffer; fn main()->u64 {return tag<Buffer<u64,2>>();}";
    let one = project(&[("app", app), ("values", VALUES), ("lib", lib)], "lib");
    let [buffer] = one.required_types() else {
        panic!("{one:?}")
    };
    assert_eq!(buffer.layout.size_bytes, 16);
    let InterfaceDeclarationIdentity::ConcreteInstance(key) = &buffer.identity else {
        panic!()
    };
    assert_eq!(key.definition, "values::Buffer");
    assert!(!format!("{one:?}").contains('$'));
}

#[test]
fn recursive_nominal_dependency_is_included_once_and_cannot_be_opaque() {
    let leaf = "module leaf; pub struct Link { next:ptr<Link>, }";
    let api = "module api; use leaf::Link; pub fn pass(p:ptr<Link>)->ptr<Link> { return p; }";
    let app = "module app; fn main()->u64{return 42;}";
    let make = |leaf: &str| {
        session(
            &[("app", app), ("api", api), ("leaf", leaf)],
            Default::default(),
        )
        .analyze("app")
        .unwrap()
    };
    let shape = make(leaf).public_module_summary("api").unwrap();
    assert_eq!(shape.required_types().len(), 1);
    let opaque = make(&leaf.replace("pub struct", "pub opaque struct"));
    assert_eq!(
        opaque.public_module_summary("api"),
        Err(InterfaceArtifactError::Inconsistent(
            "opaque type requires an owner or reference"
        ))
    );
}

#[test]
fn phantom_instance_arguments_cannot_publish_private_types() {
    let source = "module app; struct Secret { value:u64, } pub fn value<T>()->u64 {return 42;} fn main()->u64 {return value<Secret>();}";
    let analysis = session(&[("app", source)], Default::default())
        .analyze("app")
        .unwrap();
    assert!(
        analysis.frontend().vir().is_some(),
        "{:?}",
        analysis.frontend().issues()
    );
    assert_eq!(
        analysis.public_module_summary("app"),
        Err(InterfaceArtifactError::Inconsistent(
            "private type in public summary"
        ))
    );
    let public = source.replace("struct Secret", "pub struct Secret");
    assert_eq!(project(&[("app", &public)], "app").module().types.len(), 1);
}

#[test]
fn no_partial_contracts_or_opaque_layouts_and_no_implicit_success() {
    let app = include_str!("../../spec/cases/modules/arena/app.nera");
    let forward = include_str!("../../spec/cases/modules/arena/forward.nera");
    let library = include_str!("../../spec/cases/modules/arena/arena.nera");
    let arena = session(
        &[("app", app), ("arena", library), ("forward", forward)],
        Default::default(),
    )
    .analyze("app")
    .unwrap();
    assert!(arena.frontend().vir().is_some());
    for module in ["arena", "forward"] {
        let projection = arena.public_module_summary(module).unwrap();
        assert_eq!(projection.opaque_types().len(), 1);
        assert_eq!(projection.contracts().functions.len(), 4);
        assert_eq!(projection.contracts().predicates.len(), 1);
        for private in [
            "cursor",
            "slots",
            "backing",
            "used",
            "offset_bytes",
            "ArraySlice",
        ] {
            assert!(!format!("{projection:?}").contains(private), "{private}");
        }
    }
    assert!(arena.interface_artifact().is_err());
    let bad = "module app; pub fn main()->u64 {let p=alloc<u64>(1);free(p);return *p;}";
    let compiler = session(&[("app", bad)], Default::default());
    let analysis = compiler.analyze("app").unwrap();
    let description = analysis.public_module_summary("app").unwrap();
    let checked = compiler.verify("app").unwrap();
    assert!(checked.checked_evidence_identity(&analysis).is_none());
    let good = "module app; pub fn main()->u64 {return 42;}";
    assert_eq!(description, project(&[("app", good)], "app"));
}
