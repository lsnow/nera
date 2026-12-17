use super::fixture::{self, APP, FORWARD, LIBRARY};
use nera::{
    SourceFile,
    session::{CompilerSession, ProviderError},
    source::{SourceDatabase, SourceInput},
};

fn session(files: &[(&str, &str)]) -> CompilerSession {
    let inputs = files
        .iter()
        .map(|&(name, text)| {
            SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
        })
        .collect();
    CompilerSession::new(SourceDatabase::new(inputs).unwrap(), Default::default()).unwrap()
}

#[test]
fn arena_and_forward_verify_without_application_or_main() {
    for capacity in [6, 8] {
        let (library, forward, _) = fixture::instance(capacity);
        let alone = session(&[("arena", &library)]);
        let provider = alone.verify_provider("arena").unwrap();
        assert_eq!(provider.verified_function_count(), 4);
        assert_eq!(provider.root().effects().len(), 4);
        assert!(provider.matches_session(&alone, "arena"));
        let both = session(&[("forward", &forward), ("arena", &library)]);
        let relay = both.verify_provider("forward").unwrap();
        assert_eq!(relay.verified_function_count(), 8);
        assert_eq!(relay.modules().len(), 2);
        assert_eq!(
            relay.modules()["arena"].summary(),
            provider.root().summary()
        );
        assert_eq!(
            relay.modules()["arena"].effects(),
            provider.root().effects()
        );
        assert!(!provider.matches_session(&both, "arena"));
        for hidden in [
            "slots",
            "cursor",
            "backing",
            "ArraySlice",
            ".nera",
            "offset_bytes",
        ] {
            assert!(!format!("{relay:?}{:?}", relay.modules()).contains(hidden));
        }
    }
}

#[test]
fn equivalent_public_descriptions_do_not_transfer_implementation_evidence() {
    let a = session(&[("arena", LIBRARY)]);
    let original = a.verify_provider("arena").unwrap();
    let changed_layout = LIBRARY.replace(
        "cursor:usize, slots:[u64;6],",
        "slots:[u64;6], cursor:usize,",
    );
    let mut empty = LIBRARY.to_owned();
    empty.replace_range(
        empty.find("    let start=p.cursor;").unwrap()..empty.find("    let empty=").unwrap(),
        "",
    );
    for source in [
        super::independent_baseline::direct_initialization(),
        changed_layout,
        empty,
    ] {
        assert_ne!(source, LIBRARY);
        let b = session(&[("arena", &source)]);
        let fresh = b.verify_provider("arena").unwrap();
        assert_eq!(original.root().summary(), fresh.root().summary());
        assert!(fresh.issued(fresh.root()));
        assert!(!fresh.issued(original.root()));
        assert!(!original.matches_session(&b, "arena"));
        assert!(!fresh.matches_session(&a, "arena"));
        assert!(fresh.matches_session(&b, "arena"));
    }
}

#[test]
fn checked_bodies_without_complete_call_evidence_are_not_authorized() {
    let src = "module m; pub fn read()->u64{return helper();} fn helper()->u64{return 42;}";
    let full = session(&[("m", src)]);
    let evidence = full.verify_provider("m").unwrap();
    assert_eq!(evidence.verified_function_count(), 2);
    let mut request = full.requested().clone();
    request.analysis.max_summary_evidence = 0;
    let limited = CompilerSession::new(full.sources().clone(), request).unwrap();
    assert!(!evidence.matches_session(&limited, "m"));
    assert!(matches!(
        limited.verify_provider("m"),
        Err(ProviderError::Unclosed(_))
    ));
}

#[test]
fn caller_preconditions_apply_even_to_the_first_real_export() {
    let src =
        "module math; pub fn add(x:u64)->u64 requires x<10; ensures result==x+1; {return x+1;}";
    let compiler = session(&[("math", src)]);
    assert_eq!(
        compiler
            .verify_provider("math")
            .unwrap()
            .verified_function_count(),
        1
    );
    let app = CompilerSession::modules(compiler.sources().clone(), Default::default(), "math::add")
        .unwrap();
    assert!(!app.verify("math").unwrap().is_checked());
    let bad = src.replace("requires x<10;", "");
    assert!(matches!(
        session(&[("math", &bad)]).verify_provider("math"),
        Err(ProviderError::Unproved(_))
    ));
}

#[test]
fn unused_export_private_body_and_dependency_can_each_block_authorization() {
    let bad = LIBRARY.replace(
        "p.cursor=0usize;\n    fold Ready(p);",
        "p.cursor=1usize;\n    fold Ready(p);",
    );
    for library in [
        bad,
        format!("{LIBRARY}\npub fn broken()->u64 ensures result==0; {{return 1;}}"),
        format!("{LIBRARY}\nfn broken()->u64 ensures result==0; {{return 1;}}"),
    ] {
        for (path, compiler) in [
            ("arena", session(&[("arena", &library)])),
            (
                "forward",
                session(&[("arena", &library), ("forward", FORWARD)]),
            ),
        ] {
            let Err(ProviderError::Unproved(findings)) = compiler.verify_provider(path) else {
                panic!("expected an unproved body in {path}")
            };
            assert!(!findings.is_empty());
        }
    }
}

#[test]
fn only_the_explicit_acyclic_dependency_closure_is_accepted() {
    assert!(matches!(
        session(&[("forward", FORWARD)]).verify_provider("forward"),
        Err(ProviderError::Frontend(_))
    ));
    let all = session(&[("forward", FORWARD), ("arena", LIBRARY), ("app", APP)]);
    assert!(matches!(
        all.verify_provider("forward"),
        Err(ProviderError::Frontend(_))
    ));
    assert!(
        fixture::session(LIBRARY, FORWARD, APP)
            .verify_provider("arena")
            .is_err()
    );
    let cycle = "module m; pub fn recur(x:u64)->u64{return recur(x);}";
    assert!(matches!(
        session(&[("m", cycle)]).verify_provider("m"),
        Err(ProviderError::Unsupported(_))
    ));
}
