use super::fixture::{self, APP, FORWARD, LIBRARY};
use nera::{
    SourceFile,
    session::{CallerError, CompilerSession, VerifiedProvider},
    source::{SourceDatabase, SourceInput},
};
fn db(name: &str, src: &str) -> SourceDatabase {
    SourceDatabase::new(vec![SourceInput::new(
        name,
        SourceFile::from_text(format!("{name}.nera"), src),
    )])
    .unwrap()
}
pub(super) fn provider(src: &str) -> VerifiedProvider {
    CompilerSession::new(db("arena", src), Default::default())
        .unwrap()
        .verify_provider("arena")
        .unwrap()
}
pub(super) fn relay(src: &str) -> CompilerSession {
    CompilerSession::new(db("forward", src), Default::default()).unwrap()
}
pub(super) fn app(src: &str, entry: &str) -> CompilerSession {
    CompilerSession::modules(db("app", src), Default::default(), entry).unwrap()
}
fn client(body: &str) -> String {
    format!(
        "{}fn main()->u64 {{let arena=create(); {body} }}",
        APP.split_once("fn main").unwrap().0
    )
}

#[test]
fn independent_relay_and_application() {
    for cap in [6, 8] {
        let (library, forward, source) = fixture::instance(cap);
        let p = provider(&library);
        let r = relay(&forward);
        assert_eq!(r.sources().entries().len(), 1);
        let proof = r.verify_caller("forward", &[p.root()]).unwrap();
        assert_eq!(proof.calls().len(), 4);
        assert_eq!(proof.verified_function_count(), 4);
        assert_eq!(proof.assumptions().len(), 1);
        let view = proof.relay().unwrap();
        // A separate closed analysis is an oracle only, never a caller input.
        let reference = fixture::session(&library, &forward, &source)
            .analyze("app")
            .unwrap()
            .public_module_summary("forward")
            .unwrap();
        assert_eq!(view.summary(), &reference);
        for entry in fixture::ENTRIES {
            let session = app(&source, entry);
            assert_eq!(session.sources().entries().len(), 1);
            let client = session.verify_caller("app", &[p.root(), view]).unwrap();
            assert_eq!(client.assumptions().len(), 2);
            assert!(client.matches_session(&session));
            assert!(client.relay().is_none());
            assert_eq!(client.verified_function_count(), 7);
            assert_eq!(client.calls().len(), 18);
            for call in client.calls() {
                let nera::InterfaceDeclarationIdentity::Named { module, name } = &call.target
                else {
                    panic!()
                };
                assert_eq!(module.path, ["forward"]);
                assert!(source[call.span.start()..call.span.end()].starts_with(name));
            }
            let text = format!("{client:?}{:?}", client.assumptions());
            for private in [
                "cursor",
                "slots",
                "backing",
                "ArraySlice",
                "offset_bytes",
                "arena.nera",
                "forward.nera",
            ] {
                assert!(!text.contains(private), "{private}");
            }
        }
    }
}

#[test]
fn imports_follow_qualified_identities_not_sample_names() {
    let rename = |text: &str| {
        text.replace("arena", "store")
            .replace("Arena", "Pool")
            .replace("Ready", "ClosedPool")
            .replace("forward", "adapter")
            .replace("reserve", "take_view")
            .replace("allocate", "acquire")
    };
    let p = CompilerSession::new(db("store", &rename(LIBRARY)), Default::default())
        .unwrap()
        .verify_provider("store")
        .unwrap();
    let delegate = CompilerSession::new(db("adapter", &rename(FORWARD)), Default::default())
        .unwrap()
        .verify_caller("adapter", &[p.root()])
        .unwrap();
    let src = rename(&client(
        "let v=allocate(&mut *arena,2usize);assert len(v)<=2usize;release(arena);return 42;",
    ));
    let proof = app(&src, "app::main")
        .verify_caller("app", &[delegate.relay().unwrap(), p.root()])
        .unwrap();
    assert_eq!(proof.calls().len(), 3);
    assert!(proof.assumptions().contains_key("store"));
}

#[test]
fn missing_bound_and_extra_precondition_cannot_be_ignored() {
    for changed in [
        LIBRARY.replace("ensures len(result)<=count;", ""),
        LIBRARY.replace(
            "requires count<=6usize;",
            "requires count<=6usize; requires count<=5usize;",
        ),
    ] {
        let p = provider(&changed);
        assert!(matches!(
            relay(FORWARD).verify_caller("forward", &[p.root()]),
            Err(CallerError::Import(_))
        ));
    }
}

#[test]
fn missing_duplicate_and_unrelated_authorizations_are_not_declarations() {
    let p = provider(LIBRARY);
    let f = relay(FORWARD);
    assert!(f.verify_caller("forward", &[]).is_err());
    let r = f.verify_caller("forward", &[p.root()]).unwrap();
    let view = r.relay().unwrap();
    let a = app(APP, "app::main");
    for auth in [
        vec![],
        vec![view],
        vec![p.root()],
        vec![view, view, p.root()],
    ] {
        assert!(matches!(
            a.verify_caller("app", &auth),
            Err(CallerError::Import(_))
        ));
    }
    assert!(
        fixture::session(LIBRARY, FORWARD, APP)
            .verify_caller("app", &[p.root(), view])
            .is_err()
    );
}

#[test]
fn projection_cannot_create_undeclared_guarantees_or_accept_private_operations() {
    let p = provider(LIBRARY);
    for bad in [
        FORWARD.replace("requires count<=6usize;", ""),
        FORWARD.replace("count<=6usize", "count<=7usize"),
        FORWARD.replace("len(result)<=count", "len(result)==count"),
        FORWARD.replace("ensures Ready(p);", ""),
        FORWARD.replace("reserve(p,count)", "reserve(p,1usize)"),
        FORWARD.replace(
            "return reserve(p,count);",
            "let hidden=p.cursor;return reserve(p,count);",
        ),
    ] {
        assert_ne!(bad, FORWARD);
        assert!(relay(&bad).verify_caller("forward", &[p.root()]).is_err());
    }
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    for bad in [
        "let hidden=arena.cursor;",
        "let hidden=arena.slots[0];",
        "unfold Ready(arena);",
        "free(arena);",
    ] {
        let source = client(&format!("{bad} release(arena); return 0;"));
        assert!(
            app(&source, "app::main")
                .verify_caller("app", &[p.root(), r.relay().unwrap()])
                .is_err()
        );
    }
}

#[test]
fn symbolic_view_checks_bounds_loans_and_unknown_contents() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let verify = |body: &str| {
        app(&client(body), "app::main").verify_caller("app", &[p.root(), r.relay().unwrap()])
    };
    for bad in [
        "let v=allocate(&mut *arena,7usize);release(arena);return 0;",
        "let v=allocate(&mut *arena,1usize);let x=v[0];release(arena);return x;",
        "let v=allocate(&mut *arena,1usize);assert len(v)>0usize;release(arena);return 0;",
        "let v=allocate(&mut *arena,1usize);if len(v)>0usize {assert v[0]==0;} release(arena);return 0;",
        "release(arena);release(arena);return 0;",
    ] {
        match verify(bad) {
            Err(CallerError::Unproved(d)) => assert!(!d.is_empty()),
            result => panic!("{bad}: {result:?}"),
        }
    }
    for bad in [
        "let v=allocate(&mut *arena,1usize);clear(&mut *arena);let n=len(v);release(arena);return 0;",
        "let v=allocate(&mut *arena,1usize);release(arena);let n=len(v);return 0;",
        "let v=allocate(&mut *arena,1usize);let a=&mut v[..];clear(&mut *arena);if len(a)>0usize {a[0]=1;}release(arena);return 0;",
    ] {
        assert!(
            matches!(verify(bad), Err(CallerError::ExpiredView(_))),
            "{bad}"
        );
    }
    assert!(matches!(
        verify("return 0;"),
        Err(CallerError::OutstandingOwner(_))
    ));
    verify("let other=create();let v=allocate(&mut *arena,1usize);clear(&mut *other);assert len(v)<=1usize;release(other);release(arena);return 0;").unwrap();
    verify("let mut x=42;let v=allocate(&mut *arena,1usize);assert len(v)<=1usize;assert x==42;release(arena);return x;").unwrap();
}
