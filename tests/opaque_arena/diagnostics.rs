use super::{
    caller::{app, provider, relay},
    fixture::{self, APP, FORWARD, LIBRARY},
};
use nera::{
    ByteSpan,
    session::{
        CallerError, Incompatibility, LinkError, ReuseError,
        diagnostics::{ModuleReason as R, SiteRole as S},
    },
    verification::AdviceTarget,
};
fn text(src: &str, span: ByteSpan) -> &str {
    &src[span.start()..span.end()]
}
fn client(body: &str) -> String {
    format!(
        "{}fn main()->u64 {{let owner=create(); {body} }}",
        APP.split_once("fn main").unwrap().0
    )
}
#[test]
fn private_provider_failure_is_redacted_and_stale_inputs_have_no_borrowed_positions() {
    let bad = format!("{LIBRARY}\nfn hidden_failure()->u64 ensures result==0; {{return 1;}}");
    let failure = relay(&bad.replace("module arena;", "module forward;"))
        .verify_provider("forward")
        .unwrap_err();
    let d = failure.public_diagnostic();
    assert_eq!(d.reason, R::ProviderUnproved);
    assert!(
        d.module.is_none()
            && d.declaration.is_none()
            && d.primary.is_none()
            && d.related.is_empty()
    );
    assert_eq!(d.advice().target, AdviceTarget::Implementation);
    assert!(!format!("{d:?} {:?}", d.advice()).contains("hidden_failure"));
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let a = app(APP, "app::main")
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let full = fixture::session(&bad, FORWARD, APP);
    let d = full
        .link_application_detailed(&a, &[&r], &[&p])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::ImplementationInput);
    assert!(d.primary.is_none() && d.related.is_empty());
}
#[test]
fn expired_view_has_three_distinct_sites_even_through_aliases() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    for (operation, cleanup) in [
        ("clear(&mut *owner)", "release(owner);"),
        ("release(owner)", ""),
    ] {
        let src = client(&format!(
            "let v=allocate(&mut *owner,1usize);let a=&mut v[..];{operation};let n=len(a);{cleanup}return 0;"
        ));
        let failure = app(&src, "app::main")
            .verify_caller_detailed("app", &[p.root(), r.relay().unwrap()])
            .unwrap_err();
        let d = &failure.diagnostic;
        assert_eq!(d.reason, R::ExpiredView);
        assert_eq!(d.advice().target, AdviceTarget::Caller);
        assert!(d.advice().unchecked.contains("aliases"));
        let corrected = client(&format!(
            "let v=allocate(&mut *owner,1usize);let a=&mut v[..];let n=len(a);{operation};{cleanup}return 0;"
        ));
        app(&corrected, "app::main")
            .verify_caller("app", &[p.root(), r.relay().unwrap()])
            .unwrap();
        assert!(matches!(failure.error,CallerError::ExpiredView(span) if Some(span)==d.primary));
        assert_eq!(text(&src, d.primary.unwrap()), "a");
        let sites: Vec<_> = d
            .related
            .iter()
            .map(|s| (s.role, text(&src, s.span)))
            .collect();
        assert_eq!(
            sites[..3],
            [
                (S::OwnerCreated, "create()"),
                (S::ViewCreated, "allocate(&mut *owner,1usize)"),
                (S::SourceReused, operation)
            ]
        );
        assert_eq!(sites[3].0, S::Import);
        assert_eq!(d.dependency.as_deref(), Some("forward"));
        for private in [
            "cursor",
            "slots",
            "$view",
            "$input",
            "$length",
            "ArraySlice",
        ] {
            assert!(!format!("{failure:?}").contains(private));
        }
    }
}
#[test]
fn module_site_cap_is_explicit_and_does_not_change_the_original_error() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let src = client(&format!(
        "{} release(owner);return 0;",
        "clear(&mut *owner);".repeat(18)
    ));
    let s = app(&src, "app::main");
    let a = s
        .verify_caller_detailed("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let failure = a.check_reuse_detailed(&s, &[p.root()]).unwrap_err();
    assert_eq!(failure.error, ReuseError::Missing("forward".into()));
    assert_eq!(failure.diagnostic.related.len(), 16);
    assert!(failure.diagnostic.truncated);
}
#[test]
fn outstanding_owner_and_missing_predicate_are_distinct() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let check = |src: &str| {
        app(src, "app::main")
            .verify_caller_detailed("app", &[p.root(), r.relay().unwrap()])
            .unwrap_err()
            .diagnostic
    };
    let src = client("let other=create();release(other);return 0;");
    let d = check(&src);
    assert_eq!(d.reason, R::OutstandingOwner);
    assert_eq!(d.related[0].role, S::OwnerCreated);
    assert_eq!(d.related[0].span.start(), src.find("create()").unwrap());
    assert_eq!(d.related.len(), 1);
    let src = APP.replacen("ensures Ready(arena);", "", 1);
    let d = check(&src);
    assert_eq!(d.reason, R::PredicateResponsibility);
    assert_eq!(d.dependency.as_deref(), Some("arena"));
    assert!(text(&src, d.related[0].span).contains("Ready"));
    assert!(text(&src, d.primary.unwrap()).contains("fn client"));
}
#[test]
fn failed_application_and_delegate_retain_local_call_and_import() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let src = client("let v=allocate(&mut *owner,7usize);release(owner);return 0;");
    let d = app(&src, "app::main")
        .verify_caller_detailed("app", &[p.root(), r.relay().unwrap()])
        .unwrap_err()
        .diagnostic;
    assert!(matches!(d.reason, R::CallerCheck(_)), "{d:?}");
    assert!(
        d.related
            .iter()
            .any(|s| s.role == S::Call && text(&src, s.span).contains("7usize")),
        "{d:?}"
    );
    assert!(
        d.related
            .iter()
            .any(|s| s.role == S::Import && text(&src, s.span).contains("allocate")),
        "{d:?}"
    );
    let src = FORWARD.replace("count<=6usize", "count<=7usize");
    let d = relay(&src)
        .verify_caller_detailed("forward", &[p.root()])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::DelegateMismatch);
    assert_eq!(text(&src, d.primary.unwrap()), "reserve(p,count)");
    assert!(
        d.related
            .iter()
            .any(|s| s.role == S::Import && text(&src, s.span).contains("reserve"))
    );
}
#[test]
fn missing_import_includes_type_only_edges_but_changed_source_has_no_stale_spans() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let session = app(APP, "app::main");
    let a = session
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let d = session
        .verify_caller_detailed("app", &[r.relay().unwrap()])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::Import);
    assert_eq!(d.related.len(), 2);
    let d = a
        .check_reuse_detailed(&session, &[r.relay().unwrap()])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::Missing);
    assert_eq!(d.related.len(), 2);
    assert!(
        d.related
            .iter()
            .all(|s| s.role == S::Import && text(APP, s.span).contains("arena::"))
    );
    let changed = app(&format!("\n{APP}"), "app::main");
    let d = a
        .check_reuse_detailed(&changed, &[])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::CallerInput);
    assert!(d.related.is_empty() && d.primary.is_none());
}
#[test]
fn link_identifies_exact_transitive_edge_and_no_private_implementation() {
    let p = provider(LIBRARY);
    let stronger = LIBRARY.replace(
        "ensures len(result)<=count;",
        "ensures len(result)<=count; ensures len(result)<=6usize;",
    );
    let strict = provider(&stronger);
    let r = relay(FORWARD)
        .verify_caller("forward", &[strict.root()])
        .unwrap();
    let a = app(APP, "app::main")
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let full = fixture::session(LIBRARY, FORWARD, APP);
    let failure = full
        .link_application_detailed(&a, &[&r], &[&p])
        .unwrap_err();
    assert!(matches!(
        failure.error,
        LinkError::Import {
            error: ReuseError::Incompatible { .. },
            ..
        }
    ));
    let d = &failure.diagnostic;
    assert_eq!(d.reason, R::Incompatible(Incompatibility::Ensures));
    assert_eq!(d.advice().target, AdviceTarget::Interface);
    assert!(d.advice().unchecked.contains("public guarantee"));
    assert_eq!(d.module.as_deref(), Some("forward"));
    assert_eq!(d.dependency.as_deref(), Some("arena"));
    assert_eq!(d.related.len(), 2);
    assert!(
        d.related
            .iter()
            .all(|s| text(FORWARD, s.span).contains("reserve"))
    );
    assert_eq!(d.related[1].role, S::Call);
    assert_eq!(d.related[1].target, d.declaration);
    assert!(!format!("{failure}").contains("cursor"));
    let d = full
        .link_application_detailed(&a, &[], &[&p])
        .unwrap_err()
        .diagnostic;
    assert_eq!(d.reason, R::MissingProof);
    assert_eq!(d.module.as_deref(), Some("forward"));
    assert!(d.related.is_empty());
}
