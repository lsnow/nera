use super::*;
use ObligationStatus::{Refuted, Unknown};
use ResourceObligationKind as K;
use nera::verification::VerificationPreview;

fn client() -> String {
    let imports = APP.split_once("fn main").unwrap().0;
    format!(
        "{imports}fn main()->u64 {{let p=create();let a=take(&mut *p,42);let n=get(&mut *p,a);let ok=put(&mut *p,a);destroy(p);return n;}}"
    )
}
fn failed(lib: &str, app: &str) -> VerificationPreview {
    let v = full(lib, app, "app::main").verify("app").unwrap();
    assert!(
        !v.is_checked() && v.verification().is_some(),
        "{:?}",
        v.outcome()
    );
    v
}
fn reject(
    lib: &str,
    name: &str,
    site: &str,
    status: ObligationStatus,
    matches: impl Fn(&DiagnosticCheck) -> bool,
) {
    let v = failed(lib, &client());
    let r = v.verification().unwrap();
    let target = format!("pool::{name}");
    let f = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == target)
        .unwrap();
    assert!(!r.functions()[&f.id].is_verified());
    assert!(
        r.diagnostics().iter().any(|d| {
            let span = d.source_span();
            d.function() == f.id
                && d.status() == status
                && &lib[span.start()..span.end()] == site
                && matches(d.check())
        }),
        "{name}: {site}"
    );
    assert!(
        r.functions()
            .values()
            .flat_map(|f| &f.summary().call_uses)
            .any(|c| c.symbol == target && c.outcome == CallSummaryOutcome::NotClosed)
    );
}
#[test]
fn slot_identity_occupancy_and_generation_are_checked_before_read_or_recycle() {
    for name in ["get", "put"] {
        let at = LIB.find(&format!("pub fn {name}(")).unwrap();
        for (guard, site) in [
            ("same", "assert same;"),
            ("index==0usize", "assert index==0usize;"),
            ("p.next0==3usize", "assert p.next0==3usize;"),
            ("p.next1==3usize", "assert p.next1==3usize;"),
            ("current==generation", "assert current==generation;"),
        ] {
            let lib = format!(
                "{}{}",
                &LIB[..at],
                LIB[at..].replacen(&format!("if {guard} {{"), "if true {", 1)
            );
            reject(
                &lib,
                name,
                site,
                Unknown,
                |d| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..})),
            );
        }
    }
}
#[test]
fn cold_bytes_missing_commit_bounds_and_read_only_frame_fail_at_distinct_consumers() {
    let cold = LIB.replace(
        "let p=alloc<Pool>(1);",
        "let p=alloc<Pool>(1);let n=p.slots[1];",
    );
    let uninitialized = |d: &DiagnosticCheck| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::MemoryInitialized{..}));
    reject(&cold, "create", "p.slots[1]", Refuted, uninitialized);
    let bad = LIB.replace("if p.initialized_count>1usize", "if true");
    reject(&bad, "get", "p.slots[1]", Unknown, uninitialized);
    let missing = LIB.replace("if p.initialized_count<2usize {p.slots[1]=0;}", "");
    reject(
        &missing,
        "take",
        "fold Ready(p);",
        Unknown,
        |d| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..})),
    );
    let frame = LIB.replace("let v=p.slots[1];", "p.slots[1]=4;let v=p.slots[1];");
    reject(&frame, "get", "writes ();", Refuted, |d| {
        matches!(d, DiagnosticCheck::Frame { write: true, .. })
    });
    let bounds = LIB.replace("p.slots[1]=value;", "p.slots[2]=value;");
    let v = full(&bounds, &client(), "app::main").verify("app").unwrap();
    let at = bounds.find("[2]=value;").unwrap() + 1;
    assert!(v.verification().is_none());
    assert!(
        v.frontend_issues()
            .iter()
            .any(|e| e.kind() == FrontendIssueKind::Elaboration
                && e.diagnostic().message() == "constant array index is out of bounds"
                && e.diagnostic().primary_span() == ByteSpan::new(at, at + 1))
    );
}
#[test]
fn the_last_stamp_is_usable_but_can_never_wrap_to_zero() {
    let (lib, app) = saturated();
    let v = full(&lib, &app, "app::main").verify("app").unwrap();
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    for i in [0, 1] {
        let bad = LIB.replace(
            &format!("p.gen{i}<18446744073709551615"),
            &format!("p.gen{i}<=18446744073709551615"),
        );
        reject(
            &bad,
            "take",
            &format!("ensures old(p.gen{i})<=p.gen{i};"),
            Unknown,
            |d| matches!(d, DiagnosticCheck::Postcondition(_)),
        );
    }
}
#[test]
fn a_ticket_does_not_grant_access_after_destroy_or_during_an_exclusive_loan() {
    for (from, to, conflict) in [
        ("destroy(p);", "destroy(p);let again=get(&mut *p,a);", false),
        (
            "let n=get(&mut *p,a);",
            "let r=&mut *p;let n=get(&mut *p,a);let v=get(&mut *r,a);",
            true,
        ),
    ] {
        let app = client().replace(from, to);
        let at = app.find(to).unwrap() + to.rfind("&mut *p").unwrap();
        let v = failed(LIB, &app);
        assert!(v.verification().unwrap().diagnostics().iter().any(|d|{
            d.source_span()==ByteSpan::new(at,at+7).unwrap() && d.status()==Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!((conflict,o.kind()),(true,K::LoanCompatible{..})|(false,K::AllocationLive{..})))
        }));
    }
    let twice = LIB.replace("    free(p);", "    free(p);\n    free(p);");
    let second = twice.rfind("free(p);").unwrap();
    reject(
        &twice,
        "destroy",
        "free(p);",
        Refuted,
        |d| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PermissionAvailable{..}) && o.source_span().start()==second),
    );
}
