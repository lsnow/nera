use super::*;
use ObligationStatus::{Refuted, Unknown};
use ResourceObligationKind as K;
fn client() -> String {
    let imports = APP.split_once("// End").unwrap().0;
    format!(
        "{imports}fn main()->u64 {{let p=create();let a=allocate(&mut *p,1usize);let v=view(&mut *p,a);let n=len(v);let ok=deallocate(&mut *p,a);destroy(p);return 42;}}"
    )
}
fn reject(
    lib: &str,
    app: &str,
    name: &str,
    site: &str,
    status: ObligationStatus,
    check: impl Fn(&DiagnosticCheck) -> bool,
) {
    let v = full(lib, app, "app::main").verify("app").unwrap();
    assert!(!v.is_checked(), "{name} {site}");
    let (f, body) = function(&v, name);
    assert!(!body.is_verified());
    let r = v.verification().unwrap();
    let src = if name.starts_with("buddy::") {
        lib
    } else {
        app
    };
    assert!(
        r.diagnostics().iter().any(|d| d.function() == f.id
            && d.status() == status
            && text(src, d.source_span()) == site
            && check(d.check())),
        "{name} {site}"
    );
    if name.starts_with("buddy::") && app != transitions::COLD {
        assert!(
            function(&v, "app::main")
                .1
                .summary()
                .call_uses
                .iter()
                .any(|c| c.symbol == name && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}
#[test]
fn same_heap_class_and_generation_are_required_at_both_consumers() {
    for name in ["buddy::view", "buddy::deallocate"] {
        let start = LIB.find(&format!("pub fn {}(", &name[7..])).unwrap();
        for guard in ["same", "kind==1usize", "current==stamp"] {
            let bad = format!(
                "{}{}",
                &LIB[..start],
                LIB[start..].replacen(&format!("if {guard} {{"), "if true {", 1)
            );
            reject(
                &bad,
                &client(),
                name,
                &format!("assert {guard};"),
                Unknown,
                |d| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..})),
            );
        }
    }
}
#[test]
fn missing_initialization_and_header_writes_fail_in_the_provider() {
    let bad = LIB.replace("p.data=[0;4];", "p.data[0]=0;");
    reject(
        &bad,
        &client(),
        "buddy::create",
        "fold Ready(p);",
        Unknown,
        |d| matches!(d,DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateActionValid{..})),
    );
    let bad = LIB.replace("let left=&mut", "p.mode=0usize;let left=&mut");
    reject(&bad, &client(), "buddy::view", "writes ();", Refuted, |d| {
        matches!(d, DiagnosticCheck::Frame { .. })
    });
}
#[test]
fn overlap_premature_merge_and_skipped_split_fail_the_transition() {
    for (old, new, mode, class, op, site) in [
        (
            "p.mode=4usize;",
            "p.mode=3usize;",
            1,
            1,
            "allocate",
            "ensures p.mode==4usize;",
        ),
        (
            "p.mode=2usize;",
            "p.mode=0usize;",
            4,
            1,
            "deallocate",
            "ensures !result || p.mode==2usize || p.mode==1usize;",
        ),
        (
            "p.mode=1usize;",
            "p.mode=0usize;",
            0,
            1,
            "allocate",
            "ensures p.mode==1usize;",
        ),
        (
            "if mode==0usize {\n                    if p.left",
            "if mode==1usize {\n                    if p.left",
            1,
            2,
            "allocate",
            "ensures p.mode==1usize;",
        ),
    ] {
        let lib = LIB.replacen(old, new, 1);
        assert_ne!(lib, LIB);
        assert!(
            full(&lib, transitions::COLD, "app::main")
                .verify("app")
                .unwrap()
                .is_checked()
        );
        let (bad, _) = transitions::specialize(&lib, mode, class, false);
        reject(
            &bad,
            transitions::COLD,
            &format!("buddy::{op}"),
            site,
            Refuted,
            |d| matches!(d, DiagnosticCheck::Postcondition(_)),
        );
    }
}
#[test]
fn the_root_and_left_buddy_share_a_non_wrapping_generation() {
    let (lib, app) = saturated();
    let v = full(&lib, &app, "app::main").verify("app").unwrap();
    assert!(v.is_checked());
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    for side in ["left", "right"] {
        let guard = format!("p.{side}<18446744073709551615");
        let bad = LIB.replace(&guard, &guard.replace('<', "<="));
        reject(
            &bad,
            &client(),
            "buddy::allocate",
            &format!("ensures old(p.{side})<=p.{side};"),
            Unknown,
            |d| matches!(d, DiagnosticCheck::Postcondition(_)),
        );
    }
}
#[test]
fn client_cannot_cross_a_buddy_boundary_or_recycle_under_a_live_view() {
    for (old, new, site, kind) in [
        ("let n=len(v);", "let x=v[0];", "[0]", 0),
        ("let n=len(v);", "if len(v)==2usize {v[2]=1;}", "[2]", 0),
        (
            "destroy(p);",
            "if len(v)>0usize {v[0]=1;} destroy(p);",
            "&mut *p",
            1,
        ),
        (
            "destroy(p);",
            "destroy(p);let x=allocate(&mut *p,2usize);",
            "&mut *p",
            2,
        ),
        ("destroy(p);", "destroy(p);destroy(p);", "p", 3),
    ] {
        let bad = client().replace(old, new);
        reject(
            LIB,
            &bad,
            "app::main",
            site,
            Refuted,
            |d| matches!(d,DiagnosticCheck::Resource(o) if matches!((kind,o.kind()),(0,K::SliceIndexWithinBounds{..})|(1,K::LoanCompatible{..})|(2,K::AllocationLive{..})|(3,K::PermissionAvailable{..}))),
        );
    }
}
