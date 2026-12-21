use super::*;

#[derive(Clone, Copy)]
enum Check {
    Loan,
    Bounds,
    Overflow,
    Init,
    Assert,
    Post,
    Call,
}
fn reject(
    v: &VerificationPreview,
    function: &str,
    at: usize,
    status: ObligationStatus,
    check: Check,
) {
    let report = v.verification().unwrap();
    assert!(!v.is_checked());
    let id = v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap()
        .id;
    assert!(
        report.diagnostics().iter().any(|d| {
            if d.function() != id || d.source_span().start() != at || d.status() != status {
                return false;
            }
            match d.check() {
                DiagnosticCheck::Resource(o) => matches!(
                    (check, o.kind()),
                    (Check::Loan, K::LoanCompatible { .. })
                        | (Check::Bounds, K::SliceRangeWithinBounds { .. })
                        | (Check::Overflow, K::IndexStrideNoOverflow { .. })
                        | (Check::Init, K::ObjectValueBytesInitialized { .. })
                        | (Check::Assert, K::CheckTrue { .. })
                        | (Check::Call, K::CallContractPrecondition { .. })
                ),
                DiagnosticCheck::Postcondition { .. } => matches!(check, Check::Post),
                _ => false,
            }
        }),
        "{function} at {at} {status:?}"
    );
    let (target, outcome) = if matches!(check, Check::Call) {
        ("regions::windows", CallSummaryOutcome::Preconditions)
    } else {
        (function, CallSummaryOutcome::NotClosed)
    };
    assert!(
        report
            .functions()
            .values()
            .flat_map(|f| &f.summary().call_uses)
            .any(|c| c.symbol == target && c.outcome == outcome),
        "{target}"
    );
}
#[test]
fn missing_bounds_overlap_and_overflow_fail_the_producer() {
    for (name, old, bad, site, status, check) in [
        (
            "windows",
            "requires b<=c;",
            "requires b<=24usize;",
            "&mut p.data[c..d]",
            Unknown,
            Check::Loan,
        ),
        (
            "blocks",
            "let b=l+l;",
            "let b=h+h;",
            "&mut p.data[b..b+4usize]",
            Refuted,
            Check::Loan,
        ),
        (
            "blocks",
            "requires high<6usize;",
            "",
            "[a..a+4usize]",
            Unknown,
            Check::Overflow,
        ),
        (
            "rows",
            "let b=y+y+v;",
            "let b=x+x+v;",
            "&mut p.data[b..b+2usize]",
            Unknown,
            Check::Loan,
        ),
        (
            "rows",
            "requires u<5usize;",
            "requires u<6usize;",
            "[a..a+2usize]",
            Unknown,
            Check::Bounds,
        ),
        (
            "columns",
            "base+v",
            "base+u",
            "&mut p.data[base+u]",
            Refuted,
            Check::Loan,
        ),
        (
            "scatter",
            "if i!=j",
            "if true",
            "&mut p.data[j]",
            Unknown,
            Check::Loan,
        ),
        (
            "scatter",
            "if i!=k",
            "if true",
            "&mut p.data[k]",
            Unknown,
            Check::Loan,
        ),
        (
            "scatter",
            "if j!=k",
            "if true",
            "&mut p.data[k]",
            Unknown,
            Check::Loan,
        ),
    ] {
        let lib = REGIONS.replacen(old, bad, 1);
        assert_ne!(lib, REGIONS);
        let v = page(&lib, APP).verify("app").unwrap();
        reject(
            &v,
            &format!("regions::{name}"),
            lib.rfind(site).unwrap(),
            status,
            check,
        );
    }
}
#[test]
fn application_must_establish_the_gap() {
    let client = APP.replace("5usize,5usize", "6usize,5usize");
    let v = page(REGIONS, &client).verify("app").unwrap();
    reject(
        &v,
        "app::main",
        client.find("windows(").unwrap(),
        Refuted,
        Check::Call,
    );
}
#[test]
fn slot_identity_initialization_alias_and_real_metadata_change_are_distinct() {
    for (name, old, bad, site, status, check) in [
        (
            "live",
            "if g==current",
            "if true",
            "assert g==current;",
            Unknown,
            Check::Assert,
        ),
        (
            "swap",
            "if i!=j",
            "if true",
            "&mut p.slots[j]",
            Unknown,
            Check::Loan,
        ),
        (
            "swap",
            "if p.initialized_count==2usize",
            "if true",
            "&mut p.slots[i]",
            Unknown,
            Check::Init,
        ),
        (
            "swap",
            "*right=tmp;",
            "*right=tmp; p.initialized_count=1usize;",
            "ensures p.initialized_count==old(p.initialized_count);",
            Unknown,
            Check::Post,
        ),
    ] {
        let lib = POOL.replacen(old, bad, 1);
        assert_ne!(lib, POOL);
        let start = lib.find(&format!("fn {name}(")).unwrap();
        let at = start + lib[start..].find(site).unwrap();
        let v = slots(&lib, "slots::main").verify("slots").unwrap();
        reject(&v, &format!("pool::{name}"), at, status, check);
    }
}
