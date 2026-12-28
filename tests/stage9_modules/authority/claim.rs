use super::*;
use nera::verification::{VerificationPreview, costs::measure};

const CARRIER: &str = include_str!("../../support/claim-baseline.nera");
fn preview(source: &str) -> VerificationPreview {
    CompilerSession::new(db(&[("input", source)]), Default::default())
        .unwrap()
        .verify("input")
        .unwrap()
}
fn edit(from: &str, to: &str) -> String {
    assert_eq!(CARRIER.matches(from).count(), 1);
    CARRIER.replace(from, to)
}

#[test]
fn copied_coordinates_do_not_express_the_five_linear_debts() {
    use ObligationStatus::{Refuted, Unknown};
    let v = preview(CARRIER);
    assert!(v.is_checked());
    let report = v.verification().unwrap();
    assert_eq!(v.counts().unwrap().total(), 872);
    assert_eq!(
        report
            .functions()
            .values()
            .map(|f| f.cfg().obligations().len())
            .sum::<usize>(),
        866
    );
    assert!(report.trust_report().entries().is_empty());
    assert_eq!(report.functions().len(), 6);
    assert!(
        report
            .functions()
            .values()
            .all(|f| f.summary().state == SummaryState::Closed && f.summary().audit_complete)
    );
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    // These mutations violate the proposed protocol, NOT the current
    // carrier's type. Only the explicit checks expose them. Never run them.
    for (from, to, condition, status) in [
        (
            "let u=transfer(t);",
            "let again=issue(&mut *left); let u=transfer(t);",
            "left.busy==0",
            Refuted,
        ),
        (
            "let fresh=issue",
            "let twice=redeem(&mut *left,t); let fresh=issue",
            "left.busy==1",
            Refuted,
        ),
        (
            "let v=redeem(&mut *left,u);",
            "let v=redeem(&mut *right,u);",
            "u.origin==&raw mut right.value",
            Unknown,
        ),
        (
            "let w=redeem(&mut *left,fresh);",
            "let w=redeem(&mut *left,u);",
            "left.epoch==u.stamp",
            Unknown,
        ),
        (
            "let w=redeem(&mut *left,fresh);",
            "",
            "left.busy==0",
            Refuted,
        ),
    ] {
        let v = preview(&edit(from, to));
        assert!(v.is_checked(), "{condition}: {:?}", v.frontend_issues());
        assert!(
            v.verification()
                .unwrap()
                .trust_report()
                .entries()
                .is_empty()
        );
        let check = format!("assert {condition};");
        let src = edit(from, &format!("{check} {to}"));
        let checked = preview(&src);
        assert!(!checked.is_checked());
        let d = &checked.diagnostics().unwrap()[0];
        assert_eq!(d.status(), status);
        assert!(
            matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(),ResourceObligationKind::CheckTrue{..}))
        );
        let span = d.source_span();
        assert_eq!(&src[span.start()..span.end()], check);
    }
}

#[test]
fn independent_claim_declaration_stops_before_verification() {
    let decl = "predicate Held(p:ptr<u64>,t:u64) { t>0; }";
    let src = edit("fn create", &format!("{decl}\nfn create"));
    let (v, cost) = measure(|| preview(&src));
    assert_eq!(cost.programs, 0);
    assert!(v.validated_unit().is_none() && v.verification().is_none());
    let issue = &v.frontend_issues()[0];
    assert_eq!(issue.kind(), FrontendIssueKind::Unsupported);
    let d = issue.diagnostic();
    assert_eq!(
        d.message(),
        "predicate bodies require finite owned storage, validated initialization ranges and 64-bit word bounds"
    );
    let span = d.primary_span().unwrap();
    assert_eq!(&src[span.start()..span.end()], decl);
    // Same types and pure condition with a physical owner is expressible,
    // but adding that premise would not model an independent credential.
    assert!(preview(&src.replace("{ t>0; }", "{ owns(p); t>0; }")).is_checked());
}
