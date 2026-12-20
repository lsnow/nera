//! The source language does not issue trust entries. Exercise the very same
//! admission gates with validated VIR, without manufacturing a provider token.
use super::super::{ProviderError, check_closure, provider_program};
use crate::{
    session::{LinkError, link::check_closed_application},
    verification::verify_unit,
    verifier::summary::SummaryValidationError,
    *,
};

#[test]
fn checked_entry_assumption_is_not_provider_or_link_authority() {
    let output = analyze(&SourceFile::from_text(
        "entry.nera",
        "fn main()->u64 {return 42;}",
    ));
    let unit = output.vir().unwrap();
    let config = CfgAnalysisConfig::default();
    let base = provider_program(unit).unwrap();
    let report = verify_program(&base, config).unwrap();
    check_closure(&base, &report, config).unwrap();
    let clean = verify_unit(unit.as_unit().clone(), config);
    check_closed_application(&clean).unwrap();
    let mut raw = unit.as_unit().clone();
    let function = raw.runtime.entry;
    let origin = raw
        .source_map
        .origin_at(VirLocation::FunctionEntry { function })
        .unwrap()
        .id;
    let clause = VirSpecClauseId::new(raw.specs.clauses().len() as u32);
    let root = VirSpecTermId::new(raw.specs.terms().len() as u32);
    let id = VirTrustEntryId::new(0);
    raw.specs.terms_mut().push(VirSpecTerm {
        id: root,
        clause,
        ty: VirSpecType::Bool,
        kind: VirSpecTermKind::Bool(true),
        origin,
    });
    raw.specs.clauses_mut().push(VirSpecClause {
        id: clause,
        owner: VirSpecClauseOwner::TrustEntry(id),
        location: VirSpecLocation::FunctionEntry { function },
        origin: VirSpecClauseOrigin::Explicit { origin },
        kind: VirSpecClauseKind::Logic { root },
    });
    raw.specs.trust_entries_mut().push(VirTrustEntry {
        id,
        scope: VirTrustScope::FunctionEntry { function },
        policy: VirTrustPolicyKind::EntryPointAssumption,
        clause,
        origin,
    });
    let trusted = verify_unit(raw, config);
    assert!(trusted.is_checked(), "{:?}", trusted.failure());
    let verified = trusted.verification().unwrap();
    let [entry] = verified.trust_report().entries() else {
        panic!()
    };
    assert_eq!(
        (entry.id(), entry.clause(), entry.origin()),
        (id, clause, origin)
    );
    let selected = trusted.validated_unit().unwrap();
    assert_eq!(selected.as_unit().runtime, unit.as_unit().runtime);
    let program = selected.resolve().unwrap();
    assert_eq!(
        clean.verification().unwrap().functions()[&function]
            .summary()
            .validate_structure(&program, function, config),
        Err(SummaryValidationError::Binding)
    );
    assert!(matches!(
        provider_program(selected),
        Err(ProviderError::Unsupported(
            "provider cannot rely on application trust"
        ))
    ));
    assert!(matches!(
        check_closure(&program, verified, config),
        Err(ProviderError::Unsupported(
            "incomplete or trusted provider report"
        ))
    ));
    assert_eq!(
        check_closed_application(&trusted),
        Err(LinkError::ClosedVerification)
    );
}
