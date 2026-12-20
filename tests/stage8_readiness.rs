//! Readiness audit, not an independent checker. Keep new obligation families
//! visible even when the selected source corpus does not exercise a new rule.
use nera::{
    verification::{
        VerificationPreview,
        costs::{Work, measure},
        verify_source, verify_unit,
    },
    verifier::{
        relation::{
            audit::{QueryWitness, RelationReplayCache},
            difference::{DifferenceDerivation, DifferenceStop, replay_difference},
        },
        summary::{
            EvidenceKind, SummaryFinding, SummaryState, SummaryValidationError, audit::SummaryAudit,
        },
    },
    *,
};
use std::collections::BTreeSet;
#[path = "support/spec_arithmetic.rs"]
mod arithmetic;
#[path = "support/spec_arena.rs"]
#[allow(dead_code)]
mod spec_arena;

// Group by the primary fact needed for replay, not by the instruction that
// emitted the check. A single instruction can have several responsibilities.
fn family(k: ResourceObligationKind) -> &'static str {
    use ResourceObligationKind::*;
    match k {
        PredicateCleanupPreserved { .. }
        | PredicateInvariantPreserved { .. }
        | PredicateInterfaceValid { .. }
        | PredicateCarrierMovable { .. }
        | PredicateAddressObservable { .. }
        | PredicateActionValid { .. }
        | PredicateBoundaryRestored { .. } => "predicate",
        LoopResourcesPreserved { .. } | LoopInvariantEstablished { .. } => "loop",
        PointerSameInstance { .. }
        | PointerCompatibleDomain { .. }
        | PointerDistanceNonnegative { .. }
        | PointerDomainContains { .. }
        | AllocationInstanceFresh { .. }
        | AllocationSizeNonZero { .. }
        | AllocationSizeWithinLimit { .. }
        | AllocationExtentExact { .. }
        | PointerProvenanceKnown { .. }
        | AllocationTracked { .. }
        | AllocationLive { .. }
        | PointerMemoryAccessMatches { .. }
        | PointerAtAllocationBase { .. } => "allocation",
        PointerOffsetNoOverflow { .. }
        | PointerOffsetWithinBounds { .. }
        | IndexWithinBounds { .. }
        | IndexStrideNoOverflow { .. }
        | SliceIndexWithinBounds { .. }
        | SliceRangeOrdered { .. }
        | SliceRangeWithinBounds { .. }
        | SliceRangeStrideNoOverflow { .. }
        | BorrowProjectionRangeOrdered { .. }
        | BorrowProjectionRangeWithinSource { .. }
        | AddressCalculationNoOverflow { .. }
        | AddressObjectWithinBounds { .. }
        | AddressObjectAligned { .. }
        | AccessWithinBounds { .. }
        | AccessAligned { .. } => "range",
        MemoryInitialized { .. }
        | MemoryUninitialized { .. }
        | ObjectValueBytesInitialized { .. }
        | ObjectValueBytesUninitialized { .. } => "initialization",
        ObjectRepresentationValid { .. }
        | ObjectActiveVariantKnown { .. }
        | ActiveVariantAllowsAccess { .. }
        | ObjectAllocationLive { .. }
        | ObjectWithinBounds { .. }
        | ObjectAligned { .. }
        | ObjectStateWithinBudget { .. }
        | ObjectNonOverlapping { .. }
        | ObjectTriviallyCopyable { .. }
        | ObjectMoveSupported { .. }
        | ObjectTriviallyDroppable { .. }
        | ObjectBuiltinDroppable { .. }
        | ObjectDropPayloadValid { .. }
        | ObjectResourcePayloadEmpty { .. }
        | AggregateAbiPayloadValid { .. }
        | DropFlagKnown { .. }
        | ResourcePayloadLocationExact { .. }
        | ResourcePayloadAvailable { .. }
        | AllocationResourcePayloadEmpty { .. } => "object",
        PermissionAvailable { .. }
        | PermissionMatchesAllocation { .. }
        | PermissionCoversAccess { .. }
        | PermissionWritable { .. }
        | AllocationOwned { .. }
        | PermissionCanFree { .. }
        | PermissionCoversAllocation { .. }
        | OwnershipConserved { .. }
        | PermissionSplitPointInRange { .. }
        | PermissionOperandsDistinct { .. }
        | PermissionJoinCompatible { .. } => "authority",
        LoanPairQueriesWithinBudget { .. }
        | LoanRangeContained { .. }
        | LoanCompatible { .. }
        | LoanParentActive { .. }
        | LoanRegionIncluded { .. }
        | LoanEndedExactlyOnce { .. }
        | LoanWithinBudget { .. }
        | LoanAliasWithinBudget { .. }
        | LoanReborrowDepthWithinBudget { .. } => "loan",
        CheckTrue { .. } => "assertion",
        CallContractAvailable { .. } | CallContractPrecondition { .. } => "call",
    }
}

fn preview(src: &str) -> VerificationPreview {
    verify_source(
        &SourceFile::from_text("readiness.nera", src),
        Default::default(),
    )
}
const LOOP: &str = include_str!("../spec/cases/verify/loop-arena-initialize.nera");

#[test]
fn summary_indices_resolve_back_to_the_original_checks_and_findings() {
    let mut families = BTreeSet::new();
    let mut post = false;
    let mut proof = false;
    for p in [
        preview(LOOP),
        preview(include_str!("../spec/cases/verify/resource-export.nera")),
        preview(include_str!("../spec/cases/verify/node-window.nera")),
        preview(include_str!(
            "../spec/cases/verify/auxiliary-concat-call.nera"
        )),
        verify_unit(arithmetic::unit(8), Default::default()),
    ] {
        assert!(p.is_checked());
        let report = p.verification().unwrap();
        let unit = p.validated_unit().unwrap().resolve().unwrap();
        let (audit, read) = measure(|| SummaryAudit::from_report(report));
        assert_eq!((read.programs, read.work), (0, Work::default()));
        assert!(audit.memory_checked && audit.trust.entries().is_empty());
        let mut total = 0;
        for row in &audit.functions {
            let f = &report.functions()[&row.function];
            assert!(f.is_verified() && row.summary.audit_complete);
            let cfg = f.cfg();
            let mut expected = vec![];
            for (kind, records) in [
                (EvidenceKind::Cfg, cfg.obligations()),
                (EvidenceKind::Historical, cfg.summary_pending()),
            ] {
                for (index, r) in records.iter().enumerate() {
                    let o = r.obligation();
                    families.insert(family(o.kind()));
                    expected.push((
                        SummaryFinding {
                            kind: kind.clone(),
                            index,
                            status: o.status(),
                        },
                        r.finding(),
                    ));
                }
            }
            for (index, c) in f.postconditions().iter().enumerate() {
                post = true;
                expected.push((
                    SummaryFinding {
                        kind: EvidenceKind::Postcondition,
                        index,
                        status: c.check().status,
                    },
                    c.finding(),
                ));
            }
            for (index, c) in f.proofs().iter().enumerate() {
                proof = true;
                expected.push((
                    SummaryFinding {
                        kind: EvidenceKind::Proof,
                        index,
                        status: c.status(),
                    },
                    c.finding(),
                ));
            }
            assert_eq!(row.requirements, expected);
            assert!(
                row.summary
                    .faults
                    .requirements
                    .iter()
                    .eq(expected.iter().map(|(r, _)| r))
            );
            total += expected.len() - cfg.summary_pending().len();
            if !expected.is_empty() {
                let mut changed = row.summary.clone();
                changed.faults.requirements.pop();
                assert_eq!(
                    changed.validate_structure(&unit, row.function, p.config()),
                    Err(SummaryValidationError::Evidence)
                );
            }
        }
        assert_eq!(total, p.counts().unwrap().total());
    }
    assert!(post && proof);
    assert_eq!(
        families,
        BTreeSet::from([
            "allocation",
            "range",
            "initialization",
            "authority",
            "object",
            "loan",
            "loop",
            "assertion",
            "call",
            "predicate"
        ])
    );
}

#[test]
fn identical_memory_trace_does_not_authorize_a_different_ghost_proof() {
    let good = verify_unit(arithmetic::unit(8), Default::default());
    let bad = verify_unit(arithmetic::unit(u64::MAX), Default::default());
    assert!(good.is_checked() && !bad.is_checked());
    let unit = bad.validated_unit().unwrap().resolve().unwrap();
    assert_eq!(
        unit.runtime(),
        good.validated_unit().unwrap().resolve().unwrap().runtime()
    );
    let (cache, cost) = measure(|| RelationReplayCache::new(&unit, bad.config()).unwrap());
    assert_eq!(cost.programs, 1);
    let original = SummaryAudit::from_report(good.verification().unwrap());
    let mut actual = SummaryAudit::from_report(bad.verification().unwrap());
    let id = VirFunctionId::new(1);
    let row = original
        .functions
        .iter()
        .find(|r| r.function == id)
        .unwrap();
    assert!(!row.queries.is_empty());
    assert!(cache.accepts_memory_trace(id, &row.provenance, &row.queries, &row.relations));
    let old = &good.verification().unwrap().functions()[&id].proofs()[0];
    let current = &bad.verification().unwrap().functions()[&id].proofs()[0];
    assert_eq!(old.prove(), current.prove());
    assert_eq!(
        (old.status(), current.status()),
        (ObligationStatus::Proven, ObligationStatus::Unknown)
    );
    assert!(!cache.accepts_spec_trace(id, current.prove(), old.relation_queries()));
    assert!(cache.accepts_spec_trace(id, current.prove(), current.relation_queries()));
    assert!(!cache.accepts_summary_audit(&original));
    assert!(!actual.memory_checked);
    assert!(cache.accepts_summary_audit(&actual)); // faithful replay of failure
    let failed = actual.functions.iter().find(|r| r.function == id).unwrap();
    assert_ne!(failed.summary.state, SummaryState::Closed);
    assert!(
        failed
            .requirements
            .iter()
            .any(|(r, f)| r.kind == EvidenceKind::Proof
                && r.index == 0
                && r.status == ObligationStatus::Unknown
                && *f == current.finding())
    );
    actual.memory_checked = true;
    assert!(!cache.accepts_summary_audit(&actual));
}

#[test]
fn query_free_assertions_still_need_the_correct_pre_check_state() {
    for (op, value, status) in [
        ("==", AbstractBool::True, ObligationStatus::Proven),
        ("!=", AbstractBool::False, ObligationStatus::Refuted),
    ] {
        let src = format!("fn main(x:u64)->u64 {{ assert x{op}x; return x; }}");
        let p = preview(&src);
        assert_eq!(p.is_checked(), status.is_proven());
        let report = p.verification().unwrap();
        let (&id, f) = report.functions().first_key_value().unwrap();
        let cfg = f.cfg();
        assert!(cfg.relation_queries().is_empty());
        let (index, check) = cfg
            .obligations()
            .iter()
            .enumerate()
            .find(|(_, c)| {
                matches!(
                    c.obligation().kind(),
                    ResourceObligationKind::CheckTrue { .. }
                )
            })
            .unwrap();
        assert_eq!(check.obligation().status(), status);
        let ResourceObligationKind::CheckTrue { condition } = check.obligation().kind() else {
            unreachable!()
        };
        let VirLocation::Instruction { block, ordinal, .. } = check.location() else {
            panic!()
        };
        let states = cfg.block(block).unwrap().instruction_conditional_states();
        let [before] = states[ordinal as usize - 1].cases() else {
            panic!()
        };
        assert_eq!(before.value(condition), Some(&AbstractValue::Bool(value)));
        let unit = p.validated_unit().unwrap().resolve().unwrap();
        let cache = RelationReplayCache::new(&unit, p.config()).unwrap();
        assert!(cache.accepts_trace(id, &[]));
        let mut audit = SummaryAudit::from_report(report);
        assert!(cache.accepts_summary_audit(&audit));
        let row = &mut audit.functions[0];
        // A failed discovery check can occur again in the final CFG. Both
        // references have to resolve, but only the final one is charged.
        let historical: Vec<_> = row
            .requirements
            .iter()
            .filter(|(r, _)| r.kind == EvidenceKind::Historical)
            .collect();
        assert_eq!(historical.len(), usize::from(!status.is_proven()));
        assert_eq!(p.counts().unwrap().total(), cfg.obligations().len());
        if let [item] = historical.as_slice() {
            assert_eq!(cfg.summary_pending(), [*check]);
            assert_eq!(
                **item,
                (
                    SummaryFinding {
                        kind: EvidenceKind::Historical,
                        index: 0,
                        status
                    },
                    check.finding()
                )
            );
        }
        let (r, finding) = &mut row.requirements[index];
        assert_eq!(
            (r.kind.clone(), r.index, r.status, *finding),
            (EvidenceKind::Cfg, index, status, check.finding())
        );
        // Consistency between two writable audit projections is not proof.
        r.status = if status.is_proven() {
            ObligationStatus::Unknown
        } else {
            ObligationStatus::Proven
        };
        row.summary.faults.requirements[index].status = r.status;
        assert_eq!(
            row.summary.validate_structure(&unit, id, p.config()),
            Err(SummaryValidationError::Evidence)
        );
        assert!(!cache.accepts_summary_audit(&audit));
    }
}

#[test]
fn a_real_range_derivation_is_ordered_and_bound_to_the_query_and_audit() {
    let p = preview(include_str!("../spec/cases/verify/difference-local.nera"));
    assert!(p.is_checked());
    let unit = p.validated_unit().unwrap().resolve().unwrap();
    let cache = RelationReplayCache::new(&unit, p.config()).unwrap();
    let mut audit = SummaryAudit::from_report(p.verification().unwrap());
    assert!(cache.accepts_summary_audit(&audit));
    let row = audit
        .functions
        .iter_mut()
        .find(|r| r.relations.iter().any(|e| e.difference.is_some()))
        .unwrap();
    let relation = row
        .relations
        .iter_mut()
        .find(|r| r.difference.is_some())
        .unwrap();
    assert!(matches!(
        relation.obligation,
        ResourceObligationKind::SliceRangeOrdered { .. }
    ));
    assert!(relation.status.is_proven());
    let q=row.queries.iter_mut().find(|q|q.finding==relation.finding && q.case_ordinal==relation.case_ordinal && matches!(&q.query.witness, QueryWitness::Comparison{difference:Some(d),..} if Some(d)==relation.difference.as_ref())).unwrap();
    assert!(
        q.query.status.is_proven() && cache.accepts_query(q) && cache.accepts_relation(relation)
    );
    let QueryWitness::Comparison {
        difference: Some(d),
        ..
    } = &mut q.query.witness
    else {
        unreachable!()
    };
    assert_eq!(d.stop, DifferenceStop::Complete);
    assert!(d.status.is_proven());
    assert_eq!(d.limits, q.query.limits);
    assert!(replay_difference(&d.premises, d.goal, d.limits, d));
    let mut changed = false;
    for branch in &mut d.branches {
        for (i, step) in branch.derivation.iter_mut().enumerate() {
            match step {
                DifferenceDerivation::Edge { premise, .. } => {
                    assert!(premise.is_none_or(|n| n < d.premises.len()))
                }
                DifferenceDerivation::Compose { first, second, .. } => {
                    assert!(*first < i && *second < i);
                    if !changed {
                        *first = i;
                        changed = true;
                    } // self-reference, unchanged bounds and verdict
                }
            }
        }
    }
    assert!(changed);
    assert!(!replay_difference(&d.premises, d.goal, d.limits, d));
    // Corrupt both copies in the same way, not just their cross-reference.
    relation.difference = Some(d.clone());
    assert!(!cache.accepts_query(q));
    assert!(!cache.accepts_relation(relation));
    assert!(!cache.accepts_summary_audit(&audit));
}
