//! The replay cache verifies a fresh program. No proposed record is an input
//! to program verification, not even when it contains a complete call world.
use super::*;
use nera::verification::costs::{Work, measure};
use nera::verifier::{
    relation::audit::RelationReplayCache,
    summary::{EvidenceKind, audit::SummaryAudit},
};

#[test]
fn cross_library_findings_calls_and_memory_traces_are_bound_to_the_replayed_program() {
    for (lib, implementation, name, source) in [
        (
            "bump",
            include_str!("../../spec/cases/modules/bump/bump.nera"),
            "app",
            include_str!("../../spec/cases/modules/bump/app.nera"),
        ),
        ("pool", POOL, "app", CLIENT),
        ("buddy", BUDDY, "app", ALLOCATE),
        (
            "relocate",
            include_str!("../../spec/cases/modules/intrusive/relocate.nera"),
            "rehome",
            include_str!("../../spec/cases/modules/intrusive/rehome.nera"),
        ),
        (
            "nursery",
            include_str!("../../spec/cases/modules/intrusive/nursery.nera"),
            "garden",
            include_str!("../../spec/cases/modules/intrusive/garden.nera"),
        ),
        (
            "graph",
            include_str!("../../spec/cases/modules/graph/graph.nera"),
            "app",
            include_str!("../../spec/cases/modules/graph/app.nera"),
        ),
        ("regions", REGIONS, "app", PAGE),
    ] {
        let session = CompilerSession::modules(
            db(&[(lib, implementation), (name, source)]),
            Default::default(),
            format!("{name}::main"),
        )
        .unwrap();
        let preview = session.verify(name).unwrap();
        assert!(preview.is_checked());
        let report = preview.verification().unwrap();
        let unit = preview.validated_unit().unwrap().resolve().unwrap();
        let (mut audit, read) = measure(|| SummaryAudit::from_report(report));
        assert_eq!((read.programs, read.work), (0, Work::default()));
        assert!(audit.memory_checked && audit.trust.entries().is_empty());
        let (cache, recheck) =
            measure(|| RelationReplayCache::new(&unit, preview.config()).unwrap());
        assert_eq!(recheck.programs, 1);
        assert!(cache.accepts_summary_audit(&audit));
        let mut total = 0;
        for row in &audit.functions {
            let f = &report.functions()[&row.function];
            assert!(f.is_verified());
            let cfg = f.cfg();
            assert!(cache.accepts_memory_trace(
                row.function,
                &row.provenance,
                &row.queries,
                &row.relations
            ));
            if let Some((_, prefix)) = row.queries.split_last() {
                assert!(!cache.accepts_memory_trace(
                    row.function,
                    &row.provenance,
                    prefix,
                    &row.relations
                ));
            }
            assert!(
                row.summary
                    .faults
                    .requirements
                    .iter()
                    .eq(row.requirements.iter().map(|(r, _)| r))
            );
            for (requirement, location) in &row.requirements {
                let i = requirement.index;
                let (finding, status) = match requirement.kind {
                    EvidenceKind::Cfg | EvidenceKind::Historical => {
                        let r = if requirement.kind == EvidenceKind::Cfg {
                            &cfg.obligations()[i]
                        } else {
                            &cfg.summary_pending()[i]
                        };
                        (r.finding(), r.obligation().status())
                    }
                    EvidenceKind::Postcondition => {
                        let r = &f.postconditions()[i];
                        (r.finding(), r.check().status)
                    }
                    EvidenceKind::Proof => {
                        let r = &f.proofs()[i];
                        (r.finding(), r.status())
                    }
                };
                assert_eq!((*location, requirement.status), (finding, status));
                assert_eq!(finding.site().function(), row.function);
                if requirement.kind != EvidenceKind::Historical {
                    assert_eq!(status, ObligationStatus::Proven);
                    total += 1;
                }
            }
        }
        assert_eq!(total, preview.counts().unwrap().total(), "{lib}");
        // Keep every status and count; perturb only the last actual public
        // call's selected world. The complete original must still replay.
        let prefix = format!("{lib}::");
        let (row, call) = audit
            .functions
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, row)| {
                row.summary
                    .call_uses
                    .iter()
                    .rposition(|c| {
                        c.symbol.starts_with(&prefix)
                            && c.outcome == CallSummaryOutcome::Applied
                            && !c.observation.worlds.is_empty()
                    })
                    .map(|j| (i, j))
            })
            .unwrap();
        let change = |a: &mut SummaryAudit| {
            let obs = &mut a.functions[row].summary.call_uses[call].observation;
            obs.worlds.last_mut().unwrap().return_evidence ^= 1;
        };
        change(&mut audit);
        assert!(!cache.accepts_summary_audit(&audit));
        change(&mut audit);
        assert!(cache.accepts_summary_audit(&audit));
        audit.version -= 1;
        assert!(!cache.accepts_summary_audit(&audit));
        eprintln!(
            "{lib}: {} functions, {total} checks, {} queries, {} call observations",
            audit.functions.len(),
            audit
                .functions
                .iter()
                .map(|r| r.queries.len())
                .sum::<usize>(),
            audit
                .functions
                .iter()
                .map(|r| r.summary.call_uses.len())
                .sum::<usize>()
        );
    }
}
