//! One production entry per stage-9 family. No timing or machine-specific
//! threshold contributes to verification. For timings run this test alone.
use super::*;
use nera::session::{Incompatibility, ReuseError};
use nera::verification::costs::{Measurement, SourceCost, Work, measure};
use std::fmt::Write;

const BUMP: &str = include_str!("../../spec/cases/modules/bump/bump.nera");
const ARENA: &str = include_str!("../../spec/cases/modules/bump/app.nera");
const GRAPH: &str = include_str!("../../spec/cases/modules/graph/graph.nera");
const WALK: &str = include_str!("../../spec/cases/modules/graph/app.nera");
const LIST: &str = include_str!("../../spec/cases/modules/intrusive/relocate.nera");
const REHOME: &str = include_str!("../../spec/cases/modules/intrusive/rehome.nera");

fn report(lib: &str, phase: &str, programs: u64, sample: Measurement) {
    assert_eq!(sample.programs, programs, "{lib}/{phase}");
    assert!(!sample.truncated && sample.difference_elapsed <= sample.elapsed);
    let work = sample.work;
    if programs == 0 {
        assert_eq!(work, Work::default());
    }
    if work.difference_queries == 0 {
        assert!(sample.difference_elapsed.is_zero());
    }
    eprintln!(
        "work {lib} {phase} {} {} {} {} {} {}",
        work.cfg_attempts,
        work.journal_queries,
        work.difference_queries,
        work.difference_steps,
        sample.difference_elapsed.as_nanos(),
        sample.elapsed.as_nanos()
    );
}

#[test]
fn six_public_protocols_reuse_only_the_assumptions_after_a_private_edit() {
    let mut baseline = String::from(
        "library layer statements requires ensures frames memory actions invariants public(req ens pred frame)\n",
    );
    for (lib, implementation, name, source, edit, answer) in [
        (
            "bump",
            BUMP,
            "app",
            ARENA,
            BUMP.replace("p.slots=[0;4]", "p.slots=[1;4]"),
            49,
        ),
        (
            "pool",
            POOL,
            "app",
            CLIENT,
            POOL.replace("p.anchor=0;", "p.anchor=1;"),
            42,
        ),
        (
            "buddy",
            BUDDY,
            "app",
            ALLOCATE,
            BUDDY.replace("p.anchor=0;", "p.anchor=1;"),
            42,
        ),
        (
            "relocate",
            LIST,
            "rehome",
            REHOME,
            LIST.replace("first.key=11;", "first.key=12;"),
            42,
        ),
        (
            "graph",
            GRAPH,
            "app",
            WALK,
            GRAPH
                .replace("a.value=10;", "a.value=11;")
                .replace("b.value=12;", "b.value=11;"),
            42,
        ),
        (
            "regions",
            REGIONS,
            "app",
            PAGE,
            REGIONS.replacen("left[0]=12;", "left[0]=13;", 1).replacen(
                "right[0]=30;",
                "right[0]=29;",
                1,
            ),
            42,
        ),
    ] {
        assert_ne!(implementation, edit);
        let full = |s: &str| {
            CompilerSession::modules(
                db(&[(lib, s), (name, source)]),
                Default::default(),
                format!("{name}::main"),
            )
            .unwrap()
        };
        let session = full(implementation);
        let issuer =
            CompilerSession::new(db(&[(lib, implementation)]), Default::default()).unwrap();
        let only = caller(name, source, "main");
        let (signed, m) = measure(|| issuer.verify_provider(lib).unwrap());
        report(lib, "issue", 1, m);
        let (proof, m) = measure(|| only.verify_caller(name, &[signed.root()]).unwrap());
        report(lib, "caller", 1, m);
        let (preview, m) = measure(|| session.verify(name).unwrap());
        report(lib, "closed", 1, m);
        assert!(preview.is_checked());
        let analysis = session.analyze(name).unwrap();
        let costs = analysis.source_costs().unwrap();
        let client = costs[name];
        assert_eq!(
            SourceCost::parse(&SourceFile::from_text("client.nera", source), true),
            Some(client)
        );
        assert_eq!(
            (
                client.actions,
                client.predicates,
                client.witnesses,
                client.lifetimes,
                client.helpers
            ),
            (0, 0, 0, 0, 0)
        );
        let layers = preview.verification_costs().unwrap();
        assert_eq!(layers.len(), 2);
        assert!(!layers.contains_key(&None));
        assert_eq!(
            layers.values().map(|l| l.retained.total()).sum::<usize>(),
            preview.counts().unwrap().total()
        );
        let provider_cost = signed.verification_cost();
        let application_cost = proof.verification_cost().unwrap();
        assert_eq!(
            provider_cost.trust_entries + application_cost.trust_entries,
            0
        );
        let contracts = signed.root().summary().contracts();
        let mut public = [0usize; 4];
        for c in contracts.functions.values() {
            public[0] += c.requires.len();
            public[1] += c.ensures.len();
            public[2] += c.predicates.len();
            public[3] += usize::from(c.reads.is_some()) + usize::from(c.writes.is_some());
            assert!(c.entry_trust.is_empty());
        }
        // Compare integer numerators and denominators, not rounded percentages.
        // Match a layer by its actual function-entry source, never by map order.
        let unit = preview.validated_unit().unwrap().as_unit();
        for path in [lib, name] {
            let prefix = format!("{path}::");
            let mut sources = unit
                .runtime
                .functions
                .iter()
                .filter(|f| f.name.starts_with(&prefix))
                .map(|f| {
                    unit.source_map
                        .source_span(VirLocation::FunctionEntry { function: f.id })
                        .unwrap()
                        .source
                });
            let id = sources.next().unwrap();
            assert!(sources.all(|other| other == id));
            let typed = layers[&Some(id)].typed;
            let memory =
                typed.predicate_inputs + typed.predicate_outputs + typed.assertion_contracts;
            let s = costs[path];
            assert_eq!(
                memory + typed.pure_requires + typed.pure_ensures,
                s.contracts()
            );
            let [req, ens, pred, frame] = if path == lib { public } else { [0; 4] };
            writeln!(
                baseline,
                "{lib} {path} {} {} {} {} {memory} {} {} {req} {ens} {pred} {frame}",
                s.statements, s.requires, s.ensures, s.frames, s.actions, s.invariants
            )
            .unwrap();
        }
        eprintln!("source {lib} {costs:?}");
        eprintln!("public {lib} {public:?} calls {}", proof.calls().len());
        eprintln!("retained {lib} {provider_cost:?} {application_cost:?} {layers:?}");
        let next = CompilerSession::new(db(&[(lib, &edit)]), Default::default()).unwrap();
        let (replacement, m) = measure(|| next.verify_provider(lib).unwrap());
        report(lib, "reissue", 1, m);
        assert_eq!(
            replacement.verified_function_count(),
            signed.verified_function_count()
        );
        assert!(!signed.matches_session(&next, lib));
        let (reuse, m) = measure(|| proof.check_reuse(&only, &[replacement.root()]).unwrap());
        assert_eq!(reuse, ReuseKind::Exact);
        report(lib, "reuse", 0, m);
        let changed = caller(name, &format!("{source}\n"), "main");
        assert_eq!(
            proof.check_reuse(&changed, &[replacement.root()]),
            Err(ReuseError::CallerInput)
        );
        let updated = full(&edit);
        assert!(
            matches!(updated.link_application(&proof,&[],&[&signed]),Err(LinkError::Input(path)) if path==lib)
        );
        let (link, m) = measure(|| {
            updated
                .link_application(&proof, &[], &[&replacement])
                .unwrap()
        });
        report(lib, "link", 3, m);
        let (_, m) = measure(|| link.replay(&updated).unwrap());
        report(lib, "replay", 3, m);
        assert_eq!(
            interpret(link.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(answer)]
        );
    }
    assert_eq!(baseline, include_str!("density.txt"));
}

#[test]
fn nominal_layout_and_stronger_requires_are_not_private_edits() {
    let issuer = provider("regions", REGIONS);
    let only = app(PAGE);
    let proof = only.verify_caller("app", &[issuer.root()]).unwrap();
    for (edit, expected) in [
        (
            REGIONS.replace("tag:u64, data:[u64;24]", "data:[u64;24], tag:u64"),
            Incompatibility::Declaration,
        ),
        (
            REGIONS.replace("requires b<=c;", "requires b<c;"),
            Incompatibility::Requires,
        ),
    ] {
        let replacement = provider("regions", &edit);
        let (error, m) = measure(|| proof.check_reuse(&only, &[replacement.root()]).unwrap_err());
        report("regions", "incompatible", 0, m);
        assert!(
            matches!(error,ReuseError::Incompatible{ref module,reason,..} if module=="regions" && reason==expected),
            "{error:?}"
        );
        let session = CompilerSession::modules(
            db(&[("regions", &edit), ("app", PAGE)]),
            Default::default(),
            "app::main",
        )
        .unwrap();
        assert!(
            matches!(session.link_application(&proof,&[],&[&replacement]),Err(LinkError::Import{error:e,..}) if e==error)
        );
        if expected == Incompatibility::Requires {
            let err = only
                .verify_caller("app", &[replacement.root()])
                .unwrap_err();
            assert!(
                matches!(err, CallerError::Unproved(ds) if ds.iter().any(|d| d.source_span().start()==PAGE.find("windows(").unwrap() && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),ResourceObligationKind::CheckTrue{..}))))
            );
        } else {
            only.verify_caller("app", &[replacement.root()]).unwrap();
        }
    }
}
