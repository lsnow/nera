//! Stage 9.7: actual standalone clients of mutable storage and value protocols.
//! The provider, consumer and executable link never share a source database.
#[path = "stage9_modules/algebra.rs"]
mod algebra;
#[path = "stage9_modules/architecture.rs"]
mod architecture;
#[path = "stage9_modules/authority.rs"]
mod authority;
#[path = "stage9_modules/buckets.rs"]
mod buckets;
#[path = "stage9_modules/composition.rs"]
mod composition;
#[path = "stage9_modules/costs.rs"]
mod costs;
#[path = "stage9_modules/delivery.rs"]
mod delivery;
#[path = "stage9_modules/joint.rs"]
mod joint;
#[path = "stage9_modules/lemma.rs"]
mod lemma;
#[path = "stage9_modules/linear.rs"]
mod linear;
#[path = "stage9_modules/migration.rs"]
mod migration;
#[path = "stage9_modules/models.rs"]
mod models;
#[path = "stage9_modules/owner_sets.rs"]
mod owner_sets;
#[path = "stage9_modules/physical.rs"]
mod physical;
#[path = "stage9_modules/products.rs"]
mod products;
#[path = "stage9_modules/proof.rs"]
mod proof;
#[path = "stage9_modules/protocols.rs"]
mod protocols;
#[path = "stage9_modules/readiness.rs"]
mod readiness;
#[path = "stage9_modules/rejections.rs"]
mod rejections;
#[path = "stage9_modules/restoration.rs"]
mod restoration;
#[path = "stage9_modules/shared.rs"]
mod shared;
#[path = "stage9_modules/source_protocol.rs"]
mod source_protocol;
#[path = "stage9_modules/steps.rs"]
mod steps;
#[path = "stage9_modules/ticket_access.rs"]
mod ticket_access;
#[path = "stage9_modules/transitions.rs"]
mod transitions;
#[path = "stage9_modules/tree.rs"]
mod tree;
use nera::{
    interface_contract::SealedExit,
    session::{CallerError, CompilerSession, LinkError, ReuseKind, VerifiedProvider},
    source::{SourceDatabase, SourceInput},
    verification::DiagnosticCheck,
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};

const BUMP: &str = include_str!("../spec/cases/modules/bump/bump.nera");
const ARENA: &str = include_str!("../spec/cases/modules/bump/app.nera");
const GRAPH: &str = include_str!("../spec/cases/modules/graph/graph.nera");
const WALK: &str = include_str!("../spec/cases/modules/graph/app.nera");
const LIST: &str = include_str!("../spec/cases/modules/intrusive/relocate.nera");
const REHOME: &str = include_str!("../spec/cases/modules/intrusive/rehome.nera");
const POOL: &str = include_str!("../spec/cases/modules/pool/pool.nera");
const CLIENT: &str = include_str!("../spec/cases/modules/pool/app.nera");
const HANDLES: &str = include_str!("../spec/cases/modules/graph/handles.nera");
const SLOTS: &str = include_str!("../spec/cases/modules/regions/slots.nera");
const BUDDY: &str = include_str!("../spec/cases/modules/buddy/buddy.nera");
const ALLOCATE: &str = include_str!("../spec/cases/modules/buddy/app.nera");
const REGIONS: &str = include_str!("../spec/cases/modules/regions/regions.nera");
const PAGE: &str = include_str!("../spec/cases/modules/regions/app.nera");

fn db(files: &[(&str, &str)]) -> SourceDatabase {
    SourceDatabase::new(
        files
            .iter()
            .map(|(n, s)| SourceInput::new(*n, SourceFile::from_text(format!("{n}.nera"), *s)))
            .collect(),
    )
    .unwrap()
}
fn provider(p: &str, src: &str) -> VerifiedProvider {
    let issuer = CompilerSession::new(db(&[(p, src)]), Default::default()).unwrap();
    issuer.verify_provider(p).unwrap()
}
fn caller(name: &str, src: &str, entry: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[(name, src)]),
        Default::default(),
        format!("{name}::{entry}"),
    )
    .unwrap()
}
fn app(src: &str) -> CompilerSession {
    caller("app", src, "main")
}

struct Case<'a> {
    library: (&'a str, &'a str),
    client: (&'a str, &'a str),
    entries: &'a [&'a str],
    functions: usize,
    calls: usize,
    operation: &'a str,
    exit: SealedExit,
}
impl Case<'_> {
    fn check(&self, signed: &VerifiedProvider) {
        let (p, _) = self.library;
        let (name, src) = self.client;
        for entry in self.entries {
            let only = caller(name, src, entry);
            let proof = only.verify_caller(name, &[signed.root()]).unwrap();
            assert_eq!(proof.verified_function_count(), self.functions);
            assert_eq!(proof.calls().len(), self.calls);
            assert_eq!(
                proof.check_reuse(&only, &[signed.root()]),
                Ok(ReuseKind::Exact)
            );
            let imports = &proof.assumptions()[p];
            let mut seen = false;
            for call in proof.calls() {
                let InterfaceDeclarationIdentity::Named {
                    module,
                    name: called,
                } = &call.target
                else {
                    panic!()
                };
                assert_eq!(module.path, [p]);
                assert!(src[call.span.start()..call.span.end()].starts_with(called));
                if called == self.operation {
                    seen = true;
                    assert_eq!(imports.exits[&call.target], self.exit);
                }
            }
            assert!(seen);
            assert!(
                matches!(only.link_application(&proof,&[],&[signed]),Err(LinkError::MissingSource(m)) if m==p)
            );
            let full = CompilerSession::modules(
                db(&[self.library, self.client]),
                Default::default(),
                format!("{name}::{entry}"),
            )
            .unwrap();
            let linked = full.link_application(&proof, &[], &[signed]).unwrap();
            linked.replay(&full).unwrap();
            let preview = linked.preview();
            let report = preview.verification().unwrap();
            assert!(preview.is_checked() && report.trust_report().entries().is_empty());
            let unit = linked.validated_unit();
            let resolved = unit.resolve().unwrap();
            let mut sites = std::collections::BTreeMap::new();
            for f in &unit.as_unit().runtime.functions {
                let body = &report.functions()[&f.id];
                assert!(body.is_verified() && body.cfg().all_obligations_proven());
                let summary = body.summary();
                if f.name.starts_with(&format!("{p}::")) {
                    assert!(summary.audit_complete && summary.state == SummaryState::Closed);
                } else {
                    for call in &summary.call_uses {
                        if !call.symbol.starts_with(&format!("{p}::")) {
                            continue;
                        }
                        // Several guarded worlds can apply at the same instruction.
                        let site = call.observation.finding.unwrap().site();
                        assert_eq!(site.function(), f.id);
                        assert_eq!(*sites.entry(site).or_insert(&call.symbol), &call.symbol);
                        assert_eq!(call.outcome, CallSummaryOutcome::Applied);
                        let callee = unit
                            .as_unit()
                            .runtime
                            .functions
                            .iter()
                            .find(|c| c.name == call.symbol)
                            .unwrap();
                        assert_eq!(
                            call.observation.dependency.as_ref(),
                            Some(&report.functions()[&callee.id].summary().binding)
                        );
                    }
                }
            }
            let mut actual: Vec<_> = sites.values().map(|v| v.as_str()).collect();
            let mut expected: Vec<_> = proof
                .calls()
                .iter()
                .map(|c| {
                    let InterfaceDeclarationIdentity::Named { name, .. } = &c.target else {
                        panic!()
                    };
                    format!("{p}::{name}")
                })
                .collect();
            actual.sort_unstable();
            expected.sort_unstable();
            assert_eq!(actual, expected);
            let run = interpret(resolved.runtime()).unwrap();
            assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
            let cost = proof.verification_cost().unwrap();
            assert_eq!(cost.trust_entries, 0);
            eprintln!(
                "{p}/{name}::{entry}: {} calls, independent {}+{} / {} queries, linked {} checks, {} steps",
                self.calls,
                cost.cfg.total(),
                cost.post.total(),
                cost.cfg_queries.total(),
                preview.counts().unwrap().total(),
                run.steps()
            );
        }
    }
}

#[test]
fn copied_coordinates_cross_pool_slot_and_handle_clients_without_receiver_authority() {
    let signed = provider("pool", POOL);
    assert_eq!(signed.verified_function_count(), 7);
    for (name, src, entries, calls) in [
        ("app", CLIENT, &["main", "lifo", "foreign", "cold"][..], 35),
        ("slots", SLOTS, &["main", "reuse", "foreign"][..], 29),
        ("handles", HANDLES, &["main"][..], 11),
    ] {
        Case {
            library: ("pool", POOL),
            client: (name, src),
            entries,
            functions: entries.len(),
            calls,
            operation: "take",
            exit: SealedExit::InitializedResult,
        }
        .check(&signed);
    }
}
#[test]
fn allocator_clients_check_views_and_return_the_receiver_through_real_helpers() {
    let signed = provider("buddy", BUDDY);
    Case {
        library: ("buddy", BUDDY),
        client: ("app", ALLOCATE),
        entries: &["main", "reverse", "reuse", "limits", "foreign"],
        functions: 7,
        calls: 43,
        operation: "view",
        exit: SealedExit::InputView,
    }
    .check(&signed);
}
#[test]
fn the_local_page_satisfies_every_public_input_and_is_rechecked_at_link() {
    let signed = provider("regions", REGIONS);
    Case {
        library: ("regions", REGIONS),
        client: ("app", PAGE),
        entries: &["main"],
        functions: 1,
        calls: 5,
        operation: "scatter",
        exit: SealedExit::InitializedInput,
    }
    .check(&signed);
}
