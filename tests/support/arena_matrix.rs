//! Shared 8.5.8 source/proof matrix. Only the last phase sees all sources.
use super::fixture;
use nera::{
    SourceFile, VirRuntimeValue, interpret,
    session::{CompilerSession, LinkStep, LinkedApplication, ReuseKind},
    source::{SourceDatabase, SourceInput},
    verifier::summary::SummaryState,
};
use std::time::Instant;

pub fn direct_initialization(library: &str, capacity: usize) -> String {
    let mut direct = library.to_owned();
    let start = library.find("    let backing=").unwrap();
    let end = library.find("    fold Ready(p);").unwrap();
    direct.replace_range(start..end, &format!("    p.slots=[0;{capacity}];\n"));
    direct
}

fn single(name: &str, source: &str, entry: Option<&str>) -> CompilerSession {
    let input = SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source));
    let db = SourceDatabase::new(vec![input]).unwrap();
    match entry {
        Some(entry) => CompilerSession::modules(db, Default::default(), entry),
        None => CompilerSession::new(db, Default::default()),
    }
    .unwrap()
}

fn timed<T>(label: &str, f: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let result = f();
    eprintln!("8.5.8 {label} us={}", start.elapsed().as_micros());
    result
}

pub fn run(mut accept: impl FnMut(&CompilerSession, &LinkedApplication<'_>, usize)) {
    let mut cases = 0;
    for capacity in [6, 8] {
        let (library, forward, app) = fixture::instance(capacity);
        let direct = direct_initialization(&library, capacity);
        let providers = [("A", &library, 2), ("B", &direct, 1)].map(|(id, source, allocations)| {
            let session = single("arena", source, None);
            let p = timed(&format!("provider {capacity} {id}"), || {
                session.verify_provider("arena").unwrap()
            });
            assert_eq!(p.verified_function_count(), 4);
            (id, source, allocations, p)
        });
        let base = &providers[0].3;
        let alternative = &providers[1].3;
        assert_eq!(base.root(), alternative.root());
        assert!(!base.issued(alternative.root()));
        let middle = single("forward", &forward, None);
        let relay = timed(&format!("relay {capacity}"), || {
            middle.verify_caller("forward", &[base.root()]).unwrap()
        });
        assert_eq!(
            (relay.verified_function_count(), relay.calls().len()),
            (4, 4)
        );
        let view = relay.relay().unwrap();
        for entry in fixture::ENTRIES {
            let main = single("app", &app, Some(entry));
            let proof = timed(&format!("app {capacity} {entry}"), || {
                main.verify_caller("app", &[base.root(), view]).unwrap()
            });
            assert_eq!(
                (proof.verified_function_count(), proof.calls().len()),
                (7, 18)
            );
            for (id, source, allocations, p) in &providers {
                let key = format!("{capacity} {id} {entry}");
                let full = if entry == "app::main" {
                    fixture::session(source, &forward, &app)
                } else {
                    fixture::session_entry(source, &forward, &app, entry)
                };
                let linked = timed(&format!("link {key}"), || {
                    full.link_application(&proof, &[&relay], &[p]).unwrap()
                });
                assert!(matches!(
                    linked.steps(),
                    [
                        LinkStep::Provider { .. },
                        LinkStep::Caller {
                            reuse: ReuseKind::Exact,
                            ..
                        },
                        LinkStep::Caller {
                            reuse: ReuseKind::Exact,
                            ..
                        }
                    ]
                ));
                let preview = linked.preview();
                assert!(preview.is_checked() && preview.matches_session(&full, "app"));
                let report = preview.verification().unwrap();
                assert!(report.trust_report().entries().is_empty());
                assert_eq!(report.functions().len(), 15);
                let mut cfg = 0;
                let mut post = 0;
                for f in report.functions().values() {
                    assert_eq!(f.summary().state, SummaryState::Closed);
                    assert!(f.summary().audit_complete);
                    cfg += f.cfg().obligations().len();
                    post += f.postconditions().len();
                }
                eprintln!("8.5.8 checked {key} cfg={cfg} post={post}");
                let resolved = linked.validated_unit().resolve().unwrap();
                let result = timed(&format!("interpret {key}"), || {
                    interpret(resolved.runtime()).unwrap()
                });
                assert_eq!(result.values(), [VirRuntimeValue::U64(49)], "{key}");
                timed(&format!("accept {key}"), || {
                    accept(&full, &linked, *allocations)
                });
                cases += 1;
            }
        }
    }
    assert_eq!(cases, 20);
}
