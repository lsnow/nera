//! 8.5.1: controls for future independent verification. Every successful
//! verification here still reads the complete implementation.
use super::fixture::{self, APP, FORWARD, LIBRARY};
use nera::session::CompilerSession;
use nera::source::{SourceDatabase, SourceInput};
use nera::verifier::summary::{CallSummaryOutcome, SummaryState, SummaryValidationError};
use nera::*;

#[test]
fn source_only_client_needs_the_provider_and_the_forwarder() {
    for missing in ["arena", "forward"] {
        let inputs = [("arena", LIBRARY), ("forward", FORWARD), ("app", APP)]
            .into_iter()
            .filter(|(name, _)| *name != missing)
            .map(|(name, text)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
            })
            .collect();
        let session = CompilerSession::modules(
            SourceDatabase::new(inputs).unwrap(),
            Default::default(),
            "app::main",
        )
        .unwrap();
        let analysis = session.analyze("app").unwrap();
        let output = analysis.frontend();
        assert!(output.vir().is_none());
        assert!(
            output
                .issues()
                .iter()
                .any(|i| i.diagnostic().message()
                    == "missing module dependency in explicit source set"),
            "{missing}: {:?}",
            output.issues()
        );
        let preview = session.verify("app").unwrap();
        assert!(preview.verification().is_none());
        assert!(preview.checked_evidence_identity(&analysis).is_none());
    }
}

// Change only the implementation of make: initialize the embedded array
// directly instead of allocating and freeing a temporary backing buffer.
pub(super) fn direct_initialization() -> String {
    super::arena_matrix::direct_initialization(LIBRARY, 6)
}

#[test]
fn private_change_requires_new_evidence_even_for_unchanged_client_code() {
    let direct = direct_initialization();
    // A layout-only change propagates through both return-borrow ABIs even
    // though neither client can name the private array field.
    let reordered = LIBRARY.replace(
        "cursor:usize, slots:[u64;6],",
        "slots:[u64;6], cursor:usize,",
    );
    let build = |library: &str, expected_offset| {
        let session = fixture::session(library, FORWARD, APP);
        let analysis = session.analyze("app").unwrap();
        let preview = session.verify("app").unwrap();
        assert!(preview.checked_evidence_identity(&analysis).is_some());
        assert_eq!(
            analysis.interface_artifact(),
            Err(InterfaceArtifactError::Inconsistent(
                "explicit interface contracts are not part of artifact v1"
            ))
        );
        let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
        assert_eq!(
            interpret(resolved.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(49)]
        );
        let report = preview.verification().unwrap();
        assert!(report.trust_report().entries().is_empty());
        for path in ["arena", "forward"] {
            use interface_contract::EffectTarget::{Fresh, Parameter};
            let effects = preview.observed_module_effects(&analysis, path).unwrap();
            assert_eq!(effects.len(), 4);
            for (id, actual) in effects {
                let InterfaceDeclarationIdentity::Named { name, .. } = id else {
                    panic!()
                };
                let (reads, writes, frees) = match name.as_str() {
                    "make" | "create" => (vec![], vec![Fresh], vec![]),
                    "reserve" | "allocate" => (vec![Parameter(0)], vec![Parameter(0)], vec![]),
                    "reset" | "clear" => (vec![], vec![Parameter(0)], vec![]),
                    "destroy" | "release" => (vec![], vec![], vec![Parameter(0)]),
                    _ => panic!("{name}"),
                };
                assert!(actual.may_read.into_iter().eq(reads));
                assert!(actual.may_write.into_iter().eq(writes));
                assert!(actual.may_free.into_iter().eq(frees));
            }
        }
        for (caller, target) in [
            ("app::client", "forward::allocate"),
            ("forward::allocate", "arena::reserve"),
        ] {
            let function = |name| {
                resolved
                    .runtime()
                    .functions
                    .iter()
                    .find(|f| f.name == name)
                    .unwrap()
                    .id
            };
            let body = report.functions()[&function(caller)].summary();
            let dependency = report.functions()[&function(target)].summary();
            assert_eq!(dependency.state, SummaryState::Closed);
            let call = body.call_uses.iter().find(|c| c.symbol == target).unwrap();
            assert_eq!(call.outcome, CallSummaryOutcome::Applied);
            assert_eq!(
                call.observation.dependency.as_ref(),
                Some(&dependency.binding)
            );
            let abi = &resolved
                .runtime()
                .abis
                .function(function(target))
                .unwrap()
                .signature;
            let relation = abi.borrow_result().unwrap();
            assert_eq!(relation.parameter, 0);
            assert_eq!(relation.access, BorrowAccess::Mutable);
            let BorrowProjection::ArraySlice {
                offset_bytes,
                length,
                stride_bytes,
                ..
            } = relation.projection
            else {
                panic!("{target}: {relation:?}")
            };
            assert_eq!(
                (offset_bytes, length, stride_bytes),
                (expected_offset, 6, 8)
            );
        }
        (analysis, preview)
    };
    let (original, first) = build(LIBRARY, 8);
    let entry = original.frontend().vir().unwrap().as_unit().runtime.entry;
    let old_client = first.verification().unwrap().functions()[&entry].summary();
    for (library, offset) in [(&direct, 8), (&reordered, 0)] {
        let (changed, second) = build(library, offset);
        assert_ne!(
            original.implementation_identity(),
            changed.implementation_identity()
        );
        for path in ["arena", "forward"] {
            assert_eq!(
                original.public_module_summary(path).unwrap(),
                changed.public_module_summary(path).unwrap()
            );
            assert_eq!(
                first.observed_module_effects(&original, path).unwrap(),
                second.observed_module_effects(&changed, path).unwrap()
            );
            assert!(first.observed_module_effects(&changed, path).is_err());
        }
        assert!(first.checked_evidence_identity(&changed).is_none());
        assert!(second.checked_evidence_identity(&original).is_none());
        let resolved = changed.frontend().vir().unwrap().resolve().unwrap();
        assert_eq!(resolved.runtime().entry, entry);
        assert_eq!(
            old_client.validate_structure(&resolved, entry, first.config()),
            Err(SummaryValidationError::Binding)
        );
    }
}

#[test]
fn checked_upper_bound_does_not_promise_a_successful_reservation() {
    // Keep the declaration and failure path, including fold Ready(p). A
    // length of zero meets len(result) <= count even when space is available.
    let mut library = LIBRARY.to_owned();
    let start = library.find("    let start=p.cursor;").unwrap();
    let end = library.find("    let empty=").unwrap();
    library.replace_range(start..end, "");
    let session = fixture::session(&library, FORWARD, APP);
    let analysis = session.analyze("app").unwrap();
    let original = fixture::session(LIBRARY, FORWARD, APP)
        .analyze("app")
        .unwrap();
    let shape = analysis.public_module_summary("arena").unwrap();
    assert_eq!(shape, original.public_module_summary("arena").unwrap());
    let preview = session.verify("app").unwrap();
    assert!(preview.checked_evidence_identity(&analysis).is_some());
    let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(0)]
    );
}

#[test]
fn successful_execution_cannot_authorize_a_false_private_postcondition() {
    // Setting the cursor to one still satisfies Ready, but not reset's
    // stronger implementation-side promise. The main client never reads it.
    let library = LIBRARY.replace(
        "p.cursor=0usize;\n    fold Ready(p);",
        "p.cursor=1usize;\n    fold Ready(p);",
    );
    assert_ne!(library, LIBRARY);
    let session = fixture::session(&library, FORWARD, APP);
    let analysis = session.analyze("app").unwrap();
    let resolved = analysis.frontend().vir().unwrap().resolve().unwrap();
    assert_eq!(
        interpret(resolved.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(49)]
    );
    let preview = session.verify("app").unwrap();
    assert!(preview.checked_evidence_identity(&analysis).is_none());
    assert!(analysis.public_module_summary("arena").is_ok());
    assert!(preview.observed_module_effects(&analysis, "arena").is_err());
    let report = preview.verification().unwrap();
    assert!(!report.is_memory_checked_core0());
    let reset = resolved
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "arena::reset")
        .unwrap();
    let failed = &report.functions()[&reset.id];
    assert_ne!(failed.summary().state, SummaryState::Closed);
    assert!(
        failed
            .postconditions()
            .iter()
            .any(|p| p.check().status == ObligationStatus::Refuted)
    );
}
