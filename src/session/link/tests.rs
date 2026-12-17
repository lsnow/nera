use super::*;
use crate::source::SourceInput;

#[test]
fn replay_detects_inconsistent_live_evidence_before_runtime_admission() {
    let files = [
        (
            "arena",
            include_str!("../../../spec/cases/modules/arena/arena.nera"),
        ),
        (
            "forward",
            include_str!("../../../spec/cases/modules/arena/forward.nera"),
        ),
        (
            "app",
            include_str!("../../../spec/cases/modules/arena/app.nera"),
        ),
    ]
    .map(|(name, text)| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
    });
    let full = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap();
    let session = |path, entry| full.link_subset(std::iter::once(path), entry).unwrap();
    let mut p = session("arena", None).verify_provider("arena").unwrap();
    let mut r = session("forward", None)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let mut a = session("app", Some("app::main"))
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    // Start with the root and progress toward the leaf. Each newly corrupted
    // prerequisite must be detected first, not masked by the downstream error.
    a.corrupt_call_for_link_test();
    assert_eq!(
        full.link_application(&a, &[&r], &[&p]).unwrap_err(),
        LinkError::Replay("app".into())
    );
    r.corrupt_call_for_link_test();
    assert_eq!(
        full.link_application(&a, &[&r], &[&p]).unwrap_err(),
        LinkError::Replay("forward".into())
    );
    p.corrupt_view_for_link_test();
    assert_eq!(
        full.link_application(&a, &[&r], &[&p]).unwrap_err(),
        LinkError::Replay("arena".into())
    );
}
