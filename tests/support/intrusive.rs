use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const LIB: &str = include_str!("../../spec/cases/modules/intrusive/queue.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/intrusive/app.nera");
pub const STEP: &str = include_str!("../../spec/cases/verify/intrusive-step.nera");
pub const TRANSFER: &str = include_str!("../../spec/cases/verify/intrusive-transfer.nera");
// Position, detached payload, then the actual release order (allocation IDs).
pub const CASES: [(u64, u64, u64); 5] = [
    (0, 17, 25431),
    (1, 17, 25431),
    (2, 42, 35421),
    (3, 23, 45321),
    (u64::MAX, 23, 45321),
];
pub fn db(files: &[(&str, &str)]) -> SourceDatabase {
    SourceDatabase::new(
        files
            .iter()
            .map(|&(name, s)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), s))
            })
            .collect(),
    )
    .unwrap()
}
pub fn client(which: u64) -> String {
    APP.replace("remove(2)", &format!("remove({which})"))
}
pub fn full(lib: &str, app: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("queue", lib), ("app", app)]),
        Default::default(),
        "app::main",
    )
    .unwrap()
}
