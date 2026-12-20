use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const LIB: &str = include_str!("../../spec/cases/modules/bump/bump.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/bump/app.nera");
pub const CASES: [(&str, usize, u64); 3] = [
    ("app::main", 2, 12),
    ("app::retry", 2, 12),
    ("app::cancel", 1, 1),
];
pub fn session(files: &[(&str, &str)], entry: Option<&str>) -> CompilerSession {
    let db = SourceDatabase::new(
        files
            .iter()
            .map(|(n, s)| SourceInput::new(*n, SourceFile::from_text(format!("{n}.nera"), *s)))
            .collect(),
    )
    .unwrap();
    if let Some(e) = entry {
        CompilerSession::modules(db, Default::default(), e).unwrap()
    } else {
        CompilerSession::new(db, Default::default()).unwrap()
    }
}
pub fn full(lib: &str, app: &str, entry: &str) -> CompilerSession {
    session(&[("bump", lib), ("app", app)], Some(entry))
}
