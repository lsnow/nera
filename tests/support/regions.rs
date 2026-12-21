use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const REGIONS: &str = include_str!("../../spec/cases/modules/regions/regions.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/regions/app.nera");
pub const SLOTS: &str = include_str!("../../spec/cases/modules/regions/slots.nera");
pub const POOL: &str = include_str!("../../spec/cases/modules/pool/pool.nera");
pub const CASES: [(&str, usize, u64); 3] = [
    ("slots::main", 1, 1),
    ("slots::reuse", 1, 1),
    ("slots::foreign", 2, 21),
];
pub fn input(name: &str, s: &str) -> SourceInput {
    SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), s))
}
pub fn page(lib: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        SourceDatabase::new(vec![input("regions", lib), input("app", client)]).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap()
}
pub fn slots(lib: &str, entry: &str) -> CompilerSession {
    CompilerSession::modules(
        SourceDatabase::new(vec![input("pool", lib), input("slots", SLOTS)]).unwrap(),
        Default::default(),
        entry,
    )
    .unwrap()
}
