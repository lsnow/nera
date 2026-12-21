use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

pub const GRAPH: &str = include_str!("../../spec/cases/modules/graph/graph.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/graph/app.nera");
pub const HANDLES: &str = include_str!("../../spec/cases/modules/graph/handles.nera");
pub const POOL: &str = include_str!("../../spec/cases/modules/pool/pool.nera");
pub const CASES: [(u64, u64); 4] = [(0, 0), (1, 42), (3, 42), (17, 42)];
pub fn db(files: &[(&str, &str)]) -> SourceDatabase {
    SourceDatabase::new(
        files
            .iter()
            .map(|&(name, text)| {
                SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
            })
            .collect(),
    )
    .unwrap()
}
pub fn app(rounds: u64) -> String {
    APP.replace("walk(3)", &format!("walk({rounds})"))
}
pub fn full(graph: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("graph", graph), ("app", client)]),
        Default::default(),
        "app::main",
    )
    .unwrap()
}
pub fn handles() -> CompilerSession {
    CompilerSession::modules(
        db(&[("pool", POOL), ("handles", HANDLES)]),
        Default::default(),
        "handles::main",
    )
    .unwrap()
}
