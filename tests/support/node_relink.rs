use nera::session::CompilerSession;
use nera::source::{SourceDatabase, SourceInput};
use nera::{SourceFile, ValidatedVirUnit};

pub const LOCAL: &str = include_str!("../../spec/cases/verify/node-relink.nera");
pub const NODES: &str = include_str!("../../spec/cases/modules/relink/nodes.nera");
pub const FORWARD: &str = include_str!("../../spec/cases/modules/relink/forward.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/relink/app.nera");

pub fn session(nodes: &str, app: &str) -> CompilerSession {
    session_with_forward(nodes, FORWARD, app)
}

pub fn session_with_forward(nodes: &str, forward: &str, app: &str) -> CompilerSession {
    let inputs = [("nodes", nodes), ("forward", forward), ("app", app)]
        .into_iter()
        .map(|(name, text)| {
            SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
        })
        .collect();
    CompilerSession::modules(
        SourceDatabase::new(inputs).unwrap(),
        Default::default(),
        "app::main",
    )
    .unwrap()
}

pub fn modules(nodes: &str) -> ValidatedVirUnit {
    let analysis = session(nodes, APP).analyze("app").unwrap();
    let output = analysis.frontend();
    output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()))
        .clone()
}
