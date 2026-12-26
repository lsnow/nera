//! The unmodified audit sources and a real direct client for each operation.
use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

#[derive(Clone, Copy)]
pub struct Sample {
    pub library: &'static str,
    pub operation: &'static str,
    pub source: &'static str,
    pub order: u64,
}

pub const ROTATION: Sample = Sample {
    library: "rotation",
    operation: "rotate",
    source: include_str!("rotation.nera"),
    order: 3412,
};
pub const BUCKETS: Sample = Sample {
    library: "buckets",
    operation: "migrate",
    source: include_str!("buckets.nera"),
    order: 1324,
};
pub const EVICTION: Sample = Sample {
    library: "eviction",
    operation: "evict",
    source: include_str!("eviction.nera"),
    order: 321,
};
pub const DIAMOND: Sample = Sample {
    library: "diamond",
    operation: "release",
    source: include_str!("diamond.nera"),
    order: 2341,
};
pub const REUSE: Sample = Sample {
    library: "reuse",
    operation: "repeat",
    source: include_str!("reuse.nera"),
    order: 123,
};
pub const SAMPLES: [Sample; 5] = [ROTATION, BUCKETS, EVICTION, DIAMOND, REUSE];

impl Sample {
    pub fn client(self, argument: &str) -> String {
        let Self {
            library, operation, ..
        } = self;
        format!(
            "module app;\nuse {library}::{operation};\nfn main()->u64 {{ let value={operation}({argument}); return value; }}\n"
        )
    }

    pub fn full(self, implementation: &str, argument: &str) -> CompilerSession {
        let files = [
            (self.library, implementation),
            ("app", &self.client(argument)),
        ];
        let db = SourceDatabase::new(
            files
                .into_iter()
                .map(|(name, text)| {
                    SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), text))
                })
                .collect(),
        )
        .unwrap();
        CompilerSession::modules(db, Default::default(), "app::main").unwrap()
    }
}
