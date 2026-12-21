use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const LIB: &str = include_str!("../../spec/cases/modules/pool/pool.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/pool/app.nera");
pub const CASES: [(&str, usize, u64); 4] = [
    ("app::main", 1, 1),
    ("app::lifo", 1, 1),
    ("app::foreign", 2, 21),
    ("app::cold", 1, 1),
];
// Move the initial stamp near saturation without changing take or put.
// The changed constructor still has to prove its exact initial state.
pub fn saturated() -> (String, String) {
    let lib = LIB
        .replace("result.gen0==0;", "result.gen0==18446744073709551614;")
        .replace("p.gen0=0;", "p.gen0=18446744073709551614;");
    let app = format!(
        "{}{}",
        APP.split_once("fn main").unwrap().0,
        "fn main()->u64 {
            let p=create();
            let last=take(&mut *p,42);
            let ok=put(&mut *p,last);
            let next=take(&mut *p,12);
            let old=get(&mut *p,last);
            destroy(p);
            if ok {if last.generation==18446744073709551615 {
                if next.slot==2usize {if old==0 {return 42;}}
            }}
            return 0;
        }"
    );
    (lib, app)
}
pub fn input(name: &str, source: &str) -> SourceInput {
    SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source))
}
pub fn full(lib: &str, app: &str, entry: &str) -> CompilerSession {
    let db = SourceDatabase::new(vec![input("pool", lib), input("app", app)]).unwrap();
    CompilerSession::modules(db, Default::default(), entry).unwrap()
}
