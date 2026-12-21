use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const LIB: &str = include_str!("../../spec/cases/modules/buddy/buddy.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/buddy/app.nera");
pub const CASES: [(&str, usize, u64); 5] = [
    ("app::main", 1, 1),
    ("app::reverse", 1, 1),
    ("app::reuse", 1, 1),
    ("app::limits", 1, 1),
    ("app::foreign", 2, 21),
];
pub fn saturated() -> (String, String) {
    let lib = LIB
        .replace("p.left=0;", "p.left=18446744073709551614;")
        .replace("result.left==0;", "result.left==18446744073709551614;");
    let imports = APP.split_once("// End").unwrap().0;
    let client=format!("{imports}fn main()->u64 {{
        let p=create();let last=allocate(&mut *p,4usize);
        let ok=deallocate(&mut *p,last);let child=allocate(&mut *p,2usize);
        let root=allocate(&mut *p,3usize);destroy(p);
        if ok {{if last.stamp==18446744073709551615 {{if child.kind==0usize {{if root.kind==0usize {{return 42;}}}}}}}}
        return 0;}}");
    (lib, client)
}
pub fn input(name: &str, source: &str) -> SourceInput {
    SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source))
}
pub fn full(lib: &str, app: &str, entry: &str) -> CompilerSession {
    let db = SourceDatabase::new(vec![input("buddy", lib), input("app", app)]).unwrap();
    CompilerSession::modules(db, Default::default(), entry).unwrap()
}
