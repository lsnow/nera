//! Same bodies as the local verifications, now exported without a fake main.
pub const BATCH: &str = "module app; use batch::process; fn main()->u64 { let x=process(5,2,8,9,1); assert x==42; return x; }";
pub const INDEX: &str = "module app; use index::lookup; fn main()->u64 { let x=lookup(2usize,0usize); assert x==42; return x; }";
pub const SHARING: &str =
    "module app; use sharing::read; fn main()->u64 { let x=read(); assert x==42; return x; }";
pub fn batch() -> String {
    format!(
        "module batch;\n{}",
        include_str!("pool-loop.nera")
            .replace("fn main()->u64 { return process(5,2,8,9,1); }", "")
            .replace("fn process(", "pub fn process(")
    )
}
pub fn index(guarded: bool) -> String {
    let src = include_str!("usage-query.nera")
        .replace("fn main()->u64 { return lookup(2usize,0usize); }", "")
        .replace("fn lookup(", "pub fn lookup(");
    let src = if guarded {
        src.replace(
            "let nil=null<Item>();",
            "if query!=0usize { return 0; }\n    let nil=null<Item>();",
        )
    } else {
        src
    };
    format!("module index;\n{src}")
}
pub fn sharing() -> String {
    format!(
        "module sharing;\n{}",
        include_str!("shared-dag.nera").replace("fn main()", "pub fn read()")
    )
}
