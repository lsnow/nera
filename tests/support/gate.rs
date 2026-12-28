pub const LIB: &str = include_str!("gate.nera");
pub const CLIENT: &str = include_str!("gate-app.nera");
// Change the private layout, both encodings and every concrete carrier.
// The unconstrained scalar receipt now selects the other cleanup arm.
pub fn alternate() -> String {
    LIB.replace("busy:u64", "other:u64, phase:u64")
        .replace("busy", "phase")
        .replace("== 0", "== 8")
        .replace("== 1", "== 3")
        .replace("x.phase=0", "x.other=10; x.phase=8")
        .replace("m.phase=1", "m.phase=3")
        .replace("m.phase=0", "m.phase=8")
        .replace("return 7", "return 99")
        .replace("return 0", "return 1")
        .replace("Active(m) * Claim(result)", "Claim(result) * Active(m)")
}
pub fn split() -> String {
    let (prefix, tail) = CLIENT.split_once("    let w=").unwrap();
    let tail = format!("    let w={}", tail.trim_end_matches("}\n"));
    format!(
        "{prefix}    if r==0 {{\n{tail}    }} else {{\n{}    }}\n}}\n",
        tail.replace("free(x); free(y);", "free(y); free(x);")
    )
}
