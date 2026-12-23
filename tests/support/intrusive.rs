use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const LIB: &str = include_str!("../../spec/cases/modules/intrusive/queue.nera");
pub const APP: &str = include_str!("../../spec/cases/modules/intrusive/app.nera");
pub const STEP: &str = include_str!("../../spec/cases/verify/intrusive-step.nera");
pub const DRAIN: &str = include_str!("../../spec/cases/verify/intrusive-drain.nera");
pub const WALK: &str = include_str!("../../spec/cases/verify/intrusive-walk.nera");
pub const CONSUME: &str = include_str!("../../spec/cases/verify/intrusive-consume.nera");

pub fn consume_case(empty: bool) -> String {
    let (decl, rest) = CONSUME.split_once("fn main()->u64 {").unwrap();
    let (_, leaf) = rest.split_once("fn pop(").unwrap();
    let body = if empty {
        "let empty=alloc<Node>(1); let endpoint=&raw mut *empty;
         fold Segment(empty,empty,empty,empty);
         let n=pop(empty,endpoint,endpoint,endpoint); return n;"
    } else {
        "let end=null<Node>(); let node=alloc<Node>(1); let p=&raw mut *node;
         node.value=42; node.prev=end; node.next=end;
         fold Segment(end,end,p,p); fold Segment(node,end,end,p);
         let n=pop(node,end,end,p); return n;"
    };
    format!("{decl}fn main()->u64 {{ {body} }}\nfn pop({leaf}")
}

// Only the concrete CALLER depends on length. Keep the same symbolic walk
// and its entire proof in every case. An empty segment returns its separate
// endpoint owner; the empty predicate does not own the endpoint.
pub fn walk_case(n: usize, needle: u64, limit: u64) -> String {
    use std::fmt::Write;
    let (decl, rest) = WALK.split_once("fn main()->u64 {").unwrap();
    let (_, body) = rest.split_once("fn walk(").unwrap();
    let mut s = format!("{decl}fn main()->u64 {{\n    let end=null<Node>();\n");
    for i in 0..n.max(1) {
        writeln!(
            s,
            "    let mut p{i}=alloc<Node>(1); let a{i}=&raw mut *p{i};"
        )
        .unwrap();
    }
    let addr = |i: usize| {
        if i < n {
            format!("a{i}")
        } else {
            "end".to_string()
        }
    };
    let prev = |i: usize| {
        if i == 0 {
            "end".to_string()
        } else {
            addr(i - 1)
        }
    };
    let last = prev(n);
    let stop = if n == 0 { "a0" } else { "end" };
    for i in 0..n.max(1) {
        writeln!(
            s,
            "    p{i}.value={}; p{i}.prev={}; p{i}.next={};",
            42 + i,
            prev(i),
            addr(i + 1)
        )
        .unwrap();
    }
    let base = format!("Segment({stop},{stop},{last},{last});");
    let step = |i: usize| format!("Segment(p{i},end,{},{last});", prev(i));
    writeln!(s, "    fold {base}").unwrap();
    for i in (0..n).rev() {
        writeln!(s, "    fold {}", step(i)).unwrap();
    }
    writeln!(s,"    let needle={needle}; let limit={limit};\n    p0=walk(p0,{stop},end,{last},needle,limit);").unwrap();
    for i in 0..n {
        writeln!(s, "    unfold {}", step(i)).unwrap();
    }
    writeln!(
        s,
        "    unfold {base}\n    finish {base}\n    let answer=p0.value;"
    )
    .unwrap();
    for i in 0..n.max(1) {
        writeln!(s, "    free(p{i});").unwrap();
    }
    for i in (0..n).rev() {
        writeln!(s, "    finish {}", step(i)).unwrap();
    }
    format!("{s}    return answer;\n}}\nfn walk({body}")
}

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
pub const LIST: &str = include_str!("../../spec/cases/modules/intrusive/list.nera");
pub const MEMBERS: &str = include_str!("../../spec/cases/modules/intrusive/members.nera");

pub fn members(list: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("list", list), ("members", client)]),
        Default::default(),
        "members::main",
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
