use nera::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};
pub const RELOCATE_EXPLICIT: &str = include_str!("relocate-explicit.nera");
pub const RELOCATE: &str = include_str!("../../spec/cases/modules/intrusive/relocate.nera");
pub const REHOME: &str = include_str!("rehome-explicit.nera");
pub const REHOME_MATCH: &str = include_str!("../../spec/cases/modules/intrusive/rehome.nera");
pub fn rehome(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("relocate", provider), ("rehome", client)]),
        Default::default(),
        "rehome::main",
    )
    .unwrap()
}
pub fn same_match() -> String {
    REHOME_MATCH
        .replace("insert(right,item)", "insert(rest,item)")
        .replace("take(rest,42)", "take(right,42)")
}
// Move the unopened answer twice before observing it, then twice more
// only on the hit arm. Keep the ordinary post-unpack move as a control.
pub fn forwarded_result(app: &str) -> String {
    app.replacen("let answer=take(left,", "let original=take(left,", 1)
        .replacen(
            "let addr=",
            "let mid=original; let answer=mid; let addr=",
            1,
        )
        .replacen(
            "let rest=detach_owner(answer,h);",
            "let carried=answer; let sealed=carried; let rest=detach_owner(sealed,h);",
            1,
        )
        .replacen("let item=answer;", "let item=sealed;", 1)
}

pub fn forwarded_choices() -> String {
    forwarded_result(REHOME)
        .replace("let h=&raw mut *left;", "let extra=empty(); let key=destroy(extra,null<List>(),null<List>()); let h=&raw mut *left;")
        .replace("take(left,42)", "take(left,key)")
}

pub fn rehome_same() -> String {
    REHOME
        .replace("insert(right,item)", "insert(rest,item)")
        .replace("*rest;", "*right;")
        .replace("take(rest,42)", "take(right,42)")
}
pub fn rehome_back() -> String {
    REHOME.replace("let done=destroy(previous,null<List>(),null<List>());","let kept=previous;")
    .replace("return 1;","let extra=destroy(kept,null<List>(),null<List>()); return 1;")
    .replace("free(again);","let returned=insert(kept,again);")
    .replace("let value=destroy(final,","let destination=destroy(final,null<List>(),null<List>());\n                let value=destroy(returned,")
}
// Compose two existing, independently checked operations over the same
// private predicate. No alternate traversal body just for edited chains.
pub fn relocate_with_walk() -> String {
    let (_, reader) = DOUBLE.split_once("pub fn walk").unwrap();
    let (body, _) = reader.split_once("pub fn destroy").unwrap();
    format!("{RELOCATE}\npub fn walk{body}")
}

// Two physical endpoints bound the logical members. Add a third member
// between the first and last without changing any operation under test.
pub const ACCEPTANCE: &str = include_str!("intrusive-acceptance.nera");
pub fn acceptance_library() -> String {
    relocate_with_walk()
        .replace(
            "let a=&raw mut *first;",
            "let middle=alloc<List>(1);\n    let m=&raw mut *middle;\n    let a=&raw mut *first;",
        )
        .replace(
            "first.next=b;",
            "first.next=m;\n    middle.key=22; middle.prev=a; middle.next=b;",
        )
        .replace("second.prev=a;", "second.prev=m;")
        .replace(
            "fold Chain(second,nil,a);",
            "fold Chain(second,nil,m);\n    fold Chain(middle,nil,a);",
        )
}

pub fn rehome_walk(client: &str, limit: u64) -> String {
    let walk = |owner| format!("walk({owner},null<List>(),null<List>(),{limit})");
    let mut app = client
        .replace(
            "use relocate::take;",
            "use relocate::take;\nuse relocate::walk;",
        )
        .replace(
            "let left=create();",
            &format!(
                "let third=empty();\n    let initial=create();\n    let left={};",
                walk("initial")
            ),
        )
        .replace(
            "let changed=insert(right,item);",
            &format!(
                "let joined=insert(right,item);\n        let changed={};",
                walk("joined")
            ),
        )
        .replace(
            "let previous=take(rest,42);",
            "let probe_result=take(rest,42);",
        )
        .replace("*previous;", "*probe_result;")
        .replace(
            "if probe==old {",
            &format!(
                "if probe==old {{\n            let previous={};",
                walk("probe_result")
            ),
        )
        .replace(
            "detach_owner(previous,old)",
            "detach_owner(probe_result,old)",
        )
        .replace("free(previous);", "free(probe_result);");
    for (i, value) in ["0", "1", "2", "value"].iter().enumerate() {
        let exit = format!("return {value};");
        app = app.replace(
            &exit,
            &format!("let done{i}=destroy(third,null<List>(),null<List>()); {exit}"),
        );
    }
    app
}

pub fn rehome_direct() -> String {
    let (before, _) = REHOME.split_once("let old=").unwrap();
    format!(
        "{before}let clean=destroy(rest,null<List>(),null<List>());
        let value=destroy(changed,null<List>(),null<List>());
        return value;
    }}
}}\n"
    )
}
// Both loads are real reads of the same child. Only one feeds the guard.
// key selects the second internal owner; rank selects the first.
#[allow(dead_code)]
pub fn two_words(field: &str) -> String {
    let mut src = RELOCATE.replace(
        "next:ptr<List>, key:u64,",
        "next:ptr<List>, key:u64, rank:u64,",
    );
    for (node, rank) in [("head", 42), ("tail", 42), ("first", 42), ("second", 11)] {
        src = src.replace(
            &format!("{node}.key="),
            &format!("{node}.rank={rank}; {node}.key="),
        );
    }
    src.replace(
        "if item.key==key {",
        &format!(
            "let k=item.key; let r=item.rank;\n    if {}==key {{",
            match field {
                "key" => "k",
                "rank" => "r",
                _ => panic!(),
            }
        ),
    )
}

// Both comparisons execute before the terminal test. The selected bit
// crosses a block boundary; neither evaluation order nor equality wins.
#[allow(dead_code)]
pub fn two_comparisons(condition: &str, rank_op: &str) -> String {
    two_words("key")
        .replace(
            "let right=item.next;",
            &format!(
                "let by_key=item.key==key; let by_rank=item.rank{rank_op}key; let right=item.next;"
            ),
        )
        .replace(
            "let k=item.key; let r=item.rank;\n    if k==key {",
            &format!("if {condition} {{"),
        )
}

// A second, physically disjoint four-node chain already contains a match.
pub fn matching_destination() -> String {
    let (prefix, factories) = RELOCATE.split_once("pub fn create()").unwrap();
    let (create, rest) = factories.split_once("pub fn empty()").unwrap();
    let (_, operations) = rest.split_once("pub fn take(").unwrap();
    format!("{prefix}pub fn create(){create}pub fn empty(){create}pub fn take({operations}")
}

// Inspect the surviving child's incoming edge only after its ownership
// returns. On a hit, use the address to unpack an already attached root.
pub fn returned_edge(lib: &str) -> String {
    let (prefix, body) = lib.split_once("fn take(").unwrap();
    let (body, rest) = body.split_once("\n}").unwrap();
    let holder = if body.contains("let mut output=root;") {
        "output"
    } else {
        "root"
    };
    let miss = format!("attach_owner({holder},answer);");
    let hit = format!("attach_owner({holder},rest);");
    let packed = format!("attach_owner(answer,{holder});");
    assert!(body.contains(&miss) && body.contains(&hit) && body.contains(&packed));
    let body = body
        .replace(&miss, &format!("let parent=answer.prev; {miss}"))
        .replace(&hit, &format!("let back=rest.prev; {hit}"))
        .replace(
            &packed,
            &format!("{packed} let again=detach_owner(answer,back); attach_owner(answer,again);"),
        );
    format!("{prefix}fn take({body}\n}}{rest}")
}

// Recover the child address from the retained parent's field, not a copy
// saved before recursion. The owner must still come from the result.
pub fn reread_frame(lib: &str) -> String {
    let (prefix, body) = lib.split_once("fn take(").unwrap();
    let (body, rest) = body.split_once("\n}").unwrap();
    let holder = if body.contains("let mut output=root;") {
        "output"
    } else {
        "root"
    };
    assert!(body.contains("addr==middle") && body.contains("detach_owner(answer,middle)"));
    let body = body
        .replace(
            "let addr=&raw mut *answer;",
            &format!("let anchor={holder}.next; let addr=&raw mut *answer;"),
        )
        .replace("addr==middle", "addr==anchor")
        .replace("detach_owner(answer,middle)", "detach_owner(answer,anchor)");
    format!("{prefix}fn take({body}\n}}{rest}")
}

// Obtain the store value through the declared predecessor of the actual
// child. No saved raw address of the parent is available in this version.
pub fn read_predecessor(lib: &str) -> String {
    let (prefix, body) = lib.split_once("fn take(").unwrap();
    let (body, rest) = body.split_once("\n}").unwrap();
    assert!(body.contains("let a=&raw mut *root;") && body.contains("next.prev=a;"));
    let body = body.replace("let a=&raw mut *root;", "").replacen(
        "let right=item.next;",
        "let a=item.prev; let right=item.next;",
        1,
    );
    format!("{prefix}fn take({body}\n}}{rest}")
}

// The comparison is real even on the terminal child. Only a later
// branch, reached on an interior item, may consume its answer.
pub fn early_comparison(lib: &str) -> String {
    assert!(lib.contains("if item.key==key {"));
    lib.replacen(
        "let right=item.next;",
        "let found=item.key==key; let right=item.next;",
        1,
    )
    .replacen("if item.key==key {", "if found {", 1)
}

// The returned owner is selected on five incoming paths. Neither the
// block nor its SSA parameters distinguish a carried root from a miss.
pub fn shared_take(lib: &str) -> String {
    let (start, body) = lib.split_once("    if middle==end").unwrap();
    let (_, rest) = body.split_once("\n}").unwrap();
    format!(
        "{start}    let mut output=root;
    if middle!=end {{
        let item=detach_owner(output,middle);
        let right=item.next;
        if right==end {{
            attach_owner(output,item);
        }} else {{
            if item.key==key {{
                let next=detach_owner(item,right);
                output.next=right; next.prev=a;
                item.prev=end; item.next=end;
                attach_owner(output,next);
                attach_owner(item,output);
                output=item;
            }} else {{
                let answer=take(item,key);
                let addr=&raw mut *answer;
                if addr==middle {{
                    attach_owner(output,answer);
                }} else {{
                    let rest=detach_owner(answer,middle);
                    attach_owner(output,rest);
                    attach_owner(answer,output);
                    output=answer;
                }}
            }}
        }}
    }}
    return output;
}}{rest}"
    )
}

// Prove both transport paths even though the final attach and return
// are syntactically the same. The suffix may be an arbitrary closed word.
pub fn shared_insert(lib: &str) -> String {
    let (start, insert) = lib.split_once("pub fn insert").unwrap();
    let (args, body) = insert.split_once("    if b==nil {").unwrap();
    let (_, rest) = body.split_once("pub fn destroy").unwrap();
    format!(
        "{start}pub fn insert{args}    if b!=nil {{
        let next=detach_owner(root,b);
        item.next=b; next.prev=x;
        attach_owner(item,next);
    }}
    item.prev=a; root.next=x;
    attach_owner(root,item);
    return root;
}}

pub fn destroy{rest}"
    )
}

pub fn singleton_destination() -> String {
    let (before, after) = RELOCATE.split_once("pub fn empty()").unwrap();
    let (_, tail) = after.split_once("pub fn take(").unwrap();
    format!(
        "{before}pub fn empty()->Own<List> {{
    let nil=null<List>();
    let head=alloc<List>(1);
    let h=&raw mut *head;
    head.key=0; head.prev=nil; head.next=nil;
    fold Chain(nil,nil,h);
    fold Chain(head,nil,nil);
    return head;
}}

pub fn take({tail}"
    )
}
pub const SEARCH_EXPLICIT: &str = include_str!("search-explicit.nera");
pub const SEARCH: &str = include_str!("../../spec/cases/modules/intrusive/search.nera");
pub const FOUND: &str = include_str!("found-explicit.nera");
pub const FOUND_MATCH: &str = include_str!("../../spec/cases/modules/intrusive/found.nera");
pub fn search(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("search", provider), ("found", client)]),
        Default::default(),
        "found::main",
    )
    .unwrap()
}
pub fn again(key: u64) -> String {
    let (start, _) = FOUND.split_once("let done=destroy").unwrap();
    format!(
        "{start}let saved=&raw mut *shorter;
        let again=take(shorter,{key});
        let observed=&raw mut *again;
        if observed==saved {{
            let paid=destroy(again,null<List>(),null<List>());
            let other_done=destroy(right,null<List>(),null<List>());
            return 43;
        }} else {{
            let final=detach_owner(again,saved);
            free(again);
            let paid2=destroy(final,null<List>(),null<List>());
            let other_done2=destroy(right,null<List>(),null<List>());
            return 44;
        }}
    }}
}}\n"
    )
}
/// The saved coordinate names the child needed at the tail call.
pub fn inferred_drain(src: &str) -> String {
    src.lines()
        .filter(|s| {
            !s.trim_start().starts_with("attach_owner(")
                && !s.contains("let rest=detach_owner(root,saved);")
        })
        .collect::<Vec<_>>()
        .join("\n")
        .replace("(rest,end,address,last)", "(saved,end,address,last)")
}

pub const DOUBLE_EXPLICIT: &str = include_str!("double-explicit.nera");
pub const DOUBLE: &str = include_str!("../../spec/cases/modules/intrusive/double.nera");
pub const HELD: &str = include_str!("../../spec/cases/modules/intrusive/held.nera");
pub fn garden(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("nursery", provider), ("garden", client)]),
        Default::default(),
        "garden::main",
    )
    .unwrap()
}

pub fn harvest(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("orchard", provider), ("harvest", client)]),
        Default::default(),
        "harvest::main",
    )
    .unwrap()
}

pub fn grove(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("forest", provider), ("grove", client)]),
        Default::default(),
        "grove::main",
    )
    .unwrap()
}

pub fn held(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("double", provider), ("held", client)]),
        Default::default(),
        "held::main",
    )
    .unwrap()
}
pub fn longer_double() -> String {
    DOUBLE
        .replace("Chain", "PrivatePath")
        .replace(
            "value:u64, prev:ptr<List>, next:ptr<List>",
            "next:ptr<List>, value:u64, prev:ptr<List>",
        )
        .replace(
            "let a=",
            "let extra=alloc<List>(1); let d=&raw mut *extra; let a=",
        )
        .replace(
            "middle.next=c;",
            "middle.next=d; extra.value=77; extra.prev=b; extra.next=c;",
        )
        .replace("last.prev=b;", "last.prev=d;")
        .replace(
            "fold PrivatePath(last,nil,b);",
            "fold PrivatePath(last,nil,d); fold PrivatePath(extra,nil,b);",
        )
        .replace("return 42;", "return 43;")
}
pub const STREAM_EXPLICIT: &str = include_str!("stream-explicit.nera");
pub const STREAM: &str = include_str!("../../spec/cases/modules/intrusive/stream.nera");
pub const KEEP: &str = include_str!("../../spec/cases/modules/intrusive/keep.nera");
pub fn keep(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("stream", provider), ("keep", client)]),
        Default::default(),
        "keep::main",
    )
    .unwrap()
}
pub fn longer_stream() -> String {
    // Allocate the added node last but insert it immediately after the head.
    STREAM
        .replace(
            "let b=&raw",
            "let extra=alloc<Chain>(1); let x=&raw mut *extra; let b=&raw",
        )
        .replace(
            "first.next=b;",
            "first.next=x; extra.value=5; extra.next=b;",
        )
        .replace(
            "    fold Segment(first,end);",
            "    fold Segment(extra,end); fold Segment(first,end);",
        )
        .replace("value:u64, next:ptr<Chain>", "next:ptr<Chain>, value:u64")
        .replace("Segment", "Sequence")
        .replace("return 42;", "return 43;")
}
pub const ENCLOSED_EXPLICIT: &str = include_str!("enclosed-explicit.nera");
pub const ENCLOSED: &str = include_str!("../../spec/cases/modules/intrusive/enclosed.nera");
pub const PROBE: &str = include_str!("../../spec/cases/modules/intrusive/probe.nera");
pub fn enclosed(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("enclosed", provider), ("probe", client)]),
        Default::default(),
        "probe::main",
    )
    .unwrap()
}
pub const SPLICE: &str = include_str!("../../spec/cases/modules/intrusive/splice.nera");
pub const EXCHANGE: &str = include_str!("../../spec/cases/modules/intrusive/exchange.nera");
pub fn exchange(provider: &str, client: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("splice", provider), ("exchange", client)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap()
}
pub fn reciprocal() -> String {
    EXCHANGE.replace("let tail=discard(rest);", "").replace(
        "let value=release(second);",
        "let back=insert(rest,second); let value=destroy(back);",
    )
}
pub const CHAIN: &str = include_str!("../../spec/cases/modules/intrusive/chain.nera");
pub const CLIENT: &str = include_str!("../../spec/cases/modules/intrusive/client.nera");
/// Keep an extra, fully linked sentinel before the original head. Both
/// indirect buffers grow, but no new public name or assumption is needed.
pub fn guarded_chain() -> String {
    CHAIN
        .replace("head:Own", "guard:Own<Node>, head:Own")
        .replace("h:ptr<Node>", "g:ptr<Node>,h:ptr<Node>")
        .replace(
            "owns(h);",
            "owns(g); initialized(g,0usize..1usize); g.prev==null<Node>(); g.next==h; owns(h);",
        )
        .replace("h.prev==null<Node>(); h.next", "h.prev==g; h.next")
        .replace(
            "assert h.prev==null<Node>();",
            "assert h.prev==&raw mut *g;",
        )
        .replace("result.head,", "result.guard,result.head,")
        .replace("q.head,", "q.guard,q.head,")
        .replace("let h=alloc", "let g=alloc<Node>(1); let h=alloc")
        .replace(
            "h.prev=null<Node>();",
            "g.value=0; g.prev=null<Node>(); g.next=&raw mut *h; h.prev=&raw mut *g;",
        )
        .replace("let h=q.head;", "let g=q.guard; let h=q.head;")
        .replace("free(h);", "free(h); free(g);")
        .replace("{head:h,", "{guard:g,head:h,")
        .replace("(h,a,b)", "(g,h,a,b)")
        .replace("(h,b,a)", "(g,h,b,a)")
}
pub fn package(implementation: &str, app: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[("chain", implementation), ("client", app)]),
        Default::default(),
        "client::main",
    )
    .unwrap()
}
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
