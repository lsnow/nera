pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-window.nera");

// Keep both leaf functions unchanged. The empty case moves a real endpoint.
pub fn at(nodes: usize, position: u64) -> String {
    let build = super::segment_drain::source(nodes);
    let (prefix, _) = build.split_once("return destroy(p0,").unwrap();
    let (_, leaf) = SOURCE.split_once("fn edit(").unwrap();
    let last = if nodes == 0 {
        "end".to_string()
    } else {
        format!("a{}", nodes - 1)
    };
    format!(
        "{prefix}let root=edit(p0,end,end,{last},{position});\nreturn destroy(root,end,end,{last});\n}}\nfn edit({leaf}"
    )
}

// The hit path itself reaches the latch. Successive windows overlap.
pub fn sweep() -> String {
    SOURCE
        .replace("position=2;", "position=10;")
        .replace("if seen>=position {", "if seen>=position {return root;}")
        .replace(
            "            return root;\n        }\n        prior=",
            "        prior=",
        )
}

pub fn other_list() -> String {
    by_address("foreign", 10).replace(
        "    head=edit(head,end,end,z,position,foreign);",
        "    let other_end=null<Node>(); let other=alloc<Node>(1);
    other.value=42; other.prev=other_end; other.next=other_end;
    let foreign=&raw mut *other;
    fold Segment(other_end,other_end,other,foreign);
    fold Segment(other,other_end,other_end,foreign);
    head=edit(head,end,end,z,position,foreign);
    let value=destroy(other,other_end,other_end,foreign);",
    )
}

// Equality selects an operation; only the field load can select a loan.
pub fn by_address(target: &str, limit: u64) -> String {
    SOURCE
        .replace("end,z,position);", &format!("end,z,position,{target});"))
        .replace("position:u64)", "position:u64,target:ptr<Node>)")
        .replace(
            "if seen>=position {",
            "if seen>=position {return root;}\n        if middle==target {",
        )
        .replace("position=2;", &format!("position={limit};"))
}
