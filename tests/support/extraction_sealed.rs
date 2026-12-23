pub const SOURCE: &str = include_str!("intrusive-extract-sealed.nera");

/// Alter only the construction, target and the caller's saved coordinates.
/// Both actual recursive bodies and all post-unpack checks stay in the unit.
pub fn at(nodes: usize, target: Option<usize>) -> String {
    assert!(nodes > 0 && target.is_none_or(|i| i < nodes));
    let s = super::segment_drain::source(nodes);
    let (setup, _) = s.split_once("return destroy(p0").unwrap();
    let (_, clients) = SOURCE.split_once("    let answer=take(head,x);").unwrap();
    let (use_result, bodies) = clients.split_once("// One whole-owner").unwrap();
    let selector = target.map_or("end".to_owned(), |i| format!("a{i}"));
    let caller = use_result
        .replace("addr==h", "addr==a0")
        .replace("answer,h", "answer,a0")
        .replace("*list==h", "*list==a0")
        .replace("addr==x", &format!("addr=={selector}"))
        .replace("end,z)", &format!("end,a{})", nodes - 1));
    let mut result =
        format!("{setup}let answer=take(p0,{selector});{caller}// One whole-owner{bodies}");
    if let Some(i) = target {
        result = result.replace(&format!("p{i}.value=1;"), &format!("p{i}.value=42;"));
    }
    result
}

pub fn foreign() -> String {
    SOURCE.replace("    fold Segment(end,end,z,z);", "    let foreign=alloc<Node>(1); let other=&raw mut *foreign;\n    foreign.value=42; foreign.prev=end; foreign.next=end;\n    fold Segment(end,end,z,z);")
        .replace("take(head,x)","take(head,other)").replace("addr==x","addr==other")
        .replace("end,z); return 0;", "end,z); free(foreign); return 0;")
        .replace("    return value;", "    free(foreign); return value;")
}
