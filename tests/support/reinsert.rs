pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-reinsert.nera");

/// Only the client varies. Take an arbitrary interior member, put it after
/// the head, then either take it again or consume the newly ordered segment.
pub fn same(nodes: usize, position: usize, again: bool) -> String {
    assert!(position > 0 && position + 1 < nodes);
    let src = super::extraction_sealed::at(nodes, Some(position));
    let (setup, body) = src.split_once("    let value=answer.value;").unwrap();
    let (_, functions) = body.split_once("// One whole-owner").unwrap();
    let last = nodes - 1;
    let mut out = format!(
        "{setup}    assert answer.value==42;\n    let moved=answer; moved.value=43;\n    let front=list.next; let first=detach_owner(list,front);\n"
    );
    if nodes > 3 {
        out.push_str("    let suffix=first.next; let rest=detach_owner(first,suffix);\n");
    }
    out += &format!(
        "    unfold Segment(list,end,end,a{last});\n    unfold Segment(first,end,list,a{last});
    assert list.next==front; assert first.prev==a0;
    list.next=addr; first.prev=addr; moved.prev=a0; moved.next=front;
    fold Segment(first,end,moved,a{last});
    fold Segment(moved,end,list,a{last});
    fold Segment(list,end,end,a{last});\n"
    );
    if nodes > 3 {
        out.push_str("    attach_owner(first,rest);\n");
    }
    out.push_str("    attach_owner(moved,first); attach_owner(list,moved);\n");
    if again {
        out += &format!(
            "    let again=take(list,a{position});
    let actual=&raw mut *again;
    if actual==a0 {{ let failed=destroy(again,end,end,a{last}); return 0; }}
    let short=detach_owner(again,a0);
    assert actual==addr; assert again.prev==end; assert again.next==end;
    let result_value=again.value; assert result_value==43;
    free(again);
    let done=destroy(short,end,end,a{last});
    return result_value;\n"
        );
    } else {
        out += &format!("    return destroy(list,end,end,a{last});\n");
    }
    format!("{out}}}\n\n// One whole-owner{functions}")
}

/// A deeper window: the prefix is still open when the last two nodes are
/// reconnected. H,A,X,B,Z -> H,A,B,Z -> H,A,B,X,Z.
pub fn tail(again: bool) -> String {
    let mut src = same(5, 2, again);
    let start = src.find("    let front=list.next;").unwrap();
    let end = src.find("attach_owner(list,moved);").unwrap() + "attach_owner(list,moved);".len();
    src.replace_range(
        start..end,
        "    let aa=list.next; let first=detach_owner(list,aa);
    let bb=first.next; let last=detach_owner(first,bb);
    let zz=last.next; let trailer=detach_owner(last,zz);
    unfold Segment(list,end,end,a4);
    unfold Segment(first,end,list,a4);
    unfold Segment(last,end,first,a4);
    unfold Segment(trailer,end,last,a4);
    assert list.next==a1; assert first.prev==a0;
    assert first.next==a3; assert last.prev==a1;
    assert last.next==a4; assert trailer.prev==a3;
    last.next=addr; trailer.prev=addr; moved.prev=bb; moved.next=zz;
    fold Segment(trailer,end,moved,a4);
    fold Segment(moved,end,last,a4);
    fold Segment(last,end,first,a4);
    fold Segment(first,end,list,a4);
    fold Segment(list,end,end,a4);
    attach_owner(moved,trailer); attach_owner(last,moved);
    attach_owner(first,last); attach_owner(list,first);",
    );
    src
}

/// Exercise the maximum rather than the minimum holder as the first input.
pub fn reversed() -> String {
    let init = "let other=alloc<Node>(1); let rear=alloc<Node>(1);";
    SOURCE.replace(init, "").replace(
        "let head=alloc<Node>(1);",
        &format!("{init}\n    let head=alloc<Node>(1);"),
    )
}
