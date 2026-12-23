pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-recover.nera");

// Same two roots; consume the independent owner instead of inserting it.
pub fn release() -> String {
    let (prefix, rest) = SOURCE.split_once("    // U -> V").unwrap();
    let (_, leaf) = rest.split_once("fn edit(").unwrap();
    format!(
        "{prefix}    free(member);\n    finish Segment(member,end,l,z);\n    let done=destroy(head,end,end,z);\n    let finished=destroy(front,stop,stop,v);\n    return payload;\n}}\nfn edit({leaf}"
    )
}

// Shorten the concrete suffix without changing the edit. The last
// sentinel still travels as the whole child of the right neighbour.
pub fn shorter() -> String {
    SOURCE
        .replace("let post=alloc<Node>(1); ", "")
        .replace("let q=&raw mut *post; ", "")
        .replace("right.next=q;", "right.next=z;")
        .replace("    post.value=13; post.prev=b; post.next=z;\n", "")
        .replace("tail.prev=q;", "tail.prev=b;")
        .replace(
            "tail,end,post,z);\n    fold Segment(post,end,right,z",
            "tail,end,right,z",
        )
        .replace(
            "attach_owner(post,tail); attach_owner(right,post);",
            "attach_owner(right,tail);",
        )
}
