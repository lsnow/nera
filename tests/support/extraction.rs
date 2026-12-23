pub const SOURCE: &str = include_str!("intrusive-extract.nera");

/// The call passes only the root and a comparison address. The other local
/// names are used for construction only, never to unfold the selected prefix.
pub fn at(nodes: usize, target: Option<usize>) -> String {
    assert!(nodes > 0 && target.is_none_or(|i| i < nodes));
    let mut s = SOURCE.split_once("    let head=").unwrap().0.to_owned();
    let address = |i| {
        if i < nodes {
            format!("a{i}")
        } else {
            "end".to_string()
        }
    };
    for i in 0..nodes {
        s += &format!("    let n{i}=alloc<Node>(1); let a{i}=&raw mut *n{i};\n");
    }
    for i in 0..nodes {
        let value = if Some(i) == target { 42 } else { 1 };
        s += &format!(
            "    n{i}.value={value}; n{i}.prev={}; n{i}.next={};\n",
            address(i.wrapping_sub(1)),
            address(i + 1)
        );
    }
    for i in (1..nodes).rev() {
        s += &format!("    attach_owner(n{},n{i});\n", i - 1);
    }
    s += "    let answer=";
    let selector = address(target.unwrap_or(nodes));
    let (_, suffix) = SOURCE.split_once("    let answer=").unwrap();
    s + &suffix
        .replace("take(head,x)", &format!("take(n0,{selector})"))
        .replace("addr==h", "addr==a0")
        .replace("answer,h", "answer,a0")
        .replace("*list==h", "*list==a0")
        .replace("addr==x", &format!("addr=={selector}"))
        .replace("sum==23", &format!("sum=={}", nodes - 1))
}

pub fn foreign() -> String {
    SOURCE.replace("    attach_owner(right,tail);", "    let foreign=alloc<Node>(1); let elsewhere=&raw mut *foreign;\n    foreign.value=42; foreign.prev=end; foreign.next=end;\n    attach_owner(right,tail);")
        .replace("take(head,x)","take(head,elsewhere)").replace("addr==x","addr==elsewhere")
        .replace("destroy(answer,end); return 0;", "destroy(answer,end); assert done==65; let saved=foreign.value; free(foreign); return saved;")
        .replace("free(answer);","free(answer); free(foreign);")
}

pub fn reinsert() -> String {
    SOURCE.replace("let sum=destroy(list,end);\n    assert sum==23;\n    assert answer.value==value;\n    free(answer);", "let updated=push_front(list,answer);\n    let sum=destroy(updated,end);\n    assert sum==65;") + r#"
fn push_front(head:Own<Node>,item:Own<Node>)->Own<Node> {
    let end=null<Node>();
    let h=&raw mut *head;
    let x=&raw mut *item;
    assert item.prev==end; assert item.next==end;
    let a=head.next;
    let first=detach_owner(head,a);
    head.next=x; first.prev=x;
    item.prev=h; item.next=a;
    attach_owner(item,first); attach_owner(head,item);
    return head;
}
"#
}
