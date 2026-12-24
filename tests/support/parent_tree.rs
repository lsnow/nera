//! The same three allocations under different evidence. Neither projecting
//! one child nor removing all predicates is a proof of a two-child tree.
pub const TREE: &str = include_str!("parent-tree.nera");

fn parts() -> (&'static str, &'static str) {
    let (node, rest) = TREE.split_once("predicate Tree").unwrap();
    (node, &rest[rest.find("fn main()").unwrap()..])
}

pub fn runtime_only() -> String {
    let (node, body) = parts();
    let (init, _) = body.split_once("    fold Tree(").unwrap();
    let attachments = &body[body.find("    attach_owner(").unwrap()..];
    format!("{node}{init}{attachments}")
}

/// Keep both parent links, but seal only one direction. The caller must
/// retain and separately free the other child, not hand it to destroy.
pub fn one_edge(right: bool) -> String {
    let (child, saved, other) = if right {
        ("right", "b", "left")
    } else {
        ("left", "a", "right")
    };
    let raw = runtime_only();
    let (node, body) = raw.split_once("fn main()").unwrap();
    let (_, make) = body.split_once("fn make()->Own<Node> {").unwrap();
    let (init, _) = make.split_once("    attach_owner(").unwrap();
    // Use the existing three-coordinate segment and consumer unchanged
    // apart from the type and field names, including the tail jump.
    let double = include_str!("../../spec/cases/modules/intrusive/double.nera");
    let (_, decl) = double.split_once("predicate Chain").unwrap();
    let (shape, _) = decl.split_once("pub fn create").unwrap();
    let (_, destroy) = double.split_once("pub fn destroy").unwrap();
    let adapt = |s: &str| {
        s.replace("List", "Node")
            .replace(".prev", ".parent")
            .replace(".next", &format!(".{child}"))
    };
    format!(
        "{node}predicate Chain{}fn main()->u64 {{{init}    fold Chain(nil,nil,{saved});
    fold Chain({child},nil,h);
    fold Chain(head,nil,nil);
    attach_owner(head,{child});
    let value=destroy(head,nil,nil);
    free({other});
    return value;
}}

fn destroy{}",
        adapt(shape),
        adapt(destroy)
    )
}
