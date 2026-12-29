//! The same three allocations under different evidence. Neither projecting
//! one child nor removing all predicates is a proof of a two-child tree.
pub const TREE: &str = include_str!("parent-tree.nera");
pub const TRANSPLANT: &str = include_str!("../../spec/cases/verify/intrusive-tree.nera");

// Concrete, straight-line controls, not a symbolic depth proof. The route
// can stop before the last node; teardown always covers the complete tree.
pub fn path(edges: &[&str], stop: usize) -> String {
    assert!(stop <= edges.len());
    let (decl, _) = TRANSPLANT.split_once("fn main()").unwrap();
    let mut src = format!("{decl}fn main()->u64 {{\nlet nil=null<Node>();\n");
    let parent = |i: usize| {
        if i == 0 {
            "nil".to_owned()
        } else {
            format!("p{}", i - 1)
        }
    };
    for i in 0..=edges.len() {
        src += &format!("let n{i}=alloc<Node>(1); let p{i}=&raw mut *n{i};\n");
    }
    for i in (0..=edges.len()).rev() {
        let prior = parent(i);
        src += &format!("n{i}.parent={prior}; n{i}.key={};\n", 42 + i);
        for field in ["left", "right"] {
            let value = if edges.get(i) == Some(&field) {
                format!("p{}", i + 1)
            } else {
                "nil".into()
            };
            src += &format!("n{i}.{field}={value};\n");
        }
        src += &format!("fold Tree(n{i},nil,{prior});\n");
    }
    src += "let packed=n0; let whole=packed;\n";
    let mut current = "whole".to_owned();
    for (i, field) in edges.iter().take(stop).enumerate() {
        src += &format!(
            "let edge{i}={current}.{field}; let view{i}=&*edge{i}; assert view{i}.parent==p{i}; assert view{i}.key=={};\n",
            43 + i
        );
        current = format!("view{i}");
    }
    if stop == edges.len() {
        src += &format!("assert {current}.left==nil; assert {current}.right==nil;\n");
    }
    src += "unfold Tree(whole,nil,nil);\n";
    for i in 1..=edges.len() {
        src += &format!("unfold Tree(n{i},nil,{});\n", parent(i));
    }
    for i in (1..=edges.len()).rev() {
        src += &format!("free(n{i});\n");
    }
    src + "let answer=whole.key; free(whole); return answer;\n}\n"
}

pub const EMPTY: &str = include_str!("../../spec/cases/verify/intrusive-tree-empty.nera");

/// No owning root or leaf allocation, even in the caller.
pub fn empty_only() -> String {
    let (header, rest) = EMPTY.split_once("    let tree=make();").unwrap();
    let (_, factory) = rest.split_once("fn empty()").unwrap();
    let (factory, _) = factory.split_once("fn make()").unwrap();
    format!(
        "{header}    assert first==nil;\n    unfold Tree(first,nil,nil);\n    finish Tree(first,nil,nil);\n    return 42;\n}}\nfn empty(){factory}"
    )
}

pub const NURSERY_EXPLICIT: &str = include_str!("nursery-explicit.nera");
pub const NURSERY: &str = include_str!("../../spec/cases/modules/intrusive/nursery.nera");
pub const GARDEN: &str = include_str!("../../spec/cases/modules/intrusive/garden.nera");

// Keep the output roots in ABI order, but change which input can donate.
#[allow(dead_code)]
pub fn reverse_graft(src: &str) -> String {
    src.replace(
        "source:Own<Node>,target:Own<Node>",
        "target:Own<Node>,source:Own<Node>",
    )
    .replace(
        "remaining:source,joined:target",
        "remaining:target,joined:source",
    )
}

#[allow(dead_code)]
pub fn shuttle() -> (String, String) {
    let lib = NURSERY_EXPLICIT
        .replace(
            "let address=&raw mut *target;",
            "let address=&raw mut *target; let back=&raw mut *source;",
        )
        .replace(
            "    }\n    return Roots",
            "    } else {
        if slot!=nil {
            let other=detach_owner(target,slot);
            target.right=nil;
            other.parent=nil;
            other.parent=back;
            source.left=slot;
            attach_owner(source,other);
        }
    }
    return Roots",
        );
    let app = GARDEN.replace("let visited=", "let again=graft(remaining,joined);\n    let x=again.remaining; let y=again.joined;\n    let visited=")
        .replace("walk(joined,", "walk(y,").replace("walk(remaining,", "walk(x,");
    (lib, app)
}

// After the first transfer A has no left subtree, B has both positions
// occupied and an unrelated C still has its original left branch.
pub fn second_graft(mask: usize) -> String {
    let (source, target, other) = [
        ("remaining", "c", "joined"),
        ("joined", "remaining", "c"),
        ("remaining", "joined", "c"),
        ("c", "joined", "remaining"),
    ][mask];
    GARDEN.replace("let pair=graft(a,b);","let c=create(); let pair=graft(a,b);")
        .replace("let visited=",&format!("let second=graft({source},{target}); let m=second.remaining; let n=second.joined;\n    let end=destroy({other});\n    let visited="))
        .replace("walk(joined,","walk(n,").replace("walk(remaining,","walk(m,")
}

pub const ORCHARD: &str = include_str!("../../spec/cases/modules/intrusive/orchard.nera");
pub const HARVEST: &str = include_str!("../../spec/cases/modules/intrusive/harvest.nera");
pub const FOREST: &str = include_str!("../../spec/cases/modules/intrusive/forest.nera");
pub const GROVE: &str = include_str!("../../spec/cases/modules/intrusive/grove.nera");

// Same public contracts, different private construction and height.
pub fn forest_path(edges: &[&str]) -> String {
    let init = factory_path(edges);
    let (_, body) = init.split_once("fn make()").unwrap();
    let (header, _) = FOREST.split_once("pub fn create()").unwrap();
    let (_, operations) = FOREST.split_once("pub fn walk(").unwrap();
    format!("{header}pub fn create(){body}\npub fn walk({operations}")
}

pub const WALK: &str = include_str!("../../spec/cases/verify/intrusive-tree-walk.nera");

pub const DESTROY: &str = include_str!("../../spec/cases/verify/intrusive-tree-destroy.nera");

pub fn destroy_path(edges: &[&str]) -> String {
    let factory = factory_path(edges);
    let init = &factory[factory.find("fn make(").unwrap()..];
    let main = &DESTROY[..DESTROY.find("fn make(").unwrap()];
    let destroy = &DESTROY[DESTROY.find("fn destroy(").unwrap()..];
    format!("{main}{init}\n{destroy}")
}

pub fn reverse_destroy() -> String {
    let (start, low) = DESTROY.split_once("    let low=").unwrap();
    let (low, high) = low.split_once("    let high=").unwrap();
    let (high, end) = high.split_once("    free(root);").unwrap();
    format!("{start}    let high={high}    let low={low}    free(root);{end}")
}

// Keep the same transfer and all original observations; replace only the
// straight-line teardown by two actual recursive calls after a traversal.
pub fn destroy_reassembled() -> String {
    let start = &FACTORY[..FACTORY.find("    unfold Tree(remaining").unwrap()];
    let make = &FACTORY[FACTORY.find("fn make(").unwrap()..];
    let walk = &WALK[WALK.find("fn walk(").unwrap()..];
    let destroy = &DESTROY[DESTROY.find("fn destroy(").unwrap()..];
    format!(
        "{start}    let seen=walk(joined,nil,nil,42,8);\n    let short=destroy(remaining);\n    let done=destroy(seen);\n    return value;\n}}\n\n{make}\n{walk}\n{destroy}"
    )
}

pub fn walk_path(edges: &[&str], key: u64) -> String {
    let client = factory_path(edges).replace(
        "let n0=delivered;",
        &format!("let n0=walk(delivered,nil,nil,{key},18446744073709551615);"),
    );
    format!("{client}\n{}", &WALK[WALK.find("fn walk(").unwrap()..])
}

pub const FACTORY: &str = include_str!("../../spec/cases/verify/intrusive-tree-factory.nera");

// The constructor and its caller share only the root ABI. All pointer
// observations used to open the next position are made in the caller.
pub fn factory_path(edges: &[&str]) -> String {
    let local = path(edges, 0);
    let (decl, body) = local.split_once("fn main()->u64 {").unwrap();
    let (init, _) = body.split_once("let packed=").unwrap();
    let mut s = format!(
        "{decl}fn main()->u64 {{\nlet nil=null<Node>(); let delivered=make(); let n0=delivered;\n"
    );
    let mut prior = "nil".to_owned();
    for (i, field) in edges.iter().enumerate() {
        let next = format!("n{}", i + 1);
        let pair = match *field {
            "left" => format!("{next},_"),
            "right" => format!("_,{next}"),
            _ => panic!(),
        };
        s += &format!("unfold Tree(n{i},nil,{prior}) as ({pair}); let p{i}=&raw mut *n{i};\n");
        prior = format!("p{i}");
    }
    s += &format!(
        "unfold Tree(n{},nil,{prior}); let answer=n0.key;\n",
        edges.len()
    );
    for i in (0..=edges.len()).rev() {
        s += &format!("free(n{i});\n");
    }
    s + &format!("return answer;\n}}\nfn make()->Own<Node> {{{init}return n0;\n}}\n")
}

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
    let double = include_str!("double-explicit.nera");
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
