//! Apply the same scheduling changes to independent explicit and inferred sources.
pub fn trees(src: &str) -> String {
    src.replace("let address=&raw mut *target;\n    let child=source.left;\n    let slot=target.right;\n    if child!=nil {\n        if slot==nil {", "let slot=target.right; let vacant=nil==slot;
    let padding=7; let child=source.left; let present=nil!=child;
    let address=&raw mut *target;
    if vacant { let between=true;
        if present { let first=8;")
        .replace("source.left=nil;", "source.left=nil; let second=false;")
        .replace(".parent=nil;\n            ", ".parent=nil; let third=9;\n            ")
        .replace(".parent=address;", ".parent=address; let fourth=true;")
        .replace("let low=root.left;\n    if low!=nil { let left_done=destroy(low); }\n    let high=root.right;\n    if high!=nil { let right_done=destroy(high); }", "let high=root.right; let low=root.left;
    let padding=7; let present=nil!=low;
    if present { let note=true; let left_done=destroy(low); }
    if nil!=high { let right_done=destroy(high); }")
}

pub fn lists(src: &str) -> String {
    src.replace(
        "fold Chain(last,nil,b);",
        "fold Chain(last,nil,b); let unrelated=true;",
    )
    .replace(
        "fold Chain(first,nil,nil);",
        "fold Chain(first,nil,nil); let word=7;",
    )
    .replace(
        "let saved=root.next;\n        if saved!=end {",
        "let marker=7; let saved=root.next; let present=end!=saved;
        let other=false; if present { let before_release=9;",
    )
    .replace(
        "free(root);\n            return destroy(",
        "free(root); let after_release=true;\n            return destroy(",
    )
}
