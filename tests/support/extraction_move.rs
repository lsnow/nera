/// Heap addresses are stable across moves of a whole owner. The saved raw
/// self address is observable data, not evidence for permission transport.
pub fn moved() -> String {
    super::extraction_sealed::SOURCE
        .replace("struct Node {", "struct Node { home:ptr<Node>,")
        .replace("    head.value=0;", "    head.home=h; left.home=a; item.home=x; right.home=b; tail.home=z;\n    head.value=0;")
        .replace("    let value=answer.value;\n    assert answer.value==value;\n    free(answer);", "    assert answer.home==addr;\n    let moved=answer;\n    assert &raw mut *moved==x;\n    assert moved.home==addr;\n    moved.value=43;\n    let value=moved.value;\n    assert moved.value==value;\n    free(moved);")
}
