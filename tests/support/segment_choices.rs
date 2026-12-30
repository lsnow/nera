/// A proved full retirement has two possible word results. Keep the original
/// two live chains as its frame; the returned word moves no resource.
pub fn pair(last: u64, base: u64) -> (String, String) {
    let source = include_str!("../../spec/cases/modules/intrusive/relocate.nera");
    let (prefix, rest) = source.split_once("return 42;").unwrap();
    let (middle, suffix) = rest.split_once("return 42;").unwrap();
    let lib = format!("{prefix}return {last};{middle}return {base};{suffix}");
    let app = include_str!("../../spec/cases/modules/intrusive/rehome.nera").replace(
        "match take(left,42)",
        "let extra=empty(); let key=destroy(extra,null<List>(),null<List>()); match take(left,key)",
    );
    (lib, app)
}

/// The last element has an initialized but unspecified word in the public
/// segment. Its value, unlike the base case's 42, covers the full word domain.
pub fn interval(key: u64) -> (String, String) {
    let (lib, app) = pair(42, 42);
    let (prefix, rest) = lib.split_once("pub fn empty()").unwrap();
    let rest = rest
        .replace("tail.key=0;", &format!("tail.key={key};"))
        .replace(
            "free(root);\n            return 42;",
            "let probe=root.key; free(root);\n            return probe;",
        );
    (format!("{prefix}pub fn empty(){rest}"), app)
}

/// Two deeper hits share one formal evidence ID but return different owners.
pub fn three(first: u64, third: u64) -> (String, String) {
    let (lib, app) = interval(0);
    let lib = lib
        .replace("first.key=11;", &format!("first.key={first};"))
        .replace(
            "let b=&raw mut *second;",
            "let b=&raw mut *second; let third=alloc<List>(1); let c=&raw mut *third;",
        )
        .replace(
            "second.next=z;",
            &format!("second.next=c; third.key={third}; third.prev=b; third.next=z;"),
        )
        .replace("tail.prev=b;", "tail.prev=c;")
        .replace(
            "fold Chain(tail,nil,b);",
            "fold Chain(tail,nil,c); fold Chain(third,nil,b);",
        );
    (lib, app)
}
