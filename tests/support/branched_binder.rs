pub const READER: &str = include_str!("branched-reader.nera");

/// A wrapping sum behind a private call leaves both factory exits in the
/// abstract transfer. They have different fresh identities and header values.
pub fn births(key: u64) -> String {
    let original = include_str!("binder.nera");
    original
        .replace(
            "pub fn start()",
            "fn twice(n:u64)->u64 { return n+n; }\npub fn start()",
        )
        .replace(
            " fold Forward(a,b,c);",
            &format!(
                " if twice(7)=={key} {{
     a.value=15;
     b.next=null<Page>(); c.next=&raw mut *b; a.next=&raw mut *c;
     fold Forward(a,c,b);
     return Stack{{header:a,x:c,y:b}};
 }}
 fold Forward(a,b,c);"
            ),
        )
        .replace("let answer=", "let probe=a.value; let answer=")
        .replace(
            "if answer==42 { return answer; }",
            "if probe==15 { return probe; }
 if probe==14 { return answer; }
 if probe==13 { return probe; }",
        )
}

/// Different allocation sites, a single deferred result and one Return.
/// With identical contents even the two projected DTOs can coincide.
pub fn joined(key: u64, same: bool) -> String {
    let source = births(key);
    let (prefix, body) = source.split_once(" let a=alloc<Header>").unwrap();
    let (init, _) = body.split_once(" if twice(7)").unwrap();
    let (_, rest) = body.split_once("\ndelivery flip").unwrap();
    let init = format!(" let a=alloc<Header>{init}");
    let plain = "fold Forward(a,b,c); s=Stack{header:a,x:b,y:c};";
    let first = if same {
        plain
    } else {
        "a.value=15;
        b.next=null<Page>(); c.next=&raw mut *b; a.next=&raw mut *c;
        fold Forward(a,c,b); s=Stack{header:a,x:c,y:b};"
    };
    format!(
        "{prefix} let mut s:Stack;
 if twice(7)=={key} {{
 {init} {first}
 }} else {{
 {init} {plain}
 }}
 return s;
}}
delivery flip{rest}"
    )
}

/// Both exits must re-establish the same representation independently.
/// Change only the comparison to execute either exit with the same objects.
pub fn provider(key: u64) -> String {
    let lib = include_str!("binder.nera");
    let finish = "fold Forward(a,c,b);\n return Stack{header:a,x:c,y:b};";
    assert_eq!(lib.matches(finish).count(), 1);
    lib.replace(
        finish,
        &format!("if a.value=={key} {{\n {finish}\n }}\n {finish}"),
    )
}
