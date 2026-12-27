pub const TABLE: &str = include_str!("bucket-growth.nera");

pub fn call(n: u64, q: u64) -> String {
    TABLE.replace("table(2usize,0usize)", &format!("table({n}usize,{q}usize)"))
}

pub fn permuted() -> String {
    let mut src = TABLE.replace(
        "key:usize, value:u64, link:ptr<Entry>",
        "link:ptr<Entry>, key:usize, value:u64",
    );
    for (table, cursor) in [("old", "i"), ("mid", "j")] {
        let before = format!("{table}[{cursor}]=a.link;\n            let k=a.key;");
        let after = format!("let k=a.key;\n            {table}[{cursor}]=a.link;");
        assert!(src.contains(&before));
        src = src.replace(&before, &after);
    }
    src.replace("head==pa", "pa==head")
        .replace("head==pb", "pb==head")
        .replace("Entry", "Row")
        .replace("table(", "rebuild(")
        .replace("key", "code")
        .replace("value", "amount")
        .replace("link", "sibling")
}

pub fn interior() -> String {
    let (start, _) = TABLE.split_once("    let twice=").unwrap();
    format!(
        "{start}{}",
        r#"    let head=old[0];
    if head==pb { if b.key!=0usize {
        let tail=b.link;
        if tail==pa { if a.key==0usize { b.link=a.link; } }
    } }
    free(a);
    let left=old[0];
    if left==pb { if b.key==5usize { old[0]=b.link; } }
    free(b); free(old); return 0;
}
"#
    )
}

// One growth instead of two, a third live owner, and equal payloads. For
// widths 2 and 4 all three entries collide; for 6 and 8 only five splits.
pub fn compact() -> String {
    let (prefix, _) = TABLE.split_once("    let width=").unwrap();
    let mut src = prefix
        .replace(
            "    let twice=",
            r#"    let c=alloc<Entry>(1); let pc=&raw mut *c;
    c.key=9usize; c.value=42; c.link=old[0]; old[0]=pc;
    let twice="#,
        )
        .replace(
            "} else { i=i+1usize; }",
            r#"} else { if head==pc {
            old[i]=c.link;
            let k=c.key;
            if k<twice { c.link=mid[k]; mid[k]=head; }
            else { c.link=mid[0]; mid[0]=head; }
        } else { i=i+1usize; } }"#,
        );
    src.push_str(
        r#"    let zero=mid[0];
    if zero==pa { if a.key==0usize { mid[0]=a.link; } }
    free(a);
    let mut slot=0usize;
    if 5usize<twice { slot=5usize; }
    let five=mid[slot];
    if five==pb { if b.key==5usize { mid[slot]=b.link; } }
    free(b);
    let nine=mid[0];
    if nine==pc { if c.key==9usize { mid[0]=c.link; } }
    free(c); free(mid); return 0;
}
"#,
    );
    src
}

pub fn guarded() -> String {
    compact().replace("if k<twice { c.link=mid[k]; mid[k]=head; }\n            else { c.link=mid[0]; mid[0]=head; }", "if twice<=8usize {\n                if k<twice { c.link=mid[k]; mid[k]=head; }\n                else { c.link=mid[0]; mid[0]=head; }\n            }")
}

// Padding is a separate control, not the logical hash boundary.
pub fn triple() -> String {
    compact().replace("ptr<Entry>;8", "ptr<Entry>;12").replace(
        "mid[7]=nil;",
        "mid[7]=nil; mid[8]=nil; mid[9]=nil; mid[10]=nil; mid[11]=nil;",
    )
}

pub fn empty() -> String {
    let (create, _) = TABLE.split_once("    // Both keys").unwrap();
    let start = TABLE.find("    let twice=").unwrap();
    let end = TABLE.find("        if head==pa").unwrap();
    format!(
        "{create}{}        if head==nil {{ i=i+1usize; }}\n    }}\n    free(old); free(mid); return 0;\n}}\n",
        &TABLE[start..end]
    )
}
