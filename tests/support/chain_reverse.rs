//! Reuse the identical allocation/initialization/splice prefix, then build
//! the backward representation explicitly from the resulting physical links.
pub const RANGE: &str = include_str!("chain-range.nera");

pub fn backward(source: &str) -> String {
    let (decl, body) = source.split_once("fn main").unwrap();
    let (prefix, suffix) = body.split_once("// Check both directions").unwrap();
    let (checks_and_frees, exit) = suffix.split_once("return 42;").unwrap();
    format!(
        "{decl}{PREDICATE}fn main{prefix}{OPEN}// Check both directions{checks_and_frees}{FINISH}return 42;{exit}{READER}"
    )
}

const PREDICATE: &str = r#"
predicate Back(root:ptr<Item>,end:ptr<Item>,after:ptr<Item>,first:ptr<Item>) {
    if (root==end) { after==first; }
    else {
        exists prior:ptr<Item>=root.prev;
        owns(root); initialized(root,0usize..1usize);
        root.next==after;
        Back(prior,end,root,first);
    }
}
"#;

const OPEN: &str = r#"
    fold Back(nil,nil,e,pe);
    fold Back(e,nil,b,pe);
    fold Back(b,nil,c,pe);
    fold Back(c,nil,f,pe);
    fold Back(f,nil,nil,pe);
    let limit=8;
    f=reverse(f,nil,nil,pe,limit);
    unfold Back(f,nil,nil,pe);
    unfold Back(c,nil,f,pe);
    unfold Back(b,nil,c,pe);
    unfold Back(e,nil,b,pe);
    assert a.next==pd; assert g.next==ph;
"#;

const FINISH: &str = r#"
    unfold Back(nil,nil,e,pe);
    finish Back(nil,nil,e,pe);
    finish Back(e,nil,b,pe);
    finish Back(b,nil,c,pe);
    finish Back(c,nil,f,pe);
    finish Back(f,nil,nil,pe);
"#;

const READER: &str = r#"
fn reverse(root:Own<Item>,end:ptr<Item>,after:ptr<Item>,first:ptr<Item>,limit:u64)->Own<Item>
    requires Back(root,end,after,first); ensures Back(result,end,after,first);
{
    let mut cursor=&raw mut *root;
    let mut following=after;
    let mut seen=0;
    while cursor!=end {
        invariant seen<=limit;
        if seen>=limit { return root; }
        let view=&*cursor;
        assert view.next==following;
        let prior=view.prev;
        if prior==end { assert cursor==first; }
        following=cursor;
        cursor=prior;
        seen=seen+1;
    }
    return root;
}
"#;
