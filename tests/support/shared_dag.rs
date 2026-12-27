pub const DAG: &str = include_str!("shared-dag.nera");

pub fn reversed() -> String {
    let (start, rest) = DAG.split_once("    // First branch").unwrap();
    let (rest, end) = rest.split_once("    // No incoming").unwrap();
    let (first, rest) = rest
        .split_once("    assert right.to==pc; assert c.left==pd;")
        .unwrap();
    let (_, first) = first.split_once('\n').unwrap();
    let (middle, rest) = rest
        .split_once("    // Second branch and its reference to D.\n")
        .unwrap();
    let (second, tail) = rest.split_once("    assert ext.to==pd;\n").unwrap();
    format!(
        "{start}{second}    assert left.to==pb; assert b.left==pd;{middle}{first}    assert ext.to==pd;\n{tail}    // No incoming{end}"
    )
}

pub fn permuted() -> String {
    DAG.replace(
        "left:ptr<Node>, right:ptr<Node>, refs:u64, value:u64,",
        "value:u64, right:ptr<Node>, refs:u64, left:ptr<Node>,",
    )
    .replace("Node", "Element")
    .replace("Handle", "Slot")
    .replace("refs", "leases")
    .replace("reserve(", "next_count(")
    .replace(
        "if n>=limit {return 0;}\n    return n+1;",
        "if limit>n {return 1+n;}\n    return 0;",
    )
}

// Two distinct edges of the same parent carry separate duties to the same
// child. Give up the external handle before the parent, not afterwards.
pub fn parallel() -> String {
    let (start, _) = DAG.split_once("    // Move the two").unwrap();
    format!(
        "{start}{}\nfn reserve{}",
        r#"    let top=alloc<Node>(1); let pa=&raw mut *top;
    top.refs=1; top.value=9;
    top.left=first.to; first.to=nil; free(first);
    top.right=second.to; second.to=nil; free(second);
    let root=alloc<Handle>(1); root.to=pa;
    let a=top;
    assert ext.to==pd; ext.to=nil; free(ext);
    let n1=d.refs; assert n1>0; let z1=n1+18446744073709551615; d.refs=z1; assert z1!=0;
    assert root.to==pa; assert a.right==pd;
    let view=&d.value; let found=*view;
    assert root.to==pa; root.to=nil; free(root);
    let na=a.refs; assert na>0; let za=na+18446744073709551615; a.refs=za; assert za==0;
    let oldA=a;
    let left=alloc<Handle>(1); left.to=oldA.left; oldA.left=nil;
    let right=alloc<Handle>(1); right.to=oldA.right; oldA.right=nil;
    free(oldA);
    assert left.to==pd; left.to=nil; free(left);
    let n2=d.refs; assert n2>0; let z2=n2+18446744073709551615; d.refs=z2; assert z2!=0;
    assert right.to==pd; right.to=nil; free(right);
    let n3=d.refs; assert n3>0; let z3=n3+18446744073709551615; d.refs=z3; assert z3==0;
    let oldD=d;
    free(oldD); return found;
}
"#,
        DAG.split_once("fn reserve").unwrap().1
    )
}

pub fn boundary(n: u64) -> String {
    format!(
        "fn main()->u64 {{return reserve({n},18446744073709551615);}}\nfn reserve{}",
        DAG.split_once("fn reserve").unwrap().1
    )
}
