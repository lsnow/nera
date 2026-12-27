pub const MAIN: &str = include_str!("usage-cache.nera");
pub const QUERY: &str = include_str!("usage-query.nera");

pub fn lookup(key: u64) -> String {
    QUERY.replace(
        "lookup(2usize,0usize)",
        &format!("lookup(2usize,{key}usize)"),
    )
}

pub fn permuted() -> String {
    MAIN.replace(
        "prev:ptr<Item>, key:usize, bucket:ptr<Item>, value:u64, next:ptr<Item>",
        "value:u64, next:ptr<Item>, key:usize, prev:ptr<Item>, bucket:ptr<Item>",
    )
    .replace(
        "c.next=pa; a.prev=pc; b.prev=nil; b.next=pc; c.prev=pb; e3[0]=pb;",
        "e3[0]=pb; c.prev=pb; b.next=pc; b.prev=nil; a.prev=pc; c.next=pa;",
    )
    .replace("Item", "Job")
    .replace("bucket", "chain")
    .replace("prev", "older")
    .replace("next", "newer")
    .replace("cache(", "service(")
}

pub fn interior() -> String {
    let (start, _) = MAIN.split_once("    // Get 5 twice.").unwrap();
    let mut s = start.replace("cache(3usize,1usize)", "cache(3usize,0usize)");
    s.push_str(
        r#"    assert heads[0]==pb; assert b.key!=9usize; assert b.bucket==pa;
    assert a.key!=9usize; assert a.bucket==nil;
    let same=e3;
    assert heads[0]==pb; assert b.key!=query; assert b.bucket==pa;
    assert a.key==query; let hit=a.value;
    b.next=nil; same[1]=pb; a.prev=nil; a.next=pc; c.prev=pa; same[0]=pa;
    let front=same;
    assert heads[1]==pc; assert c.key==1usize; heads[1]=c.bucket;
    a.next=pb; b.prev=pa; c.prev=nil; c.next=nil; free(c);
    let rest=front;
    assert rest[1]==pb; assert heads[0]==pb; assert b.key==5usize;
    heads[0]=b.bucket; b.bucket=nil; a.next=nil; b.prev=nil; rest[1]=pa; free(b);
    assert rest[1]==pa; assert heads[0]==pa; assert a.key==0usize;
    heads[0]=a.bucket; rest[0]=nil; rest[1]=nil; free(a);
    let empty=rest;
    free(empty); free(heads); return hit;
}
"#,
    );
    s.replace(
        "if limit!=3usize",
        "if query!=0usize { return 0; } if limit!=3usize",
    )
}

pub fn single() -> String {
    let (start, _) = QUERY.split_once("    assert heads[0]==pa;").unwrap();
    let mut s = start.replace("2usize", "1usize");
    s.push_str(
        r#"    assert heads[0]==pa; assert a.key==0usize;
    let e2=e1;
    assert heads[1]==nil;
    assert e2[1]==pa; assert heads[0]==pa; assert a.key==0usize;
    heads[0]=a.bucket; e2[0]=nil; e2[1]=nil; free(a);
    let f=alloc<Item>(1); let pf=&raw mut *f;
    f.key=1usize; f.value=42; f.bucket=heads[1]; heads[1]=pf;
    f.prev=nil; f.next=nil; e2[0]=pf; e2[1]=pf;
    let e3=e2;
    assert e3[1]==pf; assert heads[1]==pf; assert f.key==1usize;
    heads[1]=f.bucket; e3[0]=nil; e3[1]=nil; free(f);
    let e4=e3;
    assert e4[1]==nil;
    let e5=e4;
    free(e5); free(heads); return 0;
}
"#,
    );
    s
}
