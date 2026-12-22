pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-destroy.nera");

/// Vary only the client. The leaf has neither a length input nor a bound.
pub fn source(n: usize) -> String {
    let (declarations, rest) = SOURCE.split_once("fn main()").unwrap();
    let (_, leaf) = rest.split_once("fn destroy(").unwrap();
    let mut source = format!("{declarations}fn main()->u64 {{\n");
    if n == 0 {
        source += "let p0=alloc<Node>(1); let end=&raw mut *p0; fold Segment(p0,p0,p0,p0); return destroy(p0,end,end,end);\n";
    } else {
        source += "let end=null<Node>();\n";
        let last = n - 1;
        for i in 0..n {
            source += &format!("let p{i}=alloc<Node>(1); let a{i}=&raw mut *p{i};\n");
        }
        let prev = |i: usize| {
            if i == 0 {
                "end".to_owned()
            } else {
                format!("a{}", i - 1)
            }
        };
        for i in 0..n {
            let next = if i == last {
                "end".to_owned()
            } else {
                format!("a{}", i + 1)
            };
            source += &format!("p{i}.value=1; p{i}.prev={}; p{i}.next={next};\n", prev(i));
        }
        source += &format!("fold Segment(end,end,a{last},a{last});\n");
        for i in (0..n).rev() {
            source += &format!("fold Segment(p{i},end,{},a{last});\n", prev(i));
        }
        for i in (1..n).rev() {
            source += &format!("attach_owner(p{},p{i});\n", i - 1);
        }
        source += &format!("return destroy(p0,end,end,a{last});\n");
    }
    format!("{source}}}\nfn destroy({leaf}")
}
