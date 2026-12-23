//! Build real source clients. Only the client changes: cut/concat, scan and
//! destroy are identical for all positions, including the empty prefix.
pub const SOURCE: &str = include_str!("../../spec/cases/verify/intrusive-membership.nera");

pub fn move_to_back(members: usize, position: usize) -> String {
    assert!((1..=members).contains(&position));
    let (decl, rest) = SOURCE.split_once("fn main()").unwrap();
    let (_, leaf) = rest.split_once("fn scan(").unwrap();
    let mut s = format!("{decl}fn main()->u64 {{\n let end=null<Node>(); let limit=100;\n");
    let tail = members + 1;
    let mut path: Vec<_> = (0..=tail).collect();
    for &i in &path {
        let mutable = if i == 0 { "mut " } else { "" };
        s += &format!("let {mutable}n{i}=alloc<Node>(1); let x{i}=&raw mut *n{i};\n");
    }
    let prior = |p: &[usize], i: usize| {
        if i == 0 {
            "end".into()
        } else {
            format!("n{}", p[i - 1])
        }
    };
    for &i in &path {
        let prev = if i == 0 {
            "end".into()
        } else {
            format!("x{}", i - 1)
        };
        let next = if i == tail {
            "end".into()
        } else {
            format!("x{}", i + 1)
        };
        s += &format!("n{i}.value={i}; n{i}.prev={prev}; n{i}.next={next};\n");
    }
    s += &format!("fold Segment(end,end,n{tail},x{tail});\n");
    for &i in path.iter().rev() {
        s += &format!("fold Segment(n{i},end,{},x{tail});\n", prior(&path, i));
    }
    let scan = format!("n0=scan(n0,end,end,x{tail},x{position},limit);\n");
    s += &scan;
    for insert in [false, true] {
        let l = if insert { path.len() - 2 } else { position - 1 };
        let left = path[l];
        let right = path[l + if insert { 1 } else { 2 }];
        let before = prior(&path, l);
        let whole = format!("Segment(n0,end,end,x{tail})");
        let args = format!("(n0,n{left},end,end,{before},x{tail})");
        if l > 0 {
            s += &format!("unfold {whole} using cut{args};\n");
        }
        let left_term = format!("Segment(n{left},end,{before},x{tail})");
        let item_term = format!("Segment(n{position},end,n{left},x{tail})");
        let right_term = |prev| format!("Segment(n{right},end,n{prev},x{tail})");
        s += &format!("unfold {left_term};\n");
        if !insert {
            s += &format!("unfold {item_term};\n");
        }
        s += &format!(
            "unfold {};\n",
            right_term(if insert { left } else { position })
        );
        if insert {
            s += &format!(
                "n{position}.prev=x{left}; n{position}.next=x{right}; n{left}.next=x{position}; n{right}.prev=x{position};\n"
            );
            path.insert(l + 1, position);
        } else {
            s += &format!(
                "n{left}.next=x{right}; n{right}.prev=x{left}; n{position}.prev=end; n{position}.next=end;\n"
            );
            path.remove(position);
        }
        s += &format!(
            "fold {};\n",
            right_term(if insert { position } else { left })
        );
        if insert {
            s += &format!("fold {item_term};\n");
        }
        s += &format!("fold {left_term};\n");
        if l > 0 {
            s += &format!("fold {whole} using join_segments{args};\n");
        }
        s += &scan;
        if !insert {
            s += &format!(
                "assert n{position}.prev==end; assert n{position}.next==end; assert &raw mut *n{position}==x{position};\n"
            );
        }
    }
    for pair in path.windows(2).rev() {
        s += &format!("attach_owner(n{},n{});\n", pair[0], pair[1]);
    }
    format!("{s}return destroy(n0,end,end,x{tail});\n}}\nfn scan({leaf}")
}
