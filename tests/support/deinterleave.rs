//! Emit straight-line Nera programs, not proof steps. The two channels are
//! connected by skipping one sample and joining the two runs at one seam.
use std::fmt::Write;

fn ptr(i: Option<usize>) -> String {
    i.map_or_else(|| "nil".into(), |i| format!("p{i}"))
}
fn scan(s: &mut String, ids: impl Iterator<Item = usize>, field: &str) {
    let mut nodes = ids.peekable();
    while let Some(i) = nodes.next() {
        writeln!(s, "assert x{i}.{field}=={};", ptr(nodes.peek().copied())).unwrap();
    }
}
fn unlink(s: &mut String, order: &mut Vec<usize>, i: usize, prev: &str, next: &str) {
    let j = order.iter().position(|&x| x == i).unwrap();
    let left = order[..j].last().copied();
    let right = order.get(j + 1).copied();
    if let Some(a) = left {
        writeln!(s, "x{a}.{next}={}; x{i}.{prev}=nil;", ptr(right)).unwrap();
    }
    if let Some(b) = right {
        writeln!(s, "x{b}.{prev}={}; x{i}.{next}=nil;", ptr(left)).unwrap();
    }
    order.remove(j);
}
pub fn program(n: usize, k: usize) -> String {
    assert!(k >= 4 && k.is_multiple_of(2) && n >= k);
    let mut s = String::from(
        "struct Sample { prev:ptr<Sample>, newer:ptr<Sample>, value:u64, next:ptr<Sample>, older:ptr<Sample>, }\nfn main()->u64 {\nlet nil=null<Sample>();\n",
    );
    for i in 0..n {
        writeln!(s, "let x{i}=alloc<Sample>(1); let p{i}=&raw mut *x{i};").unwrap();
    }
    for i in 0..n {
        let a = ptr(i.checked_sub(1));
        let b = ptr((i + 1 < n).then_some(i + 1));
        writeln!(
            s,
            "x{i}.value=42; x{i}.prev={a}; x{i}.next={b}; x{i}.newer={b}; x{i}.older={a};"
        )
        .unwrap();
    }
    for i in 0..k - 2 {
        let j = i + 2;
        writeln!(s, "x{i}.next=p{j}; x{j}.prev=p{i};").unwrap();
    }
    let end = k - 2;
    writeln!(s, "x{end}.next=p1; x1.prev=p{end};").unwrap();
    let mut data = (0..k)
        .step_by(2)
        .chain((1..k).step_by(2))
        .chain(k..n)
        .collect::<Vec<_>>();
    let mut recycle = (0..n).rev().collect::<Vec<_>>();
    scan(&mut s, data.iter().copied(), "next");
    scan(&mut s, data.iter().rev().copied(), "prev");
    scan(&mut s, recycle.iter().copied(), "older");
    scan(&mut s, recycle.iter().rev().copied(), "newer");
    for i in (0..n).rev() {
        unlink(&mut s, &mut data, i, "prev", "next");
        unlink(&mut s, &mut recycle, i, "newer", "older");
        writeln!(s, "free(x{i});").unwrap();
    }
    s.push_str("return 42;\n}\n");
    s
}
