#![forbid(unsafe_code)]
use std::ptr::{from_ref, null};

struct Vertex {
    value: u64,
    arc: *const Vertex,
    jump: *const Vertex,
}

fn vertex(value: u64) -> Box<Vertex> {
    Box::new(Vertex {
        value,
        arc: null(),
        jump: null(),
    })
}

pub fn walk(rounds: u64) -> u64 {
    let mut a = vertex(10);
    let mut b = vertex(12);
    let mut c = vertex(20);
    let x = from_ref(&*a);
    let y = from_ref(&*b);
    let z = from_ref(&*c);
    a.arc = y;
    a.jump = z;
    b.arc = x;
    b.jump = z;
    c.arc = x;
    c.jump = y;
    let mut sum = 0;
    for _ in 0..rounds {
        // Edges select identities, never supply the right to read a target.
        assert_eq!(a.jump, z);
        assert_eq!(c.jump, y);
        assert_eq!(b.arc, x);
        sum = a.value + c.value + b.value;
    }
    a.jump = y;
    b.jump = x;
    drop(c);
    assert_eq!((a.arc, a.jump), (y, y));
    assert_eq!((b.arc, b.jump), (x, x));
    a.arc = null();
    a.jump = null();
    b.arc = null();
    b.jump = null();
    assert!(a.arc.is_null() && a.jump.is_null() && b.arc.is_null() && b.jump.is_null());
    drop(b);
    drop(a);
    sum
}
