mod core;
use core::{Arena, create};

fn seed(p: &mut Arena<4>) -> bool {
    let v = p.reserve(2);
    if v.len() != 2 {
        return false;
    }
    v[0] = 12;
    v[1] = 30;
    true
}

fn extend(p: &mut Arena<8>) -> bool {
    let v = p.reserve(6);
    if v.len() != 6 {
        return false;
    }
    v[5] = 7;
    true
}

fn inspect(p: &mut Arena<8>) -> u64 {
    let v = p.reserve(8);
    if v.len() == 8 { v[0] + v[1] + v[7] } else { 0 }
}

fn main() -> std::process::ExitCode {
    let mut small = create();
    let a = seed(&mut small);
    let mut large = small.grow();
    let b = extend(&mut large);
    large.reset();
    let sum = inspect(&mut large);
    drop(large);
    (if a && b { sum as u8 } else { 0 }).into()
}
