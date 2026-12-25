mod core;
use core::create;

fn main() -> std::process::ExitCode {
    let mut p = create();
    let a = p.take(11);
    let b = p.take(30);
    let returned = p.put(a);
    let duplicate = p.put(a);
    let c = p.take(12);
    let stale = p.put(a);
    let expired = p.get(a);
    let total = p.get(b) + p.get(c);
    drop(p);
    let ok = returned
        && !duplicate
        && !stale
        && expired == 0
        && a.slot == c.slot
        && a.generation < c.generation;
    (if ok { total as u8 } else { 0 }).into()
}
