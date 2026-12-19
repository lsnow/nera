//! Identical executable statements and byte offsets for proof and native tests.
pub const BASE: &str = include_str!("../../spec/cases/verify/loop-arena-initialize.nera");

pub fn variants() -> [String; 3] {
    // A local prefix uses the actual initialized left sentinel, never arbitrary bytes.
    let lower = "invariant 1usize <= i;";
    let local = BASE
        .replace(lower, &" ".repeat(lower.len()))
        .replace("1usize..i", "0usize..i");
    let mut inferred = BASE.to_owned();
    for line in BASE
        .lines()
        .filter(|l| l.trim_start().starts_with("invariant "))
    {
        inferred = inferred.replace(line, &" ".repeat(line.len()));
    }
    [BASE.to_owned(), local, inferred]
}
