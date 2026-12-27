pub const SOURCE: &str = include_str!("pool-loop.nera");

// arguments, iterations, total allocations (including sentinel and frame),
// one-based release order, or only exact ledger accounting for larger inputs.
pub const CASES: &[(&str, usize, usize, Option<u64>)] = &[
    ("0,2,8,9,1", 0, 2, Some(12)),
    ("5,2,8,9,1", 5, 7, Some(4653217)),
    ("5,7,8,9,1", 5, 7, Some(6543217)),
    ("5,2,4,9,1", 4, 6, Some(453216)),
    ("5,2,8,3,1", 3, 4, Some(4321)),
    ("5,2,8,1,1", 5, 7, Some(4653217)),
    ("40,6,50,60,1", 40, 42, None),
];

pub fn program(args: &str) -> String {
    SOURCE.replace("process(5,2,8,9,1)", &format!("process({args})"))
}
