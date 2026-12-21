//! Case split covers all word counts, including zero, oversized and both
//! possible outcomes of incrementing the selected generation.
use super::*;
use std::fmt::Write;
pub(super) const COLD: &str = "module app;use buddy::Heap;use buddy::Ready;use buddy::create;use buddy::destroy;fn main()->u64 {let p=create();destroy(p);return 42;}";
const CLASSES: [&str; 4] = [
    "requires words==0usize;",
    "requires 1usize<=words;\nrequires words<=2usize;",
    "requires 3usize<=words;\nrequires words<=4usize;",
    "requires 5usize<=words;",
];
// Represent occupancy as a set of physical intervals, independent of the
// implementation's branch ordering. The whole and the pair are distinct.
const OCCUPIED: [&[u64]; 5] = [&[], &[1], &[2], &[3], &[1, 2]];
fn mode_of(mut blocks: Vec<u64>) -> usize {
    blocks.sort_unstable();
    OCCUPIED.iter().position(|&s| s == blocks).unwrap()
}
fn choice(mode: usize, class: usize) -> Option<u64> {
    let candidates: &[u64] = match class {
        1 => &[1, 2],
        2 => &[3],
        _ => &[],
    };
    candidates.iter().copied().find(|&k| {
        OCCUPIED[mode]
            .iter()
            .all(|&old| !loans::region(k).overlaps(loans::region(old)))
    })
}
pub(super) fn specialize(lib: &str, mode: usize, class: usize, saturated: bool) -> (String, u64) {
    let before = OCCUPIED[mode];
    let mut alloc = format!("{}\n", CLASSES[class]);
    let mut after = before.to_vec();
    let mut grant = 0;
    let mut changed = None;
    if let Some(k) = choice(mode, class) {
        let counter = if k == 2 { "right" } else { "left" };
        let comparison = if saturated { "==" } else { "<" };
        writeln!(alloc, "requires p.{counter}{comparison}{};", u64::MAX).unwrap();
        if !saturated {
            after.push(k);
            grant = k;
            changed = Some(counter);
        }
    }
    writeln!(alloc, "ensures p.mode=={}usize;", mode_of(after)).unwrap();
    for counter in ["left", "right"] {
        let inc = if changed == Some(counter) { "+1" } else { "" };
        writeln!(alloc, "ensures p.{counter}==old(p.{counter}){inc};").unwrap();
    }
    let mut release = format!("ensures result || p.mode=={mode}usize;\nensures !result");
    for &block in before {
        let rest = before.iter().copied().filter(|&b| b != block).collect();
        write!(release, " || p.mode=={}usize", mode_of(rest)).unwrap();
    }
    release.push_str(";\n");
    let view = match before {
        [] => "ensures len(result)==0usize;\n",
        [3] => "ensures len(result)==0usize || len(result)==4usize;\n",
        _ => "ensures len(result)==0usize || len(result)==2usize;\n",
    };
    let mut refined = lib.to_owned();
    for (name, clauses) in [
        ("allocate", alloc.as_str()),
        ("deallocate", &release),
        ("view", view),
    ] {
        let start = refined.find(&format!("pub fn {name}(")).unwrap();
        let at = start + refined[start..].find("ensures Ready(p);").unwrap();
        refined.insert_str(at, &format!("requires p.mode=={mode}usize;\n{clauses}"));
    }
    (refined, grant)
}
fn erased(v: &VerificationPreview) -> RuntimeVirProgram {
    let mut r = v.validated_unit().unwrap().as_unit().runtime.clone();
    for f in &mut r.functions {
        f.source_span = ByteSpan::empty();
        for b in &mut f.blocks {
            b.source_span = ByteSpan::empty();
            b.terminator.source_span = ByteSpan::empty();
            for (index, i) in b.instructions.iter_mut().enumerate() {
                i.source_span = ByteSpan::empty();
                // Added clauses renumber proof origins. Normalize only the
                // source-map index at this same instruction, never loan IDs.
                let origin = VirOriginId::new(index as u32);
                match &mut i.instruction {
                    VirInstruction::LoanBegin { effect, .. }
                    | VirInstruction::LoanBeginChecked { effect, .. }
                    | VirInstruction::LoanAliasShared { effect, .. }
                    | VirInstruction::LoanReborrow { effect, .. }
                    | VirInstruction::LoanEnd { effect } => effect.origin = origin,
                    VirInstruction::LoanAliasAuthority { effect, .. }
                    | VirInstruction::LoanReborrowAuthority { effect, .. }
                    | VirInstruction::LoanEndAuthority { effect } => effect.origin = origin,
                    _ => {}
                }
            }
        }
    }
    r
}
fn word(r: &ResourcePostState, start: u64) -> U64Interval {
    r.scalar_contents
        .iter()
        .find_map(|(bytes, _, v)| match v {
            AbstractValue::U64(n) if *bytes == ByteRange::new(start, start + 8).unwrap() => {
                Some(*n)
            }
            _ => None,
        })
        .unwrap()
}
fn check_grant(v: &VerificationPreview, grant: u64) {
    let (f, body) = function(v, "buddy::allocate");
    let abi = &v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .abis
        .function(f.id)
        .unwrap()
        .signature;
    let slot = abi.results()[0].parameter_slots()[0] as usize;
    for w in worlds(body) {
        let out = w
            .resources
            .iter()
            .find(|r| r.name == input_name(slot))
            .unwrap();
        let kind = word(out, 8);
        assert_eq!((kind.lower(), kind.upper()), (grant, grant));
        let stamp = word(out, 16);
        if grant == 0 {
            assert_eq!(stamp.upper(), 0);
        } else {
            let heap = w
                .resources
                .iter()
                .find(|r| r.name == input_name(0))
                .unwrap();
            assert_eq!(stamp, word(heap, if grant == 2 { 24 } else { 16 }));
            assert!(stamp.lower() > 0);
        }
    }
}
// The two possible releases in mode 4 must retire the *selected*
// half. Check each concrete exit against its proven kind assertion.
fn check_release(v: &VerificationPreview, source: &str, mode: usize) -> Result<(), (u64, u64)> {
    let body = function(v, "buddy::deallocate").1;
    let mut removed = std::collections::BTreeSet::new();
    for w in worlds(body) {
        let at = body.cfg().returns()[w.return_evidence].source_span();
        let SummaryValue::Bool(ok) = w.values[0].value else {
            panic!()
        };
        let mut rest = OCCUPIED[mode].to_vec();
        if ok == AbstractBool::True {
            let assertion = source[..at.start()].rsplit_once("assert kind==").unwrap().1;
            let k = assertion
                .split_once("usize;")
                .unwrap()
                .0
                .parse::<u64>()
                .unwrap();
            assert!(rest.contains(&k));
            removed.insert(k);
            rest.retain(|&b| b != k);
        } else {
            assert_eq!(ok, AbstractBool::False);
        }
        let expected = mode_of(rest) as u64;
        let heap = w
            .resources
            .iter()
            .find(|r| r.name == input_name(0))
            .unwrap();
        let actual = word(heap, 8).exact_value().unwrap();
        if actual != expected {
            return Err((expected, actual));
        }
    }
    assert!(removed.into_iter().eq(OCCUPIED[mode].iter().copied()));
    Ok(())
}
#[test]
fn freeing_the_other_live_half_is_a_distinct_structural_error() {
    let wrong = LIB.replace("p.mode=2usize;", "p.mode=1usize;");
    let (source, _) = specialize(&wrong, 4, 1, false);
    let v = full(&source, COLD, "app::main").verify("app").unwrap();
    assert!(v.is_checked());
    assert_eq!(check_release(&v, &source, 4), Err((2, 1)));
}
#[test]
fn all_size_classes_and_occupancies_preserve_the_partition() {
    let baseline = full(LIB, COLD, "app::main").verify("app").unwrap();
    assert!(baseline.is_checked());
    let original = erased(&baseline);
    let mut count = 0;
    for (mode, live) in OCCUPIED.iter().enumerate() {
        for class in 0..CLASSES.len() {
            for saturated in [false, true] {
                if saturated && choice(mode, class).is_none() {
                    continue;
                }
                let (source, grant) = specialize(LIB, mode, class, saturated);
                let (v, m) = measure(|| full(&source, COLD, "app::main").verify("app").unwrap());
                assert!(
                    v.is_checked(),
                    "{mode} {class} {saturated} {:?}",
                    v.outcome()
                );
                assert_eq!(erased(&v), original);
                assert!(
                    v.verification()
                        .unwrap()
                        .trust_report()
                        .entries()
                        .is_empty()
                );
                assert_eq!(m.work.link_rounds, 0);
                for name in ["buddy::allocate", "buddy::deallocate", "buddy::view"] {
                    assert_eq!(function(&v, name).1.summary().state, SummaryState::Closed);
                }
                check_grant(&v, grant);
                check_release(&v, &source, mode).unwrap();
                let mut allowed = live
                    .iter()
                    .copied()
                    .map(loans::region)
                    .collect::<std::collections::BTreeSet<_>>();
                allowed.insert(loans::region(0));
                let returned = worlds(function(&v, "buddy::view").1)
                    .map(loans::extent)
                    .collect();
                assert_eq!(allowed, returned);
                count += 1;
            }
        }
    }
    assert_eq!(count, 24);
}
