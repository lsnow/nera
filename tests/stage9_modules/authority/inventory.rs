//! Freeze (operation, proposition, entry), not just the number of examples.
use super::ROUTES;
use std::collections::{BTreeMap, BTreeSet};

const GOALS: &str = include_str!("goals.txt");
const EVIDENCE: &str = include_str!("evidence.txt");

// Resolve a short witness only when it names exactly one (target, test).
// The same test can be selected by several historical matrices.
fn witnesses() -> BTreeSet<&'static str> {
    let mut index = BTreeMap::<_, BTreeSet<_>>::new();
    for matrix in [
        include_str!("../../../tools/xtask/src/stage9_matrix.txt"),
        include_str!("../../../tools/xtask/src/intrusive_matrix.txt"),
        include_str!("../../../tools/xtask/src/stage9r_matrix.txt"),
        include_str!("../../../tools/xtask/src/stage9rii_matrix.txt"),
        // These four tests are not entries in the older matrices.
        "III1 intrusive splice_tests::splice_a_structurally_valid_different_partition_is_not_the_advertised_splice\n\
         III1 intrusive splice_tests::splice_both_folds_require_the_original_owners_and_current_links\n\
         III1 stage9_modules authority::claim::copied_coordinates_do_not_express_the_five_linear_debts\n\
         III1 stage9_modules authority::claim::independent_claim_declaration_stops_before_verification",
    ] {
        for line in matrix.lines() {
            let (_, identity) = line.split_once(' ').unwrap();
            let (_, name) = identity.split_once(' ').unwrap();
            index
                .entry(name.rsplit("::").next().unwrap())
                .or_default()
                .insert(identity);
        }
    }
    let mut suites = BTreeSet::new();
    let mut seen = BTreeSet::new();
    for line in EVIDENCE.lines().skip(1) {
        let mut fields = line.split_whitespace();
        assert!(suites.insert(fields.next().unwrap()));
        let tests: Vec<_> = fields.collect();
        assert_eq!(tests.len(), 3);
        assert_eq!(tests.iter().collect::<BTreeSet<_>>().len(), 3);
        for test in tests {
            let ids = index.get(test).unwrap_or_else(|| panic!("missing: {test}"));
            assert_eq!(ids.len(), 1, "ambiguous: {test}");
            seen.extend(ids.iter().copied());
        }
    }
    assert_eq!((suites.len(), seen.len()), (36, 95));
    for test in &seen {
        eprintln!("evidence {test}");
    }
    suites
}

#[test]
fn each_judgment_has_a_unique_key_and_paired_boundaries() {
    eprintln!(
        "baseline: {:?}, {:?}",
        nera::CompilerVersions::CURRENT,
        nera::CfgAnalysisConfig::default()
    );
    let mut ops = BTreeMap::new();
    for line in ROUTES.lines().skip(1) {
        let row: Vec<_> = line.split_whitespace().collect();
        assert_eq!(row.len(), 9);
        assert!(ops.insert(row[0], (row[1], row[7] != "0")).is_none());
    }
    let legacy: BTreeMap<_, _> = include_str!("../dispositions.txt")
        .lines()
        .skip(1)
        .map(|l| {
            let mut parts = l.split_whitespace();
            (parts.next().unwrap(), parts.next().unwrap())
        })
        .collect();
    assert_eq!(legacy.len(), 49);
    for (op, sites) in &legacy {
        assert_eq!(ops[op].0, *sites);
    }
    let computations = ["batch::process", "index::lookup", "sharing::read"];
    assert_eq!(ops.len(), legacy.len() + computations.len());
    for name in computations {
        assert!(ops[name].1 && !legacy.contains_key(name));
    }

    let mut suites = BTreeSet::new();
    let mut keys = BTreeSet::new();
    for line in GOALS.lines().skip(1) {
        let row: Vec<_> = line.split_whitespace().collect();
        let [
            scope,
            property,
            entry,
            _,
            verdict,
            publish,
            _,
            _,
            _,
            replacement,
            suite,
        ] = row[..]
        else {
            panic!("incomplete: {line}")
        };
        assert!(replacement.starts_with("III."));
        assert_eq!(scope.starts_with("gap:"), verdict == "none");
        assert_eq!(
            scope.starts_with("gap:") || verdict == "declare_predicates",
            publish == "none"
        );
        suites.insert(suite);
        for pattern in scope.split(',') {
            if pattern.starts_with("local:") || pattern.starts_with("gap:") {
                assert!(keys.insert((pattern, property, entry)));
                continue;
            }
            let start = keys.len();
            for (&op, &(_, required)) in &ops {
                let matches = match pattern {
                    "@all" => true,
                    "@required" => required,
                    "@calc" => computations.contains(&op),
                    p => p
                        .strip_suffix('*')
                        .map_or(p == op, |prefix| op.starts_with(prefix)),
                };
                if matches {
                    assert!(keys.insert((op, property, entry)), "duplicate: {op} {line}");
                }
            }
            assert!(keys.len() > start, "unmatched {pattern}");
        }
    }
    assert_eq!(suites, witnesses());
    assert_eq!(keys.len(), 377);
}
