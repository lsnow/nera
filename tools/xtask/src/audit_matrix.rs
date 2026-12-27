//! Focused audit samples, not a replacement for check-rust or proof evidence.
use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    path::Path,
    process::Command,
};

pub(super) struct Matrix {
    label: &'static str,
    rows: &'static str,
    probes: &'static str,
}

pub(super) const STAGE8: Matrix = Matrix {
    label: "Stage 8",
    rows: "A1 A2 A3 B1 B2 B3 C1 C2 D1 D2 D3 D4 D5 E1 E2 E3 F1 F2 G1",
    probes: include_str!("stage8_matrix.txt"),
};
pub(super) const INTRUSIVE: Matrix = Matrix {
    label: "Stage 9.4",
    rows: "L1 L2 L3 L4 L5 L6 P1 P2 P3 A1 A2 T1 T2 T3 F1 E1",
    probes: include_str!("intrusive_matrix.txt"),
};
pub(super) const STAGE9: Matrix = Matrix {
    label: "Stage 9",
    rows: "A1 A2 P1 P2 B1 B2 L1 L2 F1 G1 G2 R1 R2 M1 M2 M3",
    probes: include_str!("stage9_matrix.txt"),
};
pub(super) const STAGE9R: Matrix = Matrix {
    label: "Stage 9.R",
    rows: "R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11 R12",
    probes: include_str!("stage9r_matrix.txt"),
};
pub(super) const STAGE9RII: Matrix = Matrix {
    label: "Stage 9.R.II",
    rows: "II1 II2 II3 II4 II5 II6 II7 II8 II9 II10 II11 II12",
    probes: include_str!("stage9rii_matrix.txt"),
};
// Cargo target -> fully qualified libtest name -> audit row.
type Plan<'a> = BTreeMap<&'a str, BTreeMap<&'a str, &'a str>>;

fn plan<'a>(rows: &str, matrix: &'a str) -> Result<Plan<'a>, String> {
    let mut plan = Plan::new();
    let mut missing = rows.split_whitespace().collect::<BTreeSet<_>>();
    for line in matrix.lines() {
        let mut fields = line.split_whitespace();
        let (Some(row), Some(target), Some(name), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid audit row: {line}"));
        };
        if !rows.split_whitespace().any(|id| id == row)
            || target.starts_with('-')
            || name.starts_with('-')
        {
            return Err(format!("unknown row or invalid test: {line}"));
        }
        missing.remove(row);
        if plan.entry(target).or_default().insert(name, row).is_some() {
            return Err(format!("duplicate audit probe: {target}/{name}"));
        }
    }
    if !missing.is_empty() {
        return Err(format!("missing audit rows: {missing:?}"));
    }
    Ok(plan)
}

// A successful cargo status also covers zero matches and ignored tests.
// Require each exact identity in the named target's ordinary libtest output.
fn check_results(target: &str, tests: &BTreeMap<&str, &str>, output: &str) -> Result<(), String> {
    let mut passed = BTreeSet::new();
    for (name, result) in output
        .lines()
        .filter_map(|line| line.strip_prefix("test ")?.split_once(" ... "))
    {
        if result != "ok" || !tests.contains_key(name) || !passed.insert(name) {
            return Err(format!(
                "unexpected or duplicate result for {target}/{name}: {result}"
            ));
        }
    }
    for (name, row) in tests {
        if !passed.contains(name) {
            return Err(format!("{row}: no passing result for {target}/{name}"));
        }
    }
    Ok(())
}

pub(super) fn run(root: &Path, matrix: Matrix) -> Result<(), Box<dyn Error>> {
    super::require_native_acceptance_host()?;
    let plan = plan(matrix.rows, matrix.probes)?;
    let mut count = 0;
    for (target, tests) in &plan {
        let mut cmd = Command::new("cargo");
        cmd.current_dir(root).args(["test", "--quiet"]);
        if *target == "lib" {
            cmd.arg("--lib");
        } else {
            cmd.args(["--test", target]);
        }
        let output = cmd
            .args([
                "--",
                "--exact",
                "--format",
                "pretty",
                "--color",
                "never",
                "--test-threads=1",
            ])
            .args(tests.keys())
            .output()?;
        let stdout = String::from_utf8_lossy(&output.stdout);
        eprint!("{}", String::from_utf8_lossy(&output.stderr));
        if !output.status.success() {
            return Err(format!("{target} failed ({}):\n{stdout}", output.status).into());
        }
        check_results(target, tests, &stdout)?;
        for (name, row) in tests {
            println!("{row} {target} {name} ... ok");
        }
        count += tests.len();
    }
    println!(
        "{} audit samples: {} rows, {} targets, {count} passed (not full acceptance)",
        matrix.label,
        matrix.rows.split_whitespace().count(),
        plan.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inventory_rejects_duplicates_missing_rows_and_unknown_ids() {
        for Matrix { rows, probes, .. } in [STAGE8, INTRUSIVE, STAGE9, STAGE9R, STAGE9RII] {
            let catalog = plan(rows, probes).unwrap();
            assert!(catalog.contains_key("native_acceptance") && catalog.contains_key("lib"));
            assert!(plan(rows, &format!("{probes}{probes}")).is_err());
            let first = rows.split_whitespace().next().unwrap();
            let missing = probes
                .lines()
                .filter(|l| l.split_whitespace().next() != Some(first))
                .collect::<Vec<_>>()
                .join("\n");
            assert!(plan(rows, &missing).is_err());
            assert!(plan(rows, &format!("{probes}\nX1 lib other")).is_err());
        }
    }
    #[test]
    fn composition_inventory_keeps_every_rows_positive_and_negative_probes() {
        let catalog = plan(STAGE9RII.rows, STAGE9RII.probes).unwrap();
        let counts = STAGE9RII
            .rows
            .split_whitespace()
            .map(|row| {
                catalog
                    .values()
                    .flat_map(|tests| tests.values())
                    .filter(|&&r| r == row)
                    .count()
            })
            .collect::<Vec<_>>();
        assert_eq!(counts, [8, 9, 6, 8, 7, 7, 8, 7, 8, 9, 14, 9]);
    }
    #[test]
    fn stage9_probes_are_in_both_the_contract_and_loop_unions() {
        // The loop gate extends these commands, not a parallel list.
        let commands = crate::contracts::test_commands();
        for matrix in [INTRUSIVE, STAGE9, STAGE9R, STAGE9RII] {
            for (target, tests) in plan(matrix.rows, matrix.probes).unwrap() {
                let command = match target {
                    "lib" => &commands[0],
                    "native_acceptance" => &commands[2],
                    _ => {
                        assert!(
                            commands[1].windows(2).any(|w| w == ["--test", target]),
                            "{target}"
                        );
                        continue;
                    }
                };
                let filters = &command[command.iter().position(|s| *s == "--").unwrap() + 1..];
                for name in tests.keys() {
                    assert!(
                        filters.iter().any(|filter| name.contains(filter)),
                        "{target}/{name}"
                    );
                }
            }
        }
    }
    #[test]
    fn success_requires_every_exact_test_not_a_substring_or_an_ignored_case() {
        let expected = BTreeMap::from([("a::x", "A1"), ("b::x", "A2")]);
        for other in [
            "",
            "test b::xy ... ok",
            "test b::x ... ignored",
            "test b::x ... ok\ntest b::x ... ok",
            "test b::x ... ignored\ntest b::x ... ok",
            "test b::x ... ok\ntest c::x ... ok",
            "test a::x ... ok",
        ] {
            assert!(
                check_results("lib", &expected, &format!("test a::x ... ok\n{other}")).is_err()
            );
        }
        check_results("lib", &expected, "test b::x ... ok\ntest a::x ... ok\n").unwrap();
    }
}
