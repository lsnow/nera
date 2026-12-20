//! Focused audit samples, not a replacement for check-rust or proof evidence.
use std::{
    collections::{BTreeMap, BTreeSet},
    error::Error,
    path::Path,
    process::Command,
};

const MATRIX: &str = include_str!("stage8_matrix.txt");
const ROWS: &str = "A1 A2 A3 B1 B2 B3 C1 C2 D1 D2 D3 D4 D5 E1 E2 E3 F1 F2 G1";
// Cargo target -> fully qualified libtest name -> audit row.
type Plan<'a> = BTreeMap<&'a str, BTreeMap<&'a str, &'a str>>;

fn plan(matrix: &str) -> Result<Plan<'_>, String> {
    let mut plan = Plan::new();
    let mut missing = ROWS.split_whitespace().collect::<BTreeSet<_>>();
    for line in matrix.lines() {
        let mut fields = line.split_whitespace();
        let (Some(row), Some(target), Some(name), None) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            return Err(format!("invalid audit row: {line}"));
        };
        if !ROWS.split_whitespace().any(|id| id == row)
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
    let passed = output
        .lines()
        .filter_map(|line| line.strip_prefix("test ")?.strip_suffix(" ... ok"))
        .collect::<BTreeSet<_>>();
    for (name, row) in tests {
        if !passed.contains(name) {
            return Err(format!("{row}: no passing result for {target}/{name}"));
        }
    }
    Ok(())
}

pub(super) fn run(root: &Path) -> Result<(), Box<dyn Error>> {
    super::require_native_acceptance_host()?;
    let plan = plan(MATRIX)?;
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
        "Stage 8 audit samples: {} rows, {} targets, {count} passed (not full acceptance)",
        ROWS.split_whitespace().count(),
        plan.len()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn inventory_rejects_duplicates_missing_rows_and_unknown_ids() {
        let catalog = plan(MATRIX).unwrap();
        assert!(catalog.contains_key("native_acceptance") && catalog.contains_key("lib"));
        assert!(plan(&format!("{MATRIX}{MATRIX}")).is_err());
        assert!(
            plan(
                &MATRIX
                    .lines()
                    .filter(|l| !l.starts_with("D4 "))
                    .collect::<Vec<_>>()
                    .join("\n")
            )
            .is_err()
        );
        assert!(plan(&format!("{MATRIX}\nX1 lib other")).is_err());
    }
    #[test]
    fn success_requires_every_exact_test_not_a_substring_or_an_ignored_case() {
        let expected = BTreeMap::from([("a::x", "A1"), ("b::x", "A2")]);
        for other in [
            "",
            "test b::xy ... ok",
            "test b::x ... ignored",
            "test a::x ... ok",
        ] {
            assert!(
                check_results("lib", &expected, &format!("test a::x ... ok\n{other}")).is_err()
            );
        }
        check_results("lib", &expected, "test b::x ... ok\ntest a::x ... ok\n").unwrap();
    }
}
