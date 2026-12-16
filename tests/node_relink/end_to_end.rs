//! N05: process exit policy and execution are independent of resource proof.
use super::cli_process::{Fixture, run};
use super::{APP, FRAME, LOCAL, NODES, OWNERSHIP, REPLACE, WINDOW, fixture, without_assertions};

fn verify(f: &Fixture, args: &[&str], checked: bool) -> String {
    let result = run(f.command().arg("verify").args(args));
    let text = String::from_utf8(result.stdout).unwrap();
    assert_eq!(result.status.code(), Some(i32::from(!checked)), "{text}");
    let outcome = if checked { "Checked" } else { "Unproved" };
    assert_eq!(
        text.lines().next(),
        Some(format!("verification preview (experimental): {outcome}").as_str())
    );
    assert!(text.lines().any(|line| line == "explicit trust entries: 0"));
    text
}

fn execute(f: &Fixture, args: &[&str], value: u64) {
    let result = run(f.command().arg("run").args(args));
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("executed (unverified)"), "{text}");
    let expected = format!("return: {value}");
    assert!(text.lines().any(|line| line == expected), "{text}");
}

#[test]
fn n05_local_programs_and_opaque_modules_pass_verify_and_run_separately() {
    let f = Fixture::new();
    for (name, source, value) in [
        ("node-relink.nera", LOCAL, 42),
        ("node-relink-replace.nera", REPLACE, 42),
        ("node-relink-frame.nera", FRAME, 42),
        ("node-window.nera", WINDOW, 42),
        ("node-relink-ownership.nera", OWNERSHIP, 43),
        (
            "node-lifetime.nera",
            include_str!("../../spec/cases/verify/node-lifetime.nera"),
            42,
        ),
    ] {
        f.file(name, source);
        let text = verify(&f, &[name], true);
        assert!(text.contains("Refuted=0 Unknown=0"), "{name}: {text}");
        execute(&f, &[name], value);
    }
    f.file("nodes.nera", NODES);
    f.file("forward.nera", fixture::FORWARD);
    f.file("app.nera", APP);
    let args = [
        "--module",
        "nodes=nodes.nera",
        "--module",
        "forward=forward.nera",
        "--module",
        "app=app.nera",
        "--entry",
        "app::main",
    ];
    let text = verify(&f, &args, true);
    assert!(text.contains("summaries: Closed=13 Candidate=0 Unknown=0"));
    assert!(
        text.contains("`forward::detach`: 6 checked at all callers; not a standalone contract")
    );
    execute(&f, &args, 42);

    // A caller cannot free the transferred item through its old local.
    f.file(
        "app.nera",
        APP.replace("let parts=", "free(item); let parts="),
    );
    let text = verify(&f, &args, false);
    assert!(text.contains("[CFG/Refuted] permission is available"));
    assert!(text.contains("app.nera:") && text.contains("free(item); let parts="));
}

#[test]
fn n05_equal_execution_results_do_not_certify_the_same_links() {
    let f = Fixture::new();
    let args = ["without-checks.nera"];
    let plain = without_assertions(REPLACE);
    f.file(args[0], &plain);
    verify(&f, &args, true);
    execute(&f, &args, 42);
    // No runtime assertions: missing the back link changes neither the sum
    // nor cleanup. The structural fold must still fail at the correct site.
    let broken = plain.replace("left.next=x; right.prev=x;", "left.next=x;");
    assert_ne!(plain, broken);
    f.file(args[0], broken);
    let text = verify(&f, &args, false);
    assert!(text.contains("[CFG/Unknown] predicate resource effect"));
    assert!(text.contains("fold Chain(right,end,item,b);"));
    execute(&f, &args, 42);
}
