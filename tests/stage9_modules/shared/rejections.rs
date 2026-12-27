use super::*;

fn reject(old: &str, new: &str, reason: F) {
    let text = DAG.replacen(old, new, 1);
    assert_ne!(text, DAG);
    let v = checked(&text);
    assert_eq!(run(&v, &spec(false)), Err(reason), "{old} => {new}");
    assert!(v.is_checked());
}
#[test]
fn the_whole_guard_is_checked_even_when_actual_counts_are_small() {
    reject("if n>=limit", "let wrapped=n+1; if n>=limit", F::Overflow);
    reject(
        "if n>=limit {return 0;}",
        "if n>=limit {let wrapped=n+1; return 0;}",
        F::Overflow,
    );
    for (old, new) in [
        ("if n>=limit", "if n==limit"),
        (
            "if n>=limit {return 0;}\n    return n+1;",
            "let wrapped=n+1; if n>=limit {return 0;} return wrapped;",
        ),
    ] {
        let v = preview(&DAG.replace(old, new));
        assert!(!v.is_checked());
        assert_eq!(run(&v, &spec(false)), Err(F::Unsupported));
    }
    reject(
        "if n>=limit {return 0;}",
        "if n>=limit {return 0;} if n==18446744073709551614 {return 0;}",
        F::Guard,
    );
    reject(
        "reserve(d.refs,18446744073709551615)",
        "reserve(d.refs,4)",
        F::Guard,
    );
    reject("assert up!=0;", "", F::Guard);
    reject(
        "assert denied==0;",
        "assert denied==0; let forged=alloc<Handle>(1); forged.to=pd; free(forged);",
        F::Schema,
    );
}
#[test]
fn no_missing_or_forged_update_even_when_the_next_snapshot_is_correct() {
    // A later constant can fool a final count comparison, not SSA replay.
    reject("d.refs=up;", "d.refs=2;", F::Count);
    reject(
        "d.refs=up; let first=alloc<Handle>(1); first.to=x;",
        "let first=alloc<Handle>(1); first.to=x; d.refs=2;",
        F::Boundary,
    );
    reject("d.refs=z1;", "d.refs=2;", F::Count);
    reject(
        "d.refs=z1; assert z1!=0;",
        "assert z1!=0; d.refs=2;",
        F::Boundary,
    );
    for update in ["d.refs=up;", "d.refs=z1;"] {
        let v = preview(&DAG.replace(update, ""));
        assert!(!v.is_checked());
        assert_eq!(run(&v, &spec(false)), Err(F::Unsupported));
    }
    reject("assert n1>0;", "", F::Guard);
    reject(
        "d.refs=z1; assert z1!=0;",
        "d.refs=z1; assert z1!=0; d.refs=0; d.refs=2;",
        F::Boundary,
    );
    reject("let oldD=d;", "let opened=d; let oldD=opened;", F::Reclaim);
    reject(
        "let oldA=a;",
        "let oldA=a; let nested=reserve(1,2);",
        F::Boundary,
    );
    let (start, rest) = DAG
        .split_once("    assert right.to==pc; assert c.left==pd;")
        .unwrap();
    let (_, helper) = rest.split_once("fn reserve").unwrap();
    let text = format!(
        "{start}    free(d); free(right); free(c); free(ext); return seen;\n}}\nfn reserve{helper}"
    );
    let v = checked(&text);
    assert_eq!(run(&v, &spec(false)), Err(F::Reclaim));
}
#[test]
fn raw_aliases_do_not_transfer_or_mint_a_duty() {
    reject("first.to=x;", "first.to=pd;", F::Transfer);
    reject("second.to=y;", "second.to=x;", F::Transfer);
    reject("l.left=first.to;", "l.left=second.to;", F::Path);
    reject("r.left=second.to;", "r.left=ext.to;", F::Path);
    reject("let b=l;", "let b=l; b.value=7;", F::Boundary);
    reject("let c=r;", "let c=r; c.left=pc; c.left=pd;", F::Boundary);
    reject(
        "let answer=*view;",
        "let saved=*view; let answer=42;",
        F::Return,
    );
    reject("return answer;", "return still;", F::Return);
}
#[test]
fn stale_names_cross_instance_substitution_and_escaping_credentials_are_rejected() {
    let v = checked(DAG);
    let mut s = spec(false);
    s.operations[5] = make(7, Some(1), None);
    assert_eq!(run(&v, &s), Err(F::Inactive(1)));
    let mut s = spec(false);
    s.operations[9] = Release(3); // b's old handle was surrendered to A
    assert_eq!(run(&v, &s), Err(F::Inactive(3)));
    let mut s = spec(false);
    s.operations[9] = Release(7); // c and b have equal counts and payloads
    assert_eq!(run(&v, &s), Err(F::Path));
    let mut s = spec(false);
    s.operations[11] = Release(8);
    assert_eq!(run(&v, &s), Err(F::Inactive(8)));
    let mut s = spec(false);
    s.operations.pop();
    assert_eq!(run(&v, &s), Err(F::Outstanding));
    let mut s = spec(false);
    s.operations.push(Release(0));
    assert_eq!(run(&v, &s), Err(F::Inactive(0)));
    let mut s = spec(false);
    s.links[1] = s.links[0];
    assert_eq!(run(&v, &s), Err(F::Schema));
    assert_eq!(
        run(&checked(&sample::reversed()), &spec(false)),
        Err(F::Path)
    );
}
#[test]
fn an_active_payload_view_and_a_second_release_fail_ordinary_verification() {
    use nera::verifier::{ObligationStatus, ResourceObligationKind as Kind};
    for (new, loan) in [
        (
            "let active=&oldD.value; free(oldD); let tooLate=*active;",
            true,
        ),
        ("free(oldD); free(oldD);", false),
    ] {
        let v = preview(&DAG.replace("free(oldD);", new));
        assert!(!v.is_checked());
        assert!(v.diagnostics().unwrap().iter().any(|d| {
            let DiagnosticCheck::Resource(o) = d.check() else {
                return false;
            };
            d.status() == ObligationStatus::Refuted
                && match o.kind() {
                    Kind::PermissionAvailable { .. } => !loan,
                    Kind::LoanCompatible { .. } => loan,
                    _ => false,
                }
        }));
        assert_eq!(run(&v, &spec(false)), Err(F::Unsupported));
    }
}
