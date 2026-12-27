use super::*;

#[test]
fn a_non_head_deletion_repairs_the_predecessor_not_the_head() {
    let mut s = spec();
    s.actions.truncate(4);
    s.actions.extend([Remove(0), Remove(5), Destroy]);
    s.capacity = Range { min: 1, max: 4 };
    s.query = Range {
        min: 0,
        max: u64::MAX,
    };
    let src = sample::interior();
    let report = run(&checked(&src), &s).unwrap();
    assert!(report.migrations.is_empty());
    assert_eq!(report.released.len(), 3);
    assert_eq!(
        run(
            &checked(&src.replace("b.link=a.link;", "old[0]=a.link;")),
            &s
        ),
        Err(F::Link)
    );
}

#[test]
fn a_loan_through_retirement_and_uninitialized_bucket_reads_fail_before_the_index_proof() {
    use nera::verifier::{ObligationStatus, ResourceObligationKind as Kind};
    for (old, new, loan) in [
        (
            "free(old);",
            "let view=&old[0]; free(old); let read=*view;",
            true,
        ),
        ("mid[1]=nil;", "", false),
    ] {
        let v = preview(&TABLE.replace(old, new));
        assert!(!v.is_checked());
        assert!(
            v.diagnostics().unwrap().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.status() == ObligationStatus::Refuted
                    && match o.kind() {
                        Kind::LoanCompatible { .. } => loan,
                        Kind::ObjectValueBytesInitialized { .. }
                        | Kind::MemoryInitialized { .. } => !loan,
                        _ => false,
                    }
            }),
            "{:?}",
            v.diagnostics()
        );
        assert_eq!(run(&v, &spec()), Err(F::Unsupported));
    }
}

#[test]
fn one_wrong_arm_even_for_an_unselected_key_or_unexecuted_bucket_invalidates_the_cut() {
    for (old, new, want) in [
        // Zero never takes this fallback in the main execution. A universal
        // step cannot identify the opaque destination tail with null.
        (
            "a.link=mid[0]; mid[0]=head;",
            "a.link=nil; mid[0]=head;",
            F::Link,
        ),
        ("mid[k]=head;", "mid[0]=head;", F::Link),
        ("old[i]=a.link;", "old[i]=b.link;", F::Link),
        ("old[i]=a.link;", "old[i]=a.link; old[i]=nil;", F::Link),
        ("mid[k]=head;", "mid[k]=pb;", F::Link),
        ("mid[k]=head;", "mid[k]=head; mid[k]=head;", F::Link),
        ("mid[j]=b.link;", "mid[j]=b.link; j=j+1usize;", F::Backedge),
        ("i=i+1usize;", "i=i+2usize;", F::Capacity),
        ("mid[7]=nil;", "mid[7]=pa;", F::Prefix),
    ] {
        let src = TABLE.replacen(old, new, 1);
        assert_ne!(src, TABLE);
        let v = checked(&src);
        assert_eq!(run(&v, &spec()), Err(want), "{old} -> {new}");
        assert!(v.is_checked());
    }
}

#[test]
fn a_wrapping_size_calculation_or_wrong_lookup_is_not_repaired_by_a_good_client() {
    let early = TABLE.replace("if n==0usize", "let bytes=n+n; if n==0usize");
    let v = checked(&early);
    let mut s = spec();
    s.actions.clear();
    s.capacity = Range {
        min: 5,
        max: u64::MAX,
    };
    assert_eq!(run(&v, &s), Err(F::Overflow));
    assert!(run(&v, &spec()).is_ok());
    for (old, new, want) in [
        ("a.value=42;", "a.value=23;", F::Link),
        (
            "let mut cursor=last[at];",
            "let mut cursor=last[0];",
            F::Link,
        ),
        ("return answer;", "return 23;", F::Return),
        (
            "if b.key!=42usize { probe=b.link; }",
            "if b.key!=42usize { probe=nil; }",
            F::Link,
        ),
    ] {
        let v = checked(&TABLE.replace(old, new));
        let mut s = spec();
        s.query = one(5);
        if old.starts_with("if b.key") {
            s.capacity = one(1);
        }
        assert_eq!(run(&v, &s), Err(want), "{old}");
    }
}
