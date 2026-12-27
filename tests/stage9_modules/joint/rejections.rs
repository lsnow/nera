use super::*;

#[test]
fn free_needs_the_original_token_and_no_outstanding_reader() {
    use nera::verifier::{ObligationStatus, ResourceObligationKind as Kind};
    for (new, loan) in [
        ("free(c); free(c);", false),
        ("let view=&c.value; free(c); let saved=*view;", true),
    ] {
        let v = preview(&MAIN.replace("free(c);", new));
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
        assert_eq!(run(&v, &spec()), Err(F::Unsupported));
    }
}

#[test]
fn a_correct_final_answer_does_not_excuse_an_extra_write_or_a_dangling_bucket() {
    for (old, new, reason) in [
        ("b.bucket=a.bucket;", "b.bucket=pa;", F::Link),
        (
            "heads[1]=c.bucket; b.next=nil; c.prev=nil; e8[1]=pb;\n    free(c);",
            "let skipped=c.bucket; b.next=nil; c.prev=nil; e8[1]=pb; free(c); heads[1]=skipped;",
            F::Link,
        ),
        (
            "b.prev=nil; b.next=pc;",
            "b.prev=nil; b.next=pc; b.bucket=nil; b.bucket=pa;",
            F::Patch,
        ),
        ("let e5=e4;", "b.prev=nil; let e5=e4;", F::Link),
        ("c.next=pa; a.prev=pc;", "c.next=pa; a.prev=pb;", F::Patch),
        ("e10[0]=nil; e10[1]=nil;", "", F::Membership),
        (
            "e10[1]=nil;\n    free(b);",
            "free(b); e10[1]=nil;",
            F::Membership,
        ),
        ("c.value=42;", "c.value=30;", F::Link),
        ("answer=f.value;", "let same=f.value; answer=42;", F::Return),
    ] {
        let src = MAIN.replacen(old, new, 1);
        assert_ne!(src, MAIN);
        let v = checked(&src);
        assert_eq!(run(&v, &spec()), Err(reason), "{old} -> {new}");
        assert!(v.is_checked());
    }
}

#[test]
fn an_equally_valued_but_more_recent_victim_can_be_safely_removed_not_evicted() {
    // d and c have the same payload. Swap the two complete removals and
    // repair all links. This is a valid remove(d); evict(), not evict(); remove(d).
    let (start, rest) = MAIN.split_once("    assert e8[1]==pc;").unwrap();
    let (_, end) = rest.split_once("    let e10=e9;").unwrap();
    let src = format!(
        "{start}{}\n    let e10=e9;{end}",
        r#"    assert heads[0]==pd; assert d.key==9usize;
    heads[0]=d.bucket; d.bucket=nil;
    b.prev=nil; d.next=nil; e8[0]=pb; free(d);
    let e9=e8;
    assert e9[1]==pc; assert heads[1]==pc; assert c.key==1usize;
    heads[1]=c.bucket; b.next=nil; c.prev=nil; e9[1]=pb; free(c);"#
    );
    let v = checked(&src);
    let mut s = spec();
    assert_eq!(run(&v, &s), Err(F::Link));
    s.operations.swap(8, 9);
    let r = run(&v, &s).unwrap();
    assert_eq!(r.closed[8].entries[&9], (r.released[1], 42));
    assert_eq!(r.closed[8].entries[&1], (r.released[2], 42));
    assert_eq!(r.closed[9].order.last(), Some(&r.released[2]));
}

#[test]
fn a_seal_or_early_exit_cannot_cross_an_open_order_patch() {
    let crossed = MAIN.replacen("e3[0]=pb;\n    let e4=e3;", "let e4=e3; e4[0]=pb;", 1);
    assert_eq!(run(&checked(&crossed), &spec()), Err(F::Boundary));
    let early = MAIN.replacen(
        "c.next=pa; a.prev=pc;",
        "c.next=pa; if query==9usize { return 42; } a.prev=pc;",
        1,
    );
    let v = checked(&early);
    let mut s = spec();
    assert!(run(&v, &s).is_ok());
    s.query = Range { min: 9, max: 9 };
    assert_eq!(run(&v, &s), Err(F::Boundary));
    s.query = Range { min: 8, max: 10 };
    assert_eq!(run(&v, &s), Err(F::Split));
}

#[test]
fn unrecognized_effects_do_not_inherit_a_closed_predecessor() {
    let call = MAIN.replacen(
        "c.next=pa; a.prev=pc;",
        "c.next=pa; let mid=identity(1); a.prev=pc;",
        1,
    ) + "\nfn identity(n:u64)->u64 { return n; }\n";
    assert_eq!(run(&checked(&call), &spec()), Err(F::Unsupported));
    let cycle = MAIN.replacen(
        "c.next=pa; a.prev=pc;",
        "c.next=pa; let mut i=0; while i<1 { i=i+1; } a.prev=pc;",
        1,
    );
    assert_eq!(run(&checked(&cycle), &spec()), Err(F::Unsupported));
}

#[test]
fn capacity_domain_hooks_and_all_expected_operations_are_independent_demands() {
    let v = checked(MAIN);
    let s = spec();
    for (min, max) in [(0, 0), (2, u64::MAX)] {
        let r = run(
            &v,
            &Spec {
                query: Range { min, max },
                ..s.clone()
            },
        )
        .unwrap();
        assert_eq!(r.logic_steps, 2720);
        assert_eq!(r.answer, None);
        assert_eq!(r.closed[12].pool, r.closed[13].pool);
    }
    for (bad, reason) in [
        (
            Spec {
                next: s.prev,
                ..s.clone()
            },
            F::Schema,
        ),
        (
            Spec {
                prev: s.index.link,
                ..s.clone()
            },
            F::Schema,
        ),
        (
            Spec {
                buckets: 0,
                ..s.clone()
            },
            F::Capacity,
        ),
        (
            Spec {
                buckets: 1,
                ..s.clone()
            },
            F::Schema,
        ),
        (
            Spec {
                limit: 4,
                ..s.clone()
            },
            F::Release,
        ),
        (
            Spec {
                operations: vec![Remove(9), Destroy],
                ..s.clone()
            },
            F::Missing,
        ),
        (
            Spec {
                operations: vec![Put(0, 10), Destroy],
                ..s.clone()
            },
            F::Release,
        ),
        (
            Spec {
                operations: vec![Clear],
                ..s.clone()
            },
            F::Boundary,
        ),
        (
            Spec {
                operations: vec![Query, Query, Destroy],
                ..s.clone()
            },
            F::Duplicate,
        ),
    ] {
        assert_eq!(run(&v, &bad), Err(reason), "{bad:?}");
    }
}
