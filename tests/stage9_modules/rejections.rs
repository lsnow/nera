use super::*;
use ResourceObligationKind as K;

fn pool_client(body: &str) -> String {
    let imports = CLIENT.split_once("fn main").unwrap().0;
    format!("{imports}fn main()->u64 {{let p=create();let a=take(&mut *p,42);{body}}}")
}
fn failed(src: &str, signed: &VerifiedProvider) -> CallerError {
    app(src).verify_caller("app", &[signed.root()]).unwrap_err()
}
fn check(src: &str, signed: &VerifiedProvider, site: &str, expected: fn(K) -> bool) {
    let err = failed(src, signed);
    let CallerError::Unproved(ref ds) = err else {
        panic!("{err:?}")
    };
    let at = src.find(site).unwrap();
    assert!(
        ds.iter().any(|d| d.source_span().start() == at
            && matches!(d.check(), DiagnosticCheck::Resource(o) if expected(o.kind()))),
        "{site} at {at}: {} diagnostics, first at {:?}",
        ds.len(),
        ds.first().map(|d| d.source_span())
    );
}

#[test]
fn a_coordinate_is_not_an_owner_and_neither_call_in_a_sum_is_erased() {
    let signed = provider("pool", POOL);
    let use_after = pool_client("destroy(p);let n=get(&mut *p,a);return n;");
    let failure = app(&use_after)
        .verify_caller_detailed("app", &[signed.root()])
        .unwrap_err();
    assert!(matches!(
        failure.error,
        CallerError::Unsupported("data operation requires a live receiver")
    ));
    assert_eq!(
        failure.diagnostic.primary.unwrap().start(),
        use_after.rfind("&mut *p").unwrap()
    );
    for (body, expected) in [
        (
            "let n=get(&mut *a,a);destroy(p);return n;",
            "expected exclusive reborrow of a sealed resource",
        ),
        (
            "let n=get(&mut *p,a)+get(&mut *p);destroy(p);return n;",
            "wrong data operation arity",
        ),
        (
            "let n=get(&mut *p,a)+get(&mut *p,take(&mut *p,1));destroy(p);return n;",
            "expected a plain data argument",
        ),
        (
            "let address=a.origin;destroy(p);return 0;",
            "unsupported place",
        ),
        (
            "let head=p.head;destroy(p);return 0;",
            "private sealed storage",
        ),
    ] {
        let e = failed(&pool_client(body), &signed);
        assert!(
            matches!(e,CallerError::Unsupported(msg) if msg==expected),
            "{e:?}"
        );
    }
    let wrong = pool_client("let n=get(&mut *p,a)+get(&mut *p,42);destroy(p);return n;");
    assert!(
        matches!(failed(&wrong,&signed),CallerError::Frontend(span,_) if span.start()==wrong.rfind("42").unwrap())
    );
    let skipped = pool_client("let ok=put(&mut *p,a);if ok {destroy(p);return 42;} return 0;");
    assert!(matches!(
        failed(&skipped, &signed),
        CallerError::OutstandingOwner(_)
    ));
    let twice = pool_client("destroy(p);destroy(p);return 0;");
    check(&twice, &signed, "destroy(p);return", |k| {
        matches!(k, K::PermissionAvailable { .. })
    });
}

#[test]
fn independent_inputs_cannot_predict_coordinates_values_or_success() {
    let signed = provider("pool", POOL);
    for body in [
        "assert a.slot==0usize;",
        "let value=get(&mut *p,a);assert value==42;",
        "let x=get(&mut *p,a);let y=get(&mut *p,a);assert x==y;",
        "let ok=put(&mut *p,a);assert ok;",
    ] {
        let src = pool_client(&format!("{body}destroy(p);return 0;"));
        check(&src, &signed, "assert ", |k| {
            matches!(k, K::CheckTrue { .. })
        });
    }
}

#[test]
fn block_values_cannot_extend_a_view_or_establish_a_nonempty_length() {
    let signed = provider("buddy", BUDDY);
    let imports = ALLOCATE.split_once("// End").unwrap().0;
    let src = |body: &str| {
        format!(
            "{imports}fn main()->u64 {{let p=create();let a=allocate(&mut *p,1usize);let part=view(&mut *p,a);{body}destroy(p);return 0;}}"
        )
    };
    let expired = src("let ok=deallocate(&mut *p,a);let n=len(part);");
    assert!(
        matches!(failed(&expired,&signed),CallerError::ExpiredView(span) if span.start()==expired.rfind("part").unwrap())
    );
    let unguarded = src("let word=part[0];");
    check(&unguarded, &signed, "[0]", |k| {
        matches!(k, K::SliceIndexWithinBounds { .. })
    });
    let upper = src("assert len(part)<=4usize;");
    app(&upper).verify_caller("app", &[signed.root()]).unwrap();
    let smaller = src("assert len(part)<=2usize;");
    check(&smaller, &signed, "assert ", |k| {
        matches!(k, K::CheckTrue { .. })
    });
    let weaker = BUDDY.replace(" || len(result)==4usize;", " || len(result)<=4usize;");
    let replacement = provider("buddy", &weaker);
    assert!(matches!(failed(&upper,&replacement),CallerError::Import(name) if name=="view"));
}

#[test]
fn comparisons_use_real_parameters_and_the_storage_result_is_not_the_old_value() {
    let signed = provider("regions", REGIONS);
    for (before, after, op) in [
        ("5usize,5usize,10usize", "5usize,4usize,10usize", "windows("),
        ("4usize,3usize", "4usize,4usize", "blocks("),
        (
            "2usize,1usize,0usize,4usize",
            "2usize,1usize,0usize,5usize",
            "rows(",
        ),
        ("3usize,0usize,5usize", "3usize,5usize,0usize", "columns("),
        (
            "23usize,0usize,7usize",
            "23usize,0usize,24usize",
            "scatter(",
        ),
    ] {
        let bad = PAGE.replace(before, after);
        check(&bad, &signed, op, |k| matches!(k, K::CheckTrue { .. }));
    }
    let stale = PAGE.replace("let b=blocks", "assert p.data[0]==0;let b=blocks");
    check(&stale, &signed, "assert ", |k| {
        matches!(k, K::CheckTrue { .. })
    });
    let wrong = PAGE.replace("windows(&mut p,", "windows(&mut p.data,");
    assert!(matches!(
        failed(&wrong, &signed),
        CallerError::Unsupported("expected a whole mutable record")
    ));
}
