use super::*;
use Reason as R;

fn rejects(v: &VerificationPreview, s: Script, index: usize, reason: Reason) {
    let (spec, d) = build(v, s);
    assert_eq!(run(v, &spec, &d), Err(Failure::Step { index, reason }));
}

#[test]
fn no_double_issue_cross_instance_payment_or_reset_with_external_holders() {
    let v = preview(SOURCE);
    for (i, change, reason) in [
        (1, pack(2, B), R::Owner), // same allocation under a second name
        (1, pack(10, A), R::Occupied),
        (2, insert(A, auth(0, 0), A), R::Occupied),
        (2, insert(B, auth(1, 1), T), R::Owner),
        (
            3,
            (Pass { from: T, to: B }, Rule::Move(held(0, 2, 2))),
            R::Occupied,
        ),
        (4, insert(B, auth(1, 1), U), R::Occupied),
        (6, remove(A, auth(0, 2), V, held(1, 4, 4)), R::Instance),
        (6, remove(A, auth(0, 2), T, held(0, 2, 2)), R::Missing),
        (6, remove(A, auth(0, 2), U, held(0, 2, 2)), R::Stale),
        (7, insert(A, auth(0, 2), T), R::Stale),
        (8, remove(A, auth(0, 7), U, held(0, 2, 3)), R::Stale),
        (8, remove(A, auth(0, 7), U, held(0, 2, 7)), R::Stale),
        (16, remove(A, auth(0, 2), U, held(0, 7, 7)), R::Stale),
    ] {
        let mut s = script();
        s[i] = change;
        rejects(&v, s, i, reason);
    }
    for (change, reason) in [
        (extract(A, auth(0, 2)), R::Outstanding),
        (pack(2, Place(999)), R::Owner),
        (
            (
                Pass {
                    from: T,
                    to: Place(999),
                },
                Rule::Move(held(0, 2, 2)),
            ),
            R::Missing,
        ),
    ] {
        let mut s = script();
        s.insert(4, change);
        rejects(&v, s, 4, reason);
    }
    // Both extra writes are physically safe. Their logical preconditions fail.
    let doubled = preview(&SOURCE.replace("b.busy=1;", "a.busy=1; b.busy=1;"));
    let mut s = script();
    s.insert(4, insert(A, auth(0, 2), T));
    rejects(&doubled, s, 4, R::Occupied);
    let twice = preview(&SOURCE.replacen(
        "a.busy=0;\n        a.busy=1;",
        "a.busy=0; a.busy=0;\n        a.busy=1;",
        1,
    ));
    let mut s = script();
    s.insert(7, remove(A, auth(0, 6), U, held(0, 2, 3)));
    rejects(&twice, s, 7, R::Missing);
}

#[test]
fn every_arm_owes_its_own_freshness_and_cleanup_even_for_equal_returns() {
    let v = preview(SOURCE);
    let (s, d) = build(&v, script());
    for (i, r) in [(15, R::Input), (16, R::Site), (20, R::Owner), (21, R::Rule)] {
        let mut bad = d.clone();
        match i {
            15 => bad.proof.steps[i].input = Input::Arm { step: 5, arm: 0 },
            16 => bad.proof.steps[i].objective.site.incoming = None,
            20 => bad.proof.steps[i].rule = Rule::Release(binding(21)),
            _ => bad.proof.steps[i].rule = Rule::Extract(auth(0, 16)),
        }
        assert_eq!(
            run(&v, &s, &bad),
            Err(Failure::Step {
                index: i,
                reason: r
            })
        );
    }
    let mut bad = d.clone();
    bad.proof.steps.truncate(15);
    assert_eq!(run(&v, &s, &bad), Err(Failure::Missing(15)));
    let mut bad = d.clone();
    bad.proof.steps.push(d.proof.steps[21].clone());
    assert_eq!(run(&v, &s, &bad), Err(Failure::Unexpected(22)));
    // The second return path is not taken by main, but a real release there
    // does not by itself discharge the omitted outstanding fragment.
    let leak = preview(&SOURCE.replace("a.busy=0;\n        free(b)", "free(b)"));
    let mut script = script();
    script.remove(16);
    script[18] = extract(A, auth(0, 2));
    rejects(&leak, script.clone(), 18, R::Outstanding);
    script.remove(18);
    rejects(&leak, script, 18, R::Outstanding);
}

#[test]
fn declaration_never_supplies_words_permissions_or_coverage() {
    let v = preview(SOURCE);
    let (spec, d) = build(&v, script());
    let mut s = spec.clone();
    s.slots[0].full = 17;
    assert_eq!(run(&v, &s, &d), Err(Failure::Binding));
    let g = goal(&v, F, &s, &mut LogicBudget::default()).unwrap();
    assert_eq!(
        run(&v, &s, &candidate(&g, script())),
        Err(Failure::Step {
            index: 2,
            reason: R::Representation
        })
    );
    for slots in [
        vec![],
        vec![slot(1, 1, 1)],
        vec![slot(1, 0, 1); 2],
        vec![slot(99, 0, 1)],
        vec![slot(0, 0, 1)],
    ] {
        s.slots = slots;
        assert_eq!(
            goal(&v, F, &s, &mut LogicBudget::default()).unwrap_err(),
            Failure::Schema
        );
    }
    let mut partial = spec.clone();
    partial.script.truncate(15);
    assert_eq!(run(&v, &partial, &d), Err(Failure::Script(15)));
    let mut bad = d.clone();
    bad.proof.steps[0].rule = Rule::Seal(binding(10));
    assert_eq!(
        run(&v, &spec, &bad),
        Err(Failure::Step {
            index: 0,
            reason: R::Owner
        })
    );
    let mut bad = d.clone();
    bad.proof.terms.push(proof::Term {
        site: d.proof.steps[0].objective.site,
        sort: proof::Sort::Word,
        expression: proof::Expression::Literal(1),
    });
    assert_eq!(run(&v, &spec, &bad), Err(Failure::Pure));
    let mut s = script();
    s[2].0 = Issue {
        manager: A,
        index: 1,
        into: T,
    };
    rejects(&v, s, 2, R::Index);
    let other = preview(&SOURCE.replace("a.value=42;", "a.value=43;"));
    assert_eq!(run(&other, &spec, &d), Err(Failure::Binding));
    let extra = preview(&SOURCE.replace("b.busy=1;", "b.busy=1; a.value=42;"));
    assert_eq!(run(&extra, &spec, &d), Err(Failure::Schema));
    for (before, after, i) in [
        ("a.busy=0;", "a.busy=1;", 0),
        ("a.busy=1;", "a.busy=0;", 2),
        ("b.busy=1;", "b.busy=9;", 4),
        (
            "a.busy=0;\n        a.busy=1;",
            "a.busy=1;\n        a.busy=1;",
            6,
        ),
    ] {
        let src = SOURCE.replacen(before, after, 1);
        assert_ne!(src, SOURCE);
        rejects(&preview(&src), script(), i, R::Representation);
    }
}
