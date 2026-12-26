use super::*;

#[test]
fn the_same_owner_supports_two_real_disjoint_mutable_loans_but_no_whole_cleanup_during_them() {
    for src in [TASKS.to_owned(), reordered()] {
        let x = Example::new(&borrowed(&src));
        let proof = x.v.verification().unwrap();
        assert!(proof.trust_report().entries().is_empty());
        let f = &proof.functions()[&x.f];
        assert!(f.is_verified() && f.summary().audit_complete);
        assert_eq!(f.summary().state, SummaryState::Closed);
        let block = &x.v.validated_unit().unwrap().runtime().functions[0].blocks[0];
        let states = f
            .cfg()
            .block(block.id)
            .unwrap()
            .instruction_states()
            .unwrap();
        let mut simultaneous = 0;
        let mut writes = vec![];
        for (i, op) in x.instructions().enumerate() {
            let state = &states[i];
            let active = state
                .loans()
                .values()
                .filter(|l| l.activity() == LoanActivity::Active)
                .collect::<Vec<_>>();
            if active.len() == 2 {
                simultaneous += 1;
                let mut ranges = vec![];
                for loan in active {
                    assert_eq!(loan.kind(), VirLoanKind::Mutable);
                    assert_eq!(loan.provenance(), AbstractProvenance::Known(x.id(0)));
                    assert_eq!(loan.authorities().len(), 1);
                    let AbstractByteRange::Exact(range) = loan.actual_range() else {
                        panic!()
                    };
                    ranges.push((range.start(), range.end()));
                }
                ranges.sort();
                assert_eq!(ranges, [(24, 32), (32, 40)]);
            }
            if let I::Store { permission, .. } | I::Write { permission, .. } = op {
                let before = &states[i - 1];
                let Some(AbstractValue::Permission(token)) = before.value(*permission) else {
                    panic!()
                };
                if let PermissionAuthority::Loan(id) = token.authority() {
                    let loan = &before.loans()[&id];
                    assert_eq!(loan.activity(), LoanActivity::Active);
                    assert!(loan.has_value_authority(*permission));
                    assert_eq!(token.range(), loan.actual_range());
                    assert_eq!(token.free_capability(), FreeCapability::No);
                    assert_ne!(*permission, x.owners[0].permission);
                    writes.push(loan.range().start());
                }
            }
            if let I::ObjectDrop { pointer, .. } = op
                && *pointer == x.owners[0].pointer
            {
                let loans = states[i - 1].loans();
                assert_eq!(loans.len(), 2);
                assert!(
                    loans
                        .values()
                        .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
                );
            }
        }
        assert!(simultaneous > 0);
        assert_eq!(writes, [32, 24]);
        assert_eq!(x.run(), [1, 0, 2]);
        // This is ordinary checked source, not a relaxation of the local
        // field-order checker to skip intermediate loans.
        let begin = x.first(|op| matches!(op, I::LoanBegin { .. }));
        assert_eq!(verify(&x, &spec(&x)), Err(F::Chain(Chain::Missing(begin))));
    }
}
#[test]
fn overlapping_borrow_conflicting_owner_store_and_early_free_fail_at_the_actual_consumer() {
    let s = borrowed(TASKS);
    for (src, site) in [
        (
            s.replace("&mut a.timer_prev", "&mut a.ready_next"),
            "&mut a.ready_next",
        ),
        (
            s.replace("*left=nil;", "a.timer_prev=nil; *left=nil;"),
            "a.timer_prev=nil;",
        ),
        (
            s.replace("*left=nil;", "free(a); *left=nil;")
                .replace("free(a); free(c);", "free(c);"),
            "free(a)",
        ),
    ] {
        let v = verify_source(&SourceFile::from_text("bad.nera", &src), Default::default());
        assert!(!v.is_checked());
        assert!(
            v.diagnostics().unwrap().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.source_span().start() == src.rfind(site).unwrap()
                    && d.status() == ObligationStatus::Refuted
                    && matches!(o.kind(), ResourceObligationKind::LoanCompatible { .. })
            }),
            "{site} {:?}",
            v.diagnostics()
        );
    }
}
