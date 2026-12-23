//! The same physical member can be current in only one package. Check the
//! actual call substitutions, not just the scalar answer or successful run.
use super::*;
use nera::verifier::summary::CallSummaryUse;
use reinsert_case::{SOURCE as CROSS, reversed, same};

fn checked(source: &str, n: usize, value: u64) -> ProgramVerification {
    let report = verify(source, Default::default());
    assert!(
        report.is_memory_checked_core0(),
        "{:?}",
        report.diagnostics()
    );
    assert!(report.functions().values().all(|f| f.is_verified()
        && f.summary().state == SummaryState::Closed
        && f.summary().audit_complete));
    let app = &report.functions()[&VirFunctionId::new(0)];
    assert!(
        app.summary()
            .call_uses
            .iter()
            .all(|c| c.outcome == CallSummaryOutcome::Applied)
    );
    let [exit] = app.cfg().returns() else {
        panic!()
    };
    assert_eq!(
        exit.values(),
        [AbstractValue::U64(U64Interval::exact(value))]
    );
    assert_eq!(exit.state().predicate_instance_count(), 0);
    assert_eq!(exit.state().allocations().len(), n);
    assert!(
        exit.state().allocations().values().all(
            |a| a.liveness() == LivenessState::Dead && a.ownership() == OwnershipState::Unowned
        )
    );
    let a = analyze(&SourceFile::from_text("reinsert.nera", source));
    let run = interpret(a.vir().unwrap().resolve().unwrap().runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(value)]);
    report
}
fn members(call: &CallSummaryUse) -> Vec<AbstractAllocationId> {
    let worlds = &call.observation.worlds;
    let ids = worlds[0]
        .resources
        .iter()
        .map(|r| r.allocation)
        .collect::<Vec<_>>();
    assert_eq!(ids.iter().collect::<BTreeSet<_>>().len(), ids.len());
    for w in worlds {
        assert!(
            w.resources
                .iter()
                .map(|r| r.allocation)
                .eq(ids.iter().copied())
        );
    }
    ids
}
fn selected(call: &CallSummaryUse, expected: usize) -> AbstractAllocationId {
    let [world] = call.observation.worlds.as_slice() else {
        panic!()
    };
    assert_eq!(world.return_evidence, expected);
    let [AbstractValue::Pointer(p), AbstractValue::Permission(t)] = world.results.as_slice() else {
        panic!()
    };
    let AbstractProvenance::Known(id) = p.provenance() else {
        panic!()
    };
    assert_eq!(p.provenance(), t.provenance());
    assert_eq!(t.authority(), PermissionAuthority::Owner);
    assert_eq!(t.availability(), PermissionAvailability::Available);
    id
}

#[test]
fn original_address_misses_the_old_chain_and_finds_the_new_membership() {
    for src in [
        CROSS.to_owned(),
        reversed(),
        CROSS
            .replace("Node", "Link")
            .replace("Segment", "Strip")
            .replace("next", "step")
            .replace("prev", "prior")
            .replace("take(", "pull("),
    ] {
        let report = checked(&src, 7, 43);
        let app = &report.functions()[&VirFunctionId::new(0)];
        let [extract, miss, drain, hit, finish] = app.summary().call_uses.as_slice() else {
            panic!()
        };
        let [h, a, x, b, z] = members(extract)[..] else {
            panic!()
        };
        assert_eq!(selected(extract, 4), x);
        assert_eq!(selected(miss, 3), h);
        assert_eq!(members(miss), [h, a, b, z]);
        assert_eq!(members(drain), [h, a, b, z]);
        let [u, member, v] = members(hit)[..] else {
            panic!()
        };
        assert_eq!(member, x);
        assert_eq!(selected(hit, 2), x);
        assert_eq!(members(finish), [u, v]);
        assert_eq!(BTreeSet::from([h, a, x, b, z, u, v]).len(), 7);
    }
    // A live address in the framed package is not an input membership claim.
    let report = checked(&CROSS.replace("take(head,x)", "take(head,v)"), 7, 0);
    let [miss, drain, finish] = report.functions()[&VirFunctionId::new(0)]
        .summary()
        .call_uses
        .as_slice()
    else {
        panic!()
    };
    assert_eq!(selected(miss, 3), members(miss)[0]);
    assert_eq!(members(miss), members(drain));
    assert!(members(finish).iter().all(|id| !members(miss).contains(id)));
}

#[test]
fn same_chain_reinsertion_uses_the_current_front_even_when_the_first_member_was_removed() {
    let mut costs = BTreeSet::new();
    for (n, k) in [(3, 1), (4, 1), (5, 2), (8, 1), (8, 6), (11, 5), (13, 11)] {
        for again in [false, true] {
            let report = checked(&same(n, k, again), n, if again { 43 } else { 42 });
            let body = report.functions()[&VirFunctionId::new(1)].cfg();
            costs.insert((body.obligations().len(), body.block_visits()));
            let calls = &report.functions()[&VirFunctionId::new(0)]
                .summary()
                .call_uses;
            assert_eq!(calls.len(), 2 + usize::from(again));
            let mut ids = members(&calls[0]);
            let x = ids.remove(k);
            assert_eq!(selected(&calls[0], if k == 1 { 2 } else { 4 }), x);
            ids.insert(1, x);
            assert_eq!(members(&calls[1]), ids);
            if again {
                assert_eq!(selected(&calls[1], 2), x);
                ids.remove(1);
                assert_eq!(members(&calls[2]), ids);
            }
        }
    }
    assert_eq!(costs.len(), 1);
}

#[test]
fn tail_reinsertion_returns_the_same_member_through_a_reclosed_prefix() {
    for again in [false, true] {
        let src = reinsert_case::tail(again);
        let report = checked(&src, 5, if again { 43 } else { 42 });
        let calls = &report.functions()[&VirFunctionId::new(0)]
            .summary()
            .call_uses;
        let [h, a, x, b, z] = members(&calls[0])[..] else {
            panic!()
        };
        assert_eq!(selected(&calls[0], 4), x);
        assert_eq!(members(&calls[1]), [h, a, b, x, z]);
        if again {
            assert_eq!(selected(&calls[1], 4), x);
            assert_eq!(members(&calls[2]), [h, a, b, z]);
        }
        rejected(
            &src.replace("trailer.prev=addr;", "trailer.prev=bb;"),
            "fold Segment(trailer,end,moved,a4);",
            Failure::Fold,
        );
    }
}

#[test]
fn no_action_can_hide_while_the_conditional_result_is_pending() {
    for site in [
        "let addr=&raw mut *answer;",
        "let done=destroy(answer,end,end,z);",
        "let list=detach_owner(answer,h);",
    ] {
        let src = CROSS.replacen(
            site,
            &format!("unfold Segment(other,stop,stop,v); fold Segment(other,stop,stop,v); {site}"),
            1,
        );
        rejected(&src, "take(head,x)", Failure::Boundary);
    }
}

#[derive(Debug, Copy, Clone)]
enum Failure {
    Boundary,
    Fold,
    Slot,
    Spent,
    Loan,
    Check,
}
fn rejected(src: &str, site: &str, failure: Failure) {
    let report = verify(src, Default::default());
    let app = &report.functions()[&VirFunctionId::new(0)];
    assert!(!report.is_memory_checked_core0());
    assert_eq!(
        report.functions()[&VirFunctionId::new(1)].summary().state,
        SummaryState::Closed
    );
    let index = src.find(site).unwrap();
    assert!(
        app.cfg().obligations().iter().any(|c| {
            if c.finding().source_span().start() != index {
                return false;
            }
            let o = c.obligation();
            matches!(
                (failure, o.kind(), o.status()),
                (
                    Failure::Boundary,
                    K::PredicateInterfaceValid { ensures: false, .. },
                    Unknown
                ) | (Failure::Fold, K::PredicateActionValid { .. }, Unknown)
                    | (Failure::Slot, K::PredicateCarrierMovable { .. }, Unknown)
                    | (Failure::Spent, K::PermissionAvailable { .. }, Refuted)
                    | (Failure::Loan, K::LoanCompatible { .. }, Refuted)
                    | (Failure::Check, K::CheckTrue { .. }, Refuted)
            )
        }),
        "{site} {failure:?}: {:?}",
        report.diagnostics()
    );
    if matches!(failure, Failure::Boundary) {
        assert!(
            app.summary()
                .call_uses
                .iter()
                .any(|c| c.outcome == CallSummaryOutcome::Preconditions
                    && c.observation.worlds.is_empty())
        );
    } else {
        assert_eq!(
            app.summary().call_uses[0].outcome,
            CallSummaryOutcome::Applied
        );
    }
}

#[test]
fn wrong_edges_unauthorized_receipts_and_unframed_permissions_fail_at_the_consumer() {
    use Failure::*;
    let fold = "fold Segment(first,stop,moved,v);";
    for (old, new, site, failure) in [
        ("attach_owner(other,rear);", "", "take(head,x)", Boundary),
        ("attach_owner(other,moved);", "", "take(list,x)", Boundary),
        ("take(list,x)", "take(other,x)", "take(other,x)", Boundary),
        ("moved.prev=u;", "moved.prev=h;", fold, Fold),
        ("moved.next=front;", "moved.next=b;", fold, Fold),
        ("other.next=addr;", "other.next=a;", fold, Fold),
        ("first.prev=addr;", "", fold, Fold),
        (
            "other.next=addr;",
            "other.next=addr; first.value=1;",
            fold,
            Fold,
        ),
        (
            "detach_owner(other,front)",
            "detach_owner(other,x)",
            "let first=",
            Slot,
        ),
        (
            "attach_owner(other,moved);",
            "attach_owner(other,moved); attach_owner(list,moved);",
            "attach_owner(list,moved)",
            Slot,
        ),
        (
            "let absent=take(list,x);",
            "let outdated=detach_owner(other,v); let absent=take(list,x);",
            "let outdated=",
            Slot,
        ),
        (
            "let moved=answer;",
            "let moved=answer; free(answer);",
            "free(answer);",
            Spent,
        ),
        (
            "attach_owner(other,moved);",
            "attach_owner(other,moved); free(moved);",
            "free(moved);",
            Spent,
        ),
        (
            "let moved=answer;",
            "let moved=answer; let loan=&mut *moved; free(moved); assert loan.home==x;",
            "free(moved);",
            Loan,
        ),
        ("take(list,x)", "take(list,a)", "assert old==h;", Check),
    ] {
        let src = CROSS.replacen(old, new, 1);
        rejected(&src, site, failure);
        if matches!(failure, Boundary | Fold) {
            continue;
        }
        let a = analyze(&SourceFile::from_text("wrong.nera", &src));
        let e = interpret(a.vir().unwrap().resolve().unwrap().runtime()).unwrap_err();
        assert_eq!(
            e.source_span().start(),
            src.find(site).unwrap(),
            "{site}: {e:?}"
        );
        use VirExecutionErrorKind as Fault;
        assert!(
            matches!(
                (failure, e.kind()),
                (Slot, Fault::PermissionMismatch { .. })
                    | (Slot | Spent, Fault::PermissionAlreadyConsumed(_))
                    | (Loan, Fault::LoanAccessConflict { .. })
                    | (Check, Fault::CheckFailed)
            ),
            "{e:?}"
        );
    }
}
