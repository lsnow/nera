use super::*;

fn audited(source: &str, owners: usize) -> u64 {
    let v = preview(source);
    assert!(v.is_checked(), "{:?}\n{source}", v.outcome());
    let report = v.verification().unwrap();
    assert!(report.trust_report().entries().is_empty());
    let unit = v.validated_unit().unwrap();
    let result = interpret(unit.resolve().unwrap().runtime()).unwrap();
    assert_eq!(result.values(), &[VirRuntimeValue::U64(42)]);
    assert_eq!(report.functions().len(), 2);
    for function in &unit.as_unit().runtime.functions {
        let f = &report.functions()[&function.id];
        assert_eq!(f.summary().state, SummaryState::Closed);
        assert!(f.summary().audit_complete);
        let cfg = f.cfg();
        if function.name == "main" {
            assert!(
                f.summary()
                    .call_uses
                    .iter()
                    .any(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::Applied)
            );
            for exit in cfg.returns() {
                let s = exit.state();
                assert_eq!(s.predicate_instance_count(), 0);
                assert_eq!(s.allocations().len(), owners);
                assert!(
                    s.allocations()
                        .values()
                        .all(|a| a.liveness() == LivenessState::Dead
                            && a.ownership() == OwnershipState::Unowned)
                );
            }
            continue;
        }
        assert_eq!(function.name, "walk");
        for edge in [false, true] {
            assert!(cfg.obligations().iter().any(|o|matches!(o.obligation().kind(),K::LoopInvariantEstablished{back_edge,..} if back_edge==edge) && o.obligation().is_proven()));
        }
        assert!(cfg.obligations().iter().any(|o| matches!(
            o.obligation().kind(),
            K::LoopResourcesPreserved { .. }
        ) && o.obligation().is_proven()));
        let mut loads = 0;
        for block in &function.blocks {
            for (ins, states) in block
                .instructions
                .iter()
                .zip(cfg.blocks()[&block.id].instruction_conditional_states())
            {
                if !matches!(ins.instruction, VirInstruction::Load { .. }) {
                    continue;
                }
                for s in states.cases() {
                    assert_eq!(s.predicate_instance_count(), 1);
                    let (loan, l) = s.loans().iter().next().unwrap();
                    assert_eq!(l.activity(), LoanActivity::Active);
                    let AbstractProvenance::Known(
                        id @ AbstractAllocationId::InductiveLoan { parent, loan: site },
                    ) = l.provenance()
                    else {
                        panic!()
                    };
                    assert_eq!(site, *loan);
                    assert!(
                        s.allocation(AbstractAllocationId::External(parent))
                            .is_some()
                    );
                    assert_eq!(
                        s.allocation(id).unwrap().ownership(),
                        OwnershipState::Unowned
                    );
                    loads += 1;
                }
            }
        }
        assert_eq!(loads, 2);
        assert_eq!(cfg.returns().len(), 3);
        for exit in cfg.returns() {
            let s = exit.state();
            // Post-export: the returned package has left the callee ledger.
            assert_eq!(s.predicate_instance_count(), 0);
            let [AbstractValue::Pointer(p), AbstractValue::Permission(auth)] = exit.values() else {
                panic!()
            };
            assert_eq!(p.provenance(), auth.provenance());
            assert!(matches!(
                p.provenance(),
                AbstractProvenance::Known(AbstractAllocationId::External(_))
            ));
            assert_eq!(s.allocations().len(), 1);
            assert!(
                s.allocations()
                    .keys()
                    .all(|id| matches!(id, AbstractAllocationId::External(_)))
            );
            assert!(
                s.loans()
                    .values()
                    .all(|l| l.activity() == LoanActivity::Ended && l.authorities().is_empty())
            );
        }
    }
    result.steps()
}

#[test]
fn every_exit_returns_the_package_after_observing_only_the_current_node() {
    audited(WALK, 2);
    audited(&walk_case(0, 0, 8), 1);
    audited(&walk_case(1, 0, 8), 1);
    let paths = [(0, 0), (42, 8), (0, 2), (44, 8), (0, 8)]
        .map(|(needle, limit)| audited(&walk_case(4, needle, limit), 4));
    assert!(paths.windows(2).all(|w| w[0] < w[1]), "{paths:?}");
    let renamed = WALK
        .replace("Node", "Cell")
        .replace("Segment", "Chain")
        .replace("prev", "back")
        .replace("next", "link")
        .replace(
            "value:u64, back:ptr<Cell>, link:ptr<Cell>",
            "link:ptr<Cell>, value:u64, back:ptr<Cell>",
        )
        .replace("cursor!=end", "end!=cursor")
        .replace("&*cursor", "&mut *cursor");
    audited(&renamed, 2);
}

#[test]
fn the_cut_does_not_turn_an_address_or_view_into_a_freeable_owner() {
    for name in ["cursor", "view"] {
        let statement = format!("free({name});");
        let src = WALK.replace(
            "cursor=view.next;",
            &format!("{statement} cursor=view.next;"),
        );
        let v = preview(&src);
        assert!(v.verification().is_none());
        assert!(v.frontend_issues().iter().any(|i| i.diagnostic().message()
            == "`free` requires an owner pointer at allocation base"
            && i.diagnostic().primary_span().unwrap().start() == src.find(&statement).unwrap()));
    }
}

#[test]
fn backedge_requires_exact_recursive_field_not_merely_a_raw_address() {
    let inv = "invariant seen<=limit;";
    for (old, new, site, status) in [
        ("cursor=view.next;", "cursor=view.prev;", inv, Unknown),
        ("cursor=view.next;", "cursor=end;", inv, Unknown),
        ("cursor=view.next;", "cursor=cursor;", inv, Unknown),
        ("seen>=limit", "seen>limit", inv, Unknown),
        ("cursor!=end", "cursor!=last", "&*cursor", Refuted),
        ("cursor!=end", "cursor==end", "&*cursor", Refuted),
        (
            "cursor=&raw mut *root",
            "cursor=before",
            "&*cursor",
            Refuted,
        ),
        ("&*cursor", "&*before", "&*before", Refuted),
        (
            "let view=&*cursor;",
            "let view=&mut *cursor; view.value=1;",
            "&mut *cursor",
            Refuted,
        ),
    ] {
        let src = WALK.replace(old, new);
        let v = preview(&src);
        assert!(!v.is_checked(), "{new}");
        let report = v.verification().unwrap();
        assert!(
            report.diagnostics().iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                d.status() == status
                    && d.source_span().start() == src.find(site).unwrap()
                    && match old {
                        "seen>=limit" => matches!(
                            o.kind(),
                            K::LoopInvariantEstablished {
                                back_edge: true,
                                ..
                            }
                        ),
                        "cursor=view.next;" => matches!(o.kind(), K::LoopResourcesPreserved { .. }),
                        "&*cursor" | "cursor=&raw mut *root" => {
                            matches!(o.kind(), K::LoanCompatible { .. })
                        }
                        _ => matches!(o.kind(), K::PermissionAvailable { .. }),
                    }
            }),
            "{new}"
        );
        assert!(
            report
                .functions()
                .values()
                .flat_map(|f| &f.summary().call_uses)
                .any(|c| c.symbol == "walk" && c.outcome == CallSummaryOutcome::NotClosed)
        );
    }
}
