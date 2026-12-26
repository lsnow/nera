use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    session::ProviderError,
    verifier::resource_steps::{self, Direction, ReplayError, Rule},
};

#[test]
fn swapping_the_test_order_does_not_swap_the_occupancy_bits_or_the_two_tokens() {
    for src in [NURSERY, NURSERY_EXPLICIT] {
        let changed = flow::trees(src);
        let v = garden(&changed, GARDEN).verify("garden").unwrap();
        assert!(v.is_checked());
        let mut plans = Vec::new();
        for (name, expected) in [
            ("nursery::graft", (114, 58, 189, 802, 128)),
            ("nursery::destroy", (78, 48, 147, 324, 48)),
        ] {
            let f = v
                .validated_unit()
                .unwrap()
                .runtime()
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap();
            let cfg = v.verification().unwrap().functions()[&f.id].cfg();
            let p = resource_steps::propose(&v, f.id, &mut LogicBudget::default()).unwrap();
            let r = resource_steps::replay(&v, f.id, &p, &mut LogicBudget::default()).unwrap();
            assert_eq!(
                (
                    r.instructions,
                    r.steps,
                    r.logic_steps,
                    cfg.obligations().len(),
                    cfg.relation_queries().len()
                ),
                expected
            );
            assert_eq!(r.worlds, 4);
            let mut short = LogicBudget::default();
            short
                .charge(MAX_SUBSTITUTION_NODES - r.logic_steps + 1)
                .unwrap();
            assert_eq!(
                resource_steps::replay(&v, f.id, &p, &mut short),
                Err(ReplayError::Budget)
            );
            plans.push(p);
        }
        let mut transfers = plans[0].steps.iter().filter_map(|s| match &s.rule {
            Rule::Transport {
                parent,
                child,
                direction,
                field,
                ..
            } => Some((s.site.world, parent, child, direction, field)),
            _ => None,
        });
        let (1, a, x, Direction::Detach { .. }, Some(from)) = transfers.next().unwrap() else {
            panic!()
        };
        let (1, b, y, Direction::Attach, Some(to)) = transfers.next().unwrap() else {
            panic!()
        };
        assert!(transfers.next().is_none());
        assert_eq!(x, y);
        assert_ne!(from, to);
        assert_ne!(a.allocation, b.allocation);
        let mut counts = [0; 4];
        for s in &plans[1].steps {
            if let Rule::Descend { evidence, .. } = &s.rule {
                assert_eq!(evidence, &[0, 1, 2, 3]);
                counts[s.site.world] += 1;
            }
        }
        assert_eq!(counts, [0, 1, 1, 2]);
        let low = verification::verify_unit(
            v.validated_unit().unwrap().as_unit().clone(),
            CfgAnalysisConfig {
                max_guarded_cases_per_block: 3,
                ..Default::default()
            },
        );
        assert!(!low.is_checked());
    }
}

#[test]
fn the_real_cfg_must_carry_the_test_and_the_recovered_token() {
    let src = flow::trees(NURSERY);
    let v = garden(&src, GARDEN).verify("garden").unwrap();
    assert!(v.is_checked());
    for change in ["arm", "guard", "parent", "slot"] {
        let mut raw = v.validated_unit().unwrap().as_unit().clone();
        let f = raw
            .runtime
            .functions
            .iter_mut()
            .find(|f| f.name == "nursery::graft")
            .unwrap();
        let id = f.id;
        let entry = f.blocks.iter_mut().find(|b| b.id == f.entry).unwrap();
        let VirTerminator::Branch {
            condition,
            then_target,
            else_target,
        } = &mut entry.terminator.terminator
        else {
            panic!()
        };
        match change {
            "arm" => std::mem::swap(then_target, else_target),
            "guard" => {
                // Both comparison results exist at entry. Test the source
                // twice instead of checking that the destination is empty.
                let other = entry
                    .instructions
                    .iter()
                    .find_map(|op| match op.instruction {
                        VirInstruction::PointerCompare { result, .. }
                            if result.id != *condition =>
                        {
                            Some(result.id)
                        }
                        _ => None,
                    })
                    .unwrap();
                *condition = other;
            }
            _ => {
                let mut ops = f.blocks.iter_mut().flat_map(|b| &mut b.instructions);
                let (old, from) = ops
                    .find_map(|op| match op.instruction {
                        VirInstruction::PermissionDetachAt { parent, field, .. } => {
                            Some((parent, field))
                        }
                        _ => None,
                    })
                    .unwrap();
                let (target, to) = ops
                    .find_map(|op| match &mut op.instruction {
                        VirInstruction::PermissionAttachAt { parent, field, .. } => {
                            Some((parent, field))
                        }
                        _ => None,
                    })
                    .unwrap();
                assert_ne!(*target, old);
                assert_ne!(*to, from);
                if change == "parent" {
                    *target = old;
                } else {
                    *to = from;
                }
            }
        }
        let validated = raw.into_validated().unwrap();
        let unit = validated.resolve().unwrap();
        let report = verify_program(&unit, Default::default()).unwrap();
        let target = &report.functions()[&id];
        assert!(!target.is_verified(), "{change}");
        assert_ne!(target.summary().state, SummaryState::Closed);
        assert!(
            target.cfg().obligations().iter().any(|o| matches!(
                o.obligation().kind(),
                K::PredicateCarrierMovable { .. }
            ) && o.obligation().status() == Unknown),
            "{change}"
        );
    }
}

fn issue(src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[("nursery", src)]), Default::default())
        .unwrap()
        .verify_provider("nursery")
}

#[test]
fn a_literal_cannot_substitute_a_guard_hide_a_loan_or_complete_a_partial_transfer() {
    let good = flow::trees(NURSERY);
    for (old, new) in [
        ("if vacant", "if present"),
        ("nil==slot", "nil==nil"),
        ("nil!=child", "nil!=slot"),
        ("let vacant=", "let mut vacant="),
        ("let present=nil!=child;", "let present=true;"),
        (
            "let first=8;",
            "let first=8; let extra=detach_owner(source,child);",
        ),
        ("let second=false;", "let second=false; source.left=nil;"),
        ("let third=9;", "let third=9; let view=&*target;"),
        (
            "let fourth=true;",
            "let fourth=true; attach_owner(target,source);",
        ),
        (
            "let child=source.left;",
            "let extra=source.left; let child=source.left;",
        ),
        ("target.right=child;", "target.right=child; free(source);"),
    ] {
        let bad = good.replacen(old, new, 1);
        assert_ne!(good, bad);
        let Err(ProviderError::Frontend(issues)) = issue(&bad) else {
            panic!("{new}")
        };
        let d = issues[0].diagnostic();
        assert_eq!(
            d.primary_span().unwrap().start(),
            bad.find("child.parent=nil;").unwrap(),
            "{new}: {d:?}"
        );
        assert!(
            d.message()
                .starts_with("cannot infer a complete guarded owner transfer")
        );
    }
    let good = flow::trees(NURSERY_EXPLICIT);
    let spaced = good.replace(
        "attach_owner(target,moving);",
        "let extra=9; attach_owner(target,moving);",
    );
    issue(&spaced).unwrap();
    for (old, new) in [
        ("if vacant", "if present"),
        ("let vacant=nil==slot;", "let vacant=true;"),
        ("target.right=child;", "target.right=slot;"),
        ("moving.parent=address;", "moving.parent=child;"),
    ] {
        let bad = spaced.replacen(old, new, 1);
        let Err(ProviderError::Unproved(ds)) = issue(&bad) else {
            panic!("{new}")
        };
        assert!(ds.iter().any(|d|d.source_span().start()==bad.find("let moving=detach_owner").unwrap() && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateCarrierMovable{..}))),"{new}: {:?}",ds.first());
    }
}

#[test]
fn a_direct_call_packs_the_complete_chain_once_or_not_at_all() {
    let src = inferred_drain(segment_drain::SOURCE)
        .replace(
            "fold Segment(last,end,b,c);",
            "fold Segment(last,end,b,c); let pad=7;",
        )
        .replace(
            "return destroy(first,end,end,c);",
            "let extra=false; return destroy(first,end,end,c);",
        )
        .replace("if saved!=end {", "let present=end!=saved; if present {")
        .replace(
            "free(root);\n            return destroy(",
            "free(root); let note=7;\n            return destroy(",
        );
    assert!(src.contains("let note=7;"));
    let count = |s: &str| {
        let v = preview(s);
        let vir = v.validated_unit().unwrap();
        let puts = vir
            .runtime()
            .functions
            .iter()
            .flat_map(|f| &f.blocks)
            .flat_map(|b| &b.instructions)
            .filter(|op| matches!(op.instruction, VirInstruction::PermissionAttach { .. }))
            .count();
        (v, puts)
    };
    let (v, puts) = count(&src);
    assert!(v.is_checked());
    assert_eq!(puts, 2);
    assert_eq!(run(v.validated_unit().unwrap()), 42);
    let partial = src.replace(
        "let extra=false;",
        "attach_owner(middle,last); let extra=false;",
    );
    let (v, puts) = count(&partial);
    assert_eq!(puts, 1);
    assert!(!v.is_checked());
    let wrong = src.replace("saved,end,address,last", "saved,end,address,address");
    let (v, puts) = count(&wrong);
    assert_eq!(puts, 2);
    assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
    assert!(v.diagnostics().unwrap().iter().any(|d|d.source_span().start()==wrong.find("return destroy(saved,").unwrap() && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))));
}

#[test]
fn a_real_release_and_all_tail_arguments_are_still_required() {
    let src = flow::lists(DOUBLE);
    for (old, new, operand) in [
        (
            "let present=end!=saved;",
            "let present=end==saved;",
            "saved",
        ),
        ("let present=end!=saved;", "let present=true;", "saved"),
        (
            "destroy(saved,end,address)",
            "destroy(address,end,address)",
            "address",
        ),
        (
            "free(root); let after_release=true;",
            "let after_release=true;",
            "saved",
        ),
        (
            "let before_release=9;",
            "let before_release=9; let part=detach_owner(root,saved);",
            "saved",
        ),
    ] {
        let bad = src.replacen(old, new, 1);
        assert_ne!(bad, src);
        let v = held(&bad, HELD).verify("held").unwrap();
        let d = v.frontend_issues()[0].diagnostic();
        assert_eq!(
            d.message(),
            "direct call argument type does not match the callee signature",
            "{new}"
        );
        assert_eq!(
            d.primary_span().unwrap().start(),
            bad.find(&format!("return destroy({operand},")).unwrap() + "return destroy(".len()
        );
    }
    for args in ["saved,end,before", "saved,address,address"] {
        let bad = src.replace("saved,end,address", args);
        let v = held(&bad, HELD).verify("held").unwrap();
        assert_eq!(v.outcome(), verification::PreviewOutcome::Unproved);
        let at = bad.find("return destroy(saved,").unwrap();
        let ds = v.diagnostics().unwrap();
        assert!(ds.iter().any(|d|d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::PredicateInterfaceValid{ensures:false,..}))),"{args}: {:?}",ds.first());
    }
}
