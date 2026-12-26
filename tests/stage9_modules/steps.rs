//! 9.R.3: tamper with the optional tape, never the verified program.
use super::transitions::{id, linked};
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::{VerificationPreview, costs::measure, verify_source},
    verifier::resource_steps::{
        Direction, Instance, Plan, ReplayError as E, Rule, Step, propose, replay,
    },
};

fn plan(v: &VerificationPreview, name: &str, counts: (usize, usize, usize)) -> Plan {
    let f = id(v, name);
    let (p, cost) = measure(|| propose(v, f, &mut LogicBudget::default()).unwrap());
    assert_eq!(cost.programs, 0);
    let (r, cost) = measure(|| replay(v, f, &p, &mut LogicBudget::default()).unwrap());
    assert_eq!(cost.programs, 0);
    assert_eq!((r.worlds, r.instructions, r.steps), counts);
    assert_eq!(r.steps, p.steps.len());
    let mut short = LogicBudget::default();
    short
        .charge(MAX_SUBSTITUTION_NODES - r.logic_steps + 1)
        .unwrap();
    assert_eq!(replay(v, f, &p, &mut short), Err(E::Budget));
    eprintln!("{name} {r:?}");
    assert_eq!(
        r.worlds,
        v.verification().unwrap().functions()[&f]
            .cfg()
            .returns()
            .len()
    );
    assert_eq!(
        p.steps
            .iter()
            .filter_map(|s| matches!(s.rule, Rule::Return { .. }).then_some(s.site.world))
            .collect::<Vec<_>>(),
        (0..r.worlds).collect::<Vec<_>>()
    );
    assert!(p.steps.iter().all(|s| s.site.location.function() == f));
    p
}

fn altered(v: &VerificationPreview, p: &Plan, i: usize, edit: impl FnOnce(&mut Rule)) {
    let mut wrong = p.clone();
    let site = p.steps[i].site;
    edit(&mut wrong.steps[i].rule);
    assert_ne!(wrong.steps[i].rule, p.steps[i].rule);
    assert_eq!(
        replay(
            v,
            site.location.function(),
            &wrong,
            &mut LogicBudget::default()
        ),
        Err(E::WrongRule(site))
    );
}

fn transfers(p: &Plan) -> Vec<usize> {
    p.steps
        .iter()
        .enumerate()
        .filter_map(|(i, s)| matches!(s.rule, Rule::Transport { .. }).then_some(i))
        .collect()
}

#[test]
fn reset_checks_the_write_before_the_fold_at_the_same_instruction() {
    linked(
        ("bump", BUMP),
        ("app", ARENA),
        "reset",
        SealedExit::LiveInput,
        |v, t| {
            let p = plan(v, "bump::reset", (1, 3, 4));
            let [open, use_token, close, exit] = p.steps.as_slice() else {
                panic!()
            };
            let Rule::Predicate {
                predicate, kind, ..
            } = &open.rule
            else {
                panic!()
            };
            assert!(matches!(**kind, VirPredicateActionKind::Unfold { .. }));
            let Rule::Predicate {
                predicate: closed,
                kind,
                ..
            } = &close.rule
            else {
                panic!()
            };
            assert_eq!(closed, predicate);
            assert!(matches!(**kind, VirPredicateActionKind::Fold { .. }));
            assert_eq!(use_token.site, close.site);
            let Rule::Use {
                inputs,
                outputs,
                consumed,
            } = &use_token.rule
            else {
                panic!()
            };
            assert!(consumed.is_empty() && outputs.is_empty());
            assert_eq!(inputs.len(), 1);
            assert_eq!(inputs[0].availability, PermissionAvailability::Available);
            assert_eq!(inputs[0].free, FreeCapability::No);
            let PermissionAuthority::Loan(loan) = inputs[0].authority else {
                panic!()
            };
            let Rule::Return { loans, .. } = &exit.rule else {
                panic!()
            };
            assert_eq!(loans.iter().copied().collect::<Vec<_>>(), [loan]);
            altered(v, &p, 3, |r| {
                if let Rule::Return { loans, .. } = r {
                    loans.clear()
                }
            });
            altered(v, &p, 1, |r| {
                if let Rule::Use { inputs, .. } = r {
                    inputs[0].range = AbstractByteRange::Unknown
                }
            });
            assert_eq!(exit.site.world, t.outcomes[0].world.return_evidence);
            altered(v, &p, 1, |r| {
                if let Rule::Use { inputs, .. } = r {
                    inputs[0].authority = PermissionAuthority::Owner
                }
            });
            altered(v, &p, 2, |r| *r = open.rule.clone());
            let mut swapped = p.clone();
            swapped.steps.swap(1, 2);
            let f = id(v, "bump::reset");
            assert_eq!(
                replay(v, f, &swapped, &mut LogicBudget::default()),
                Err(E::WrongRule(close.site))
            );
            assert_eq!(
                replay(v, id(v, "bump::release"), &p, &mut LogicBudget::default()),
                Err(E::Binding)
            );
            // A valid boundary transition does not imply this replay supports the body.
            assert_eq!(
                propose(v, id(v, "bump::reserve"), &mut LogicBudget::default()),
                Err(E::Unsupported)
            );
        },
    );
}

#[test]
fn same_parent_and_allocation_cannot_import_a_previous_generation() {
    let text = include_str!("../../spec/cases/verify/intrusive-compose.nera");
    let v = verify_source(
        &SourceFile::from_text("compose.nera", text),
        Default::default(),
    );
    let p = plan(&v, "main", (1, 94, 55));
    let ops = transfers(&p);
    assert_eq!(ops.len(), 8);
    let old = &p.steps[ops[0]];
    let new = &p.steps[ops[5]];
    let Rule::Transport {
        parent,
        child,
        field,
        instance,
        ..
    } = old.rule
    else {
        panic!()
    };
    let Rule::Transport {
        parent: a,
        child: b,
        field: slot,
        instance: current,
        ..
    } = new.rule
    else {
        panic!()
    };
    assert_eq!(parent, a);
    assert_eq!(child.allocation, b.allocation);
    assert_ne!(child.ssa, b.ssa);
    assert_ne!(field, slot);
    assert_eq!(b.availability, PermissionAvailability::Consumed);
    let Instance::Concrete {
        parent: x,
        child: y,
    } = instance
    else {
        panic!()
    };
    let Instance::Concrete {
        parent: u,
        child: w,
    } = current
    else {
        panic!()
    };
    assert_ne!(x, u);
    assert_eq!(y, w);
    for fault in 0..6 {
        altered(&v, &p, ops[5], |r| {
            let Rule::Transport {
                instance: epoch,
                child: owner,
                field: position,
                ..
            } = r
            else {
                panic!()
            };
            match fault {
                0 => *epoch = instance,
                1 => owner.ssa = child.ssa,
                2 => *position = field,
                3 => owner.allocation = parent.allocation,
                4 => owner.availability = PermissionAvailability::Available,
                _ => *position = None,
            }
        });
    }
    let mut missing = p.clone();
    missing.steps.remove(ops[5]);
    assert_eq!(
        replay(&v, id(&v, "main"), &missing, &mut LogicBudget::default()),
        Err(E::WrongSite {
            expected: new.site,
            actual: p.steps[ops[5] + 1].site
        })
    );
    // The original report and evidence are still usable after every failure.
    assert_eq!(plan(&v, "main", (1, 94, 55)), p);
}

#[test]
fn one_recursive_site_needs_both_outcomes_and_the_original_residual_slot() {
    linked(
        ("relocate", LIST),
        ("rehome", REHOME),
        "take",
        SealedExit::SegmentExtracted,
        |v, t| {
            let p = plan(v, "relocate::take", (5, 105, 73));
            let mut visits = vec![0; t.outcomes.len()];
            for i in transfers(&p) {
                let step = &p.steps[i];
                visits[step.site.world] += 1;
                assert!(matches!(
                    step.rule,
                    Rule::Transport {
                        instance: Instance::Structural { .. },
                        field: None,
                        ..
                    }
                ));
            }
            assert_eq!(visits, [0, 2, 4, 2, 4]);
            let calls = p
                .steps
                .iter()
                .enumerate()
                .filter_map(|(i, s)| match s.rule {
                    Rule::Descend {
                        input,
                        output: Some(out),
                        ..
                    } => Some((i, input, out)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            let [(a, in_a, miss), (b, in_b, hit)] = calls[..] else {
                panic!()
            };
            assert_eq!(p.steps[a].site.location, p.steps[b].site.location);
            assert_eq!((p.steps[a].site.world, p.steps[b].site.world), (3, 4));
            assert_eq!(in_a.allocation, miss.allocation);
            assert_ne!(in_b.allocation, hit.allocation);
            for (index, expected) in [(a, [1, 3]), (b, [2, 4])] {
                let Rule::Descend { evidence, .. } = &p.steps[index].rule else {
                    panic!()
                };
                assert_eq!(evidence, &expected);
                altered(v, &p, index, |r| {
                    if let Rule::Descend { evidence, .. } = r {
                        evidence.pop();
                    }
                });
            }
            altered(v, &p, b, |r| *r = p.steps[a].rule.clone());
            let last = p.steps.len() - 1;
            altered(v, &p, last, |r| {
                if let Rule::Return { attached, .. } = r {
                    attached.clear()
                }
            });
            let mut duplicate = p.clone();
            duplicate.steps.insert(b, p.steps[b].clone());
            assert_eq!(
                replay(
                    v,
                    id(v, "relocate::take"),
                    &duplicate,
                    &mut LogicBudget::default()
                ),
                Err(E::WrongSite {
                    expected: p.steps[b + 1].site,
                    actual: p.steps[b].site
                })
            );
            let factory = plan(v, "relocate::create", (1, 53, 30));
            assert_eq!(transfers(&factory).len(), 3);
            let mut reordered = factory.clone();
            let i = factory
                .steps
                .windows(2)
                .position(|w| {
                    w[0].site == w[1].site
                        && w.iter().all(|s| matches!(s.rule, Rule::Predicate { .. }))
                })
                .unwrap();
            reordered.steps.swap(i, i + 1);
            assert_eq!(
                replay(
                    v,
                    id(v, "relocate::create"),
                    &reordered,
                    &mut LogicBudget::default()
                ),
                Err(E::WrongRule(factory.steps[i].site))
            );
            let inverse = plan(v, "relocate::insert", (2, 40, 23));
            assert_eq!(transfers(&inverse).len(), 4);
            // The two independent writes are allowed in either order. Rebuild
            // the proof from the edited implementation, not its old boundary.
            let edited = LIST.replace("item.next=b; next.prev=x;", "next.prev=x; item.next=b;");
            let changed = CompilerSession::modules(
                db(&[("relocate", &edited), ("rehome", REHOME)]),
                Default::default(),
                "rehome::main",
            )
            .unwrap()
            .verify("rehome")
            .unwrap();
            let fresh = plan(&changed, "relocate::insert", (2, 40, 23));
            assert_ne!(fresh, inverse);
            assert_eq!(
                replay(
                    &changed,
                    id(&changed, "relocate::insert"),
                    &inverse,
                    &mut LogicBudget::default()
                ),
                Err(E::Binding)
            );
        },
    );
}

#[test]
fn only_the_moving_world_transports_and_each_occupied_child_is_consumed_once() {
    const NURSERY: &str = include_str!("../../spec/cases/modules/intrusive/nursery.nera");
    const GARDEN: &str = include_str!("../../spec/cases/modules/intrusive/garden.nera");
    linked(
        ("nursery", NURSERY),
        ("garden", GARDEN),
        "graft",
        SealedExit::TreeTransferred,
        |v, t| {
            let p = plan(v, "nursery::graft", (4, 102, 58));
            let explicit = include_str!("../support/nursery-explicit.nera");
            let other = CompilerSession::modules(
                db(&[("nursery", explicit), ("garden", GARDEN)]),
                Default::default(),
                "garden::main",
            )
            .unwrap()
            .verify("garden")
            .unwrap();
            let hand = plan(&other, "nursery::graft", (4, 102, 58));
            assert_eq!(p.steps, hand.steps);
            assert_eq!(
                replay(
                    v,
                    id(v, "nursery::graft"),
                    &hand,
                    &mut LogicBudget::default()
                ),
                Err(E::Binding)
            );
            let [i, j] = transfers(&p)[..] else { panic!() };
            let (from, to) = t.outcomes[1].relocation.unwrap();
            let Rule::Transport {
                direction: Direction::Detach { pointer },
                parent: a,
                child: token,
                field: f,
                ..
            } = p.steps[i].rule
            else {
                panic!()
            };
            let Rule::Transport {
                direction: Direction::Attach,
                parent: b,
                child,
                field: g,
                ..
            } = p.steps[j].rule
            else {
                panic!()
            };
            assert_eq!((p.steps[i].site.world, p.steps[j].site.world), (1, 1));
            assert_eq!((f, g), (Some(from.field), Some(to.field)));
            assert_eq!(token, child);
            assert_ne!(a.allocation, b.allocation);
            altered(v, &p, j, |r| {
                if let Rule::Transport { parent, .. } = r {
                    *parent = a
                }
            });
            altered(v, &p, i, |r| {
                if let Rule::Transport { direction, .. } = r {
                    *direction = Direction::Detach { pointer: a.ssa }
                }
            });
            assert_ne!(pointer, a.ssa);
            let mut wrong = p.clone();
            wrong.steps[i].site.world = 0;
            assert_eq!(
                replay(
                    v,
                    id(v, "nursery::graft"),
                    &wrong,
                    &mut LogicBudget::default()
                ),
                Err(E::WrongSite {
                    expected: p.steps[i].site,
                    actual: wrong.steps[i].site
                })
            );
            let drain = plan(v, "nursery::destroy", (4, 72, 48));
            let mut children = [0; 4];
            for Step { site, rule } in &drain.steps {
                if let Rule::Descend {
                    output, evidence, ..
                } = rule
                {
                    assert_eq!(evidence, &[0, 1, 2, 3]);
                    assert!(output.is_none());
                    children[site.world] += 1;
                }
            }
            assert_eq!(children, [0, 1, 1, 2]);
            let low = nera::verification::verify_unit(
                v.validated_unit().unwrap().as_unit().clone(),
                CfgAnalysisConfig {
                    max_guarded_cases_per_block: 3,
                    ..Default::default()
                },
            );
            assert_eq!(
                replay(
                    &low,
                    id(v, "nursery::graft"),
                    &p,
                    &mut LogicBudget::default()
                ),
                Err(E::Unchecked)
            );
        },
    );
}
