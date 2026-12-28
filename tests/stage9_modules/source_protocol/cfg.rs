use super::*;
use nera::{
    predicate_logic::LogicBudget,
    verifier::{
        PredicateBinding,
        proof::{
            self as ir, Input,
            linear::{Authority, Held, Step, Ticket, declared::*},
        },
    },
};
const LOOP: &str = include_str!("../../support/protocol-loop.nera");
fn budget() -> LogicBudget {
    LogicBudget::default()
}
fn report(v: &VerificationPreview) -> &Report {
    v.verification().unwrap().local_protocol().unwrap()
}
fn execute(v: &VerificationPreview) -> u64 {
    let exec = interpret(v.validated_unit().unwrap().resolve().unwrap().runtime()).unwrap();
    assert_eq!(exec.values(), [VirRuntimeValue::U64(42)]);
    exec.steps()
}

#[test]
fn continue_and_both_cases_of_the_ordinary_latch_restore_the_same_live_frame() {
    let v = success(LOOP);
    let p = report(&v);
    assert_eq!(v.counts().unwrap().total(), 673);
    assert!(
        v.verification()
            .unwrap()
            .trust_report()
            .entries()
            .is_empty()
    );
    assert!(
        v.verification().unwrap().functions()[&VirFunctionId::new(0)]
            .cfg()
            .closure_audited()
    );
    assert_eq!(
        (
            p.prefix().terms().len(),
            p.prefix().steps().len(),
            p.prefix().logic_steps()
        ),
        (16, 4, 41)
    );
    let j = p.judgment();
    assert_eq!(
        (
            j.exits(),
            j.steps().len(),
            p.edges().len(),
            j.logic_steps(),
            p.search_steps()
        ),
        (2, 34, 17, 1595, Some(246))
    );
    let incoming = p
        .edges()
        .iter()
        .filter(|e| e.to == (VirBlockId::new(1), 0))
        .map(|e| {
            assert_eq!((e.moves.len(), e.owners.len()), (1, 2));
            (e.from.block.get(), e.from.case, e.step)
        })
        .collect::<Vec<_>>();
    assert_eq!(incoming, [(0, 0, 3), (5, 0, 9), (13, 0, 32), (13, 1, 33)]);
    for i in [11, 20] {
        let Rule::Remove { take, .. } = j.steps()[i].rule else {
            panic!()
        };
        assert_eq!(
            (take.ticket.instance, take.ticket.issued, take.bound),
            (1, 2, 2)
        );
    }
    assert_eq!(execute(&v), 679);
    // The same proof shape at a much larger bound is not an unrolling.
    let bigger = success(&LOOP.replace("i<1000", "i<50000"));
    assert_eq!(report(&bigger).judgment().steps(), j.steps());
    assert_eq!(report(&bigger).edges(), p.edges());
}

// This function sees only questions, never a Checked preview or a proposal.
fn manual(mut q: Questions) -> Guidance {
    let mut terms = vec![];
    let mut writes = vec![];
    for (n, o) in q.prefix.objectives().iter().enumerate() {
        use ir::{Expression::*, Sort::*};
        let ir::Claim::Write(w) = &o.claim else {
            panic!()
        };
        let k = terms.len();
        for (sort, expression) in [
            (Word, Literal(w.word)),
            (Word, Operand(w.value)),
            (Equality, Equal(k, k + 1)),
            (Equality, Symmetry(k + 2)),
            (Pointer(w.access), Operand(w.pointer)),
        ] {
            terms.push(ir::Term {
                site: o.site.before(),
                sort,
                expression,
            });
        }
        writes.push(ir::Step {
            conclusion: o.clone(),
            input: if n == 0 {
                Input::Entry
            } else {
                Input::After(n - 1)
            },
            rule: ir::Rule::Write {
                address: k + 4,
                value: k + 1,
                equality: k + 3,
            },
        });
    }
    let prefix = q.prefix.candidate(terms, writes);
    let auth = |instance, revision| Authority { instance, revision };
    let held = |instance, issued, bound| Held {
        ticket: Ticket {
            instance,
            index: 0,
            issued,
        },
        bound,
    };
    let bind = |pointer, permission| PredicateBinding {
        pointer: VirValueId::new(pointer),
        permission: VirValueId::new(permission),
    };
    let mut steps = vec![];
    for (i, objective) in q.objectives.into_iter().enumerate() {
        let site = objective.site;
        let rev = q.revisions[&(site.location.block().unwrap(), site.case)];
        let input = match i {
            0 => Input::Entry,
            4 | 5 | 7 | 8 | 10 | 11 | 17 | 18 | 26 | 27 | 28 | 30 | 32 | 33 => {
                let from = site.incoming.unwrap();
                let e = q.edges.iter().find(|e| e.from == from).unwrap();
                Input::Arm {
                    step: e.step,
                    arm: from.arm,
                }
            }
            _ => Input::After(i - 1),
        };
        let rule = match i {
            0 => Rule::Seal(bind(1, 16)),
            1 => Rule::Seal(bind(9, 21)),
            2 => Rule::Insert {
                open: auth(1, 1),
                keep: vec![],
            },
            5 => Rule::Insert {
                open: auth(0, rev),
                keep: vec![],
            },
            8 | 28 | 30 => Rule::Remove {
                open: auth(0, rev),
                take: held(0, 5, 5),
                keep: vec![],
            },
            11 | 20 => Rule::Remove {
                open: auth(1, rev),
                take: held(1, 2, 2),
                keep: vec![],
            },
            12 => Rule::Extract(auth(0, rev)),
            13 => Rule::Extract(auth(1, 11)),
            14 => Rule::Release(bind(283, 284)),
            15 => Rule::Release(bind(288, 289)),
            18 => Rule::Move(held(0, 5, 5)),
            19 => Rule::Remove {
                open: auth(0, rev),
                take: held(0, 5, 18),
                keep: vec![],
            },
            21 => Rule::Extract(auth(0, 19)),
            22 => Rule::Extract(auth(1, 20)),
            23 => Rule::Release(bind(193, 194)),
            24 => Rule::Release(bind(198, 199)),
            _ => Rule::Control,
        };
        steps.push(Step {
            objective,
            input,
            rule,
        });
    }
    q.edges.reverse();
    Guidance {
        prefix,
        edges: q.edges,
        steps,
        tails: vec![],
    }
}
#[test]
fn hand_written_reverse_equalities_and_reverse_edge_order_need_no_search() {
    let out = nera::analyze(&SourceFile::from_text("local.nera", LOOP));
    let unit = out.vir().unwrap().resolve().unwrap();
    let q = questions(&unit, Default::default(), &mut budget()).unwrap();
    let d = manual(q);
    let verified = verify_with_guidance(&unit, Default::default(), &d, &mut budget()).unwrap();
    let p = verified.local_protocol().unwrap();
    assert_eq!(p.search_steps(), None);
    assert_eq!(p.guidance(), d);
    assert_eq!(p.judgment().logic_steps(), 1603);
    assert_eq!(p.prefix().terms().len(), 20);
}
#[test]
fn production_rejects_missing_or_switched_proofs_with_no_automatic_repair() {
    let v = success(LOOP);
    let d = report(&v).guidance();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    for i in 0..15 {
        let mut bad = d.clone();
        match i {
            0 => {
                bad.prefix.steps.pop();
            }
            1 => bad.prefix.terms[2].expression = ir::Expression::Literal(7),
            2 => {
                bad.steps.pop();
            }
            3 => {
                bad.edges.retain(|e| e.step != 9);
            }
            4 => {
                bad.edges.retain(|e| e.step != 33);
            }
            5 => bad.edges[16] = bad.edges[15].clone(),
            6 => bad.edges[3].from.arm = 1,
            7 => bad.edges[6].moves.clear(),
            8 => bad.edges[16].owners[0].1.permission = VirValueId::new(16),
            9 => bad.steps[30].input = bad.steps[28].input,
            10 => bad.steps[32].objective.site.case = 1,
            11 => bad.steps[19].rule = bad.steps[8].rule.clone(),
            12 => {
                if let Rule::Remove { take, .. } = &mut bad.steps[19].rule {
                    take.bound = 5;
                }
            }
            13 => bad.edges[13].to.1 = 1,
            _ => bad.steps[18].objective.site.instance = Some(0),
        }
        let Err(VerificationError::Protocol { error, .. }) =
            verify_with_guidance(&unit, Default::default(), &bad, &mut budget())
        else {
            panic!("{i}")
        };
        assert_ne!(error, Failure::Budget);
        if i == 12 {
            assert!(matches!(
                error,
                Failure::Step {
                    reason: Reason::Stale,
                    ..
                }
            ));
        }
    }
    let other = success(&LOOP.replace("i<1000", "i<50000"));
    let changed = other.validated_unit().unwrap().resolve().unwrap();
    assert!(matches!(
        verify_with_guidance(&changed, Default::default(), &d, &mut budget()),
        Err(VerificationError::Protocol {
            error: Failure::Source(ir::Failure::Binding),
            ..
        })
    ));
}
#[test]
fn only_actual_dead_arms_can_omit_their_discharge() {
    for bound in [0, 1, 2, 3, 4, 12] {
        let v = success(&LOOP.replace("i<1000", &format!("i<{bound}")));
        let p = report(&v);
        assert_eq!(p.judgment().exits(), 1);
        assert!(!p.unreachable_arms().is_empty());
        assert!(execute(&v) > 0);
    }
    let debt = LOOP.replace("let second=redeem(&mut *left,t);", "");
    let dead = success(&debt.replace("i<1000", "i<0"));
    assert_eq!(
        report(&dead).unreachable_arms(),
        [ir::Incoming {
            block: VirBlockId::new(1),
            case: 0,
            arm: 0
        }]
    );
    assert!(matches!(
        failed(&preview(&debt)).1,
        Failure::Step {
            reason: Reason::Outstanding,
            ..
        }
    ));
    let stop = success(&LOOP.replace("continue;", "break;"));
    assert_eq!(report(&stop).judgment().exits(), 1);
    assert!(execute(&stop) > 0);
}
#[test]
fn uncovered_frozen_case_needs_a_real_invariant_not_a_guessed_incoming_claim() {
    let six = LOOP.replace("i<1000", "i<6");
    success(&erased(&six));
    assert_eq!(
        failed(&preview(&six)).1,
        Failure::Uncovered {
            block: VirBlockId::new(6),
            case: 3
        }
    );
    let hint = six.replace("while i<6 {", "while i<6 { invariant i<=6;");
    let v = success(&hint);
    assert_eq!(report(&v).judgment().logic_steps(), 1378);
    assert!(execute(&v) > 0);
    assert!(!preview(&hint.replace("invariant i<=6;", "invariant i<=5;")).is_checked());
}
#[test]
fn no_debt_can_hide_in_a_continue_a_join_or_an_early_return() {
    for (from, to, reason) in [
        (
            "let r=redeem(&mut *left,t); continue;",
            "continue;",
            Reason::Outstanding,
        ),
        (
            "let saved=redeem(&mut *right,held);",
            "",
            Reason::Outstanding,
        ),
        ("let first=redeem(&mut *left,t);", "", Reason::Outstanding),
        ("let second=redeem(&mut *left,t);", "", Reason::Outstanding),
        ("left,t); continue;", "right,t); continue;", Reason::Frame),
        ("i=i+1;", "i=i+1; left.busy=1;", Reason::Effect),
        (
            "let s=redeem(&mut *left,u);",
            "let s=redeem(&mut *right,u);",
            Reason::Instance,
        ),
    ] {
        let s = LOOP.replace(from, to);
        success(&erased(&s));
        let (f, e) = failed(&preview(&s));
        assert_eq!(f, 0);
        assert!(
            matches!(e,Failure::Step{reason:r,..} if r==reason),
            "{from} -> {to} {e:?}"
        );
    }
}
#[test]
fn recursive_handoff_requires_the_actual_tail_and_the_final_scc_recheck() {
    let s=SRC.replace("transfer(t);","transfer(t,true);").replace("fn transfer(t:u64)->u64 { return t; }","fn transfer(t:u64,again:bool)->u64 { if again { return transfer(t,false); } else { return t; } }");
    let v = success(&s);
    let p = report(&v);
    assert!(execute(&v) > 116);
    let f = &v.verification().unwrap().functions()[&VirFunctionId::new(3)];
    assert!(f.summary().recursion.as_ref().unwrap().final_recheck);
    assert_eq!(p.tails().len(), 1);
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    for i in 0..3 {
        let mut bad = p.guidance();
        match i {
            0 => bad.tails.clear(),
            1 => bad.tails[0].arg = VirValueId::new(0),
            _ => bad.tails[0].case = 1,
        }
        assert!(matches!(
            verify_with_guidance(&unit, Default::default(), &bad, &mut budget()),
            Err(VerificationError::Protocol {
                error: Failure::Step {
                    reason: Reason::Site,
                    ..
                },
                ..
            })
        ));
    }
    for bad in [
        s.replace("transfer(t,false)", "transfer(7,false)"),
        s.replace("else { return t;", "else { return 7;"),
    ] {
        success(&erased(&bad));
        assert_eq!(failed(&preview(&bad)).0, 3);
    }
    let mut cfg = CfgAnalysisConfig::default();
    cfg.summary_limits.max_body_analyses = 1;
    assert!(matches!(
        verify_program(&unit, cfg),
        Err(VerificationError::Protocol {
            error: Failure::Unsupported,
            ..
        })
    ));
}
