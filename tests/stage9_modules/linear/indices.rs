use super::*;

// Different nominal layout, non-Boolean encodings and three independent
// indices. The proof order differs from both declaration and address order.
const MULTI: &str = "
fn main()->u64 { return use_slots(); }
struct Flags { third:u64, first:u64, second:u64, }
fn use_slots()->u64 {
    let s=alloc<Flags>(1);
    s.third=3; s.first=1; s.second=2;
    s.first=8; s.second=7; s.third=6;
    s.second=2; s.first=1; s.third=3;
    free(s); return 42;
}";
fn three(v: &VerificationPreview) -> (Spec, Derivation) {
    let x = held(0, 1, 1);
    let y = Held {
        ticket: Ticket {
            instance: 0,
            index: 1,
            issued: 2,
        },
        bound: 2,
    };
    let z = Held {
        ticket: Ticket {
            instance: 0,
            index: 2,
            issued: 4,
        },
        bound: 4,
    };
    let s = vec![
        pack(1, A),
        insert(A, auth(0, 0), T),
        (
            Issue {
                manager: A,
                index: 1,
                into: U,
            },
            Rule::Insert {
                open: auth(0, 1),
                keep: vec![x.ticket],
            },
        ),
        (
            Pass {
                from: T,
                to: Place(90),
            },
            Rule::Move(x),
        ),
        (
            Issue {
                manager: A,
                index: 2,
                into: V,
            },
            Rule::Insert {
                open: auth(0, 2),
                keep: vec![y.ticket, x.ticket],
            },
        ),
        (
            Recall {
                manager: A,
                index: 1,
                from: U,
            },
            Rule::Remove {
                open: auth(0, 4),
                take: y,
                keep: vec![z.ticket, x.ticket],
            },
        ),
        (
            Recall {
                manager: A,
                index: 0,
                from: Place(90),
            },
            Rule::Remove {
                open: auth(0, 5),
                take: Held { bound: 3, ..x },
                keep: vec![z.ticket],
            },
        ),
        (
            Recall {
                manager: A,
                index: 2,
                from: V,
            },
            Rule::Remove {
                open: auth(0, 6),
                take: z,
                keep: vec![],
            },
        ),
        extract(A, auth(0, 7)),
        free(1),
        end(),
    ];
    let mut spec = declare(&s);
    spec.slots = vec![slot(1, 1, 8), slot(2, 2, 7), slot(0, 3, 6)];
    let g = goal(v, F, &spec, &mut LogicBudget::default()).unwrap();
    (spec, candidate(&g, s))
}
#[test]
fn other_indices_are_framed_without_knowing_their_locations() {
    let v = preview(MULTI);
    let (s, mut d) = three(&v);
    let j = run(&v, &s, &d).unwrap();
    assert_eq!(j.logic_steps(), 557);
    limits(&v, &s, &d, &j);
    let Rule::Insert { keep, .. } = &mut d.proof.steps[4].rule else {
        panic!()
    };
    keep.reverse();
    let j2 = run(&v, &s, &d).unwrap();
    assert_ne!(j.steps(), j2.steps());
    assert_eq!(j.logic_steps(), j2.logic_steps());
    assert_eq!(j2.steps(), d.proof.steps);
    for i in 0..5 {
        let mut p = d.clone();
        let Rule::Remove { keep, take, .. } = &mut p.proof.steps[5].rule else {
            panic!()
        };
        match i {
            0 => {
                keep.pop();
            }
            1 => keep[1] = keep[0],
            2 => keep[0] = take.ticket,
            3 => keep[0].issued = 1,
            _ => keep[0].instance = 1,
        }
        assert_eq!(
            run(&v, &s, &p),
            Err(Failure::Step {
                index: 5,
                reason: Reason::Frame
            })
        );
    }
    let mut p = d.clone();
    let Rule::Insert { keep, .. } = &mut p.proof.steps[4].rule else {
        panic!()
    };
    keep.resize(MAX_SUBSTITUTION_NODES, keep[0]);
    assert_eq!(run(&v, &s, &p), Err(Failure::Budget));
}
#[test]
fn a_real_fragment_at_the_wrong_index_cannot_pay_and_external_renaming_is_irrelevant() {
    let v = preview(MULTI);
    let (s, d) = three(&v);
    let original: Script = d
        .proof
        .steps
        .iter()
        .map(|p| (p.objective.action, p.rule.clone()))
        .collect();
    let rerun = |script: Script| {
        let mut spec = declare(&script);
        spec.slots.clone_from(&s.slots);
        let g = goal(&v, F, &spec, &mut LogicBudget::default()).unwrap();
        run(&v, &spec, &candidate(&g, script))
    };
    for n in [0, 1, 999, u32::MAX] {
        let mut script = original.clone();
        script[3].0 = Pass {
            from: T,
            to: Place(n),
        };
        script[6].0 = Recall {
            manager: A,
            index: 0,
            from: Place(n),
        };
        let j = rerun(script).unwrap();
        assert_eq!(j.steps()[4..=5], d.proof.steps[4..=5]);
    }
    let mut wrong = original;
    wrong[5].0 = Recall {
        manager: A,
        index: 1,
        from: Place(90),
    };
    let Rule::Remove { take, .. } = &mut wrong[5].1 else {
        panic!()
    };
    *take = held(0, 1, 3);
    assert_eq!(
        rerun(wrong),
        Err(Failure::Step {
            index: 5,
            reason: Reason::Index
        })
    );
}

#[test]
fn extracting_then_repacking_the_same_live_storage_never_recycles_a_name() {
    let v = preview(
        "fn main()->u64 {return f();} struct E {value:u64, flag:u64,}
        fn f()->u64 {let a=alloc<E>(1); a.value=42; a.flag=0;
          a.flag=1; a.flag=0; a.flag=1; a.flag=0; free(a); return 42;}",
    );
    let (s, d) = build(
        &v,
        vec![
            pack(1, A),
            insert(A, auth(0, 0), T),
            remove(A, auth(0, 1), T, held(0, 1, 1)),
            extract(A, auth(0, 2)),
            pack(1, A),
            insert(A, auth(4, 4), T),
            remove(A, auth(4, 5), T, held(4, 5, 5)),
            extract(A, auth(4, 6)),
            free(1),
            end(),
        ],
    );
    let j = run(&v, &s, &d).unwrap();
    assert_eq!(j.logic_steps(), 310);
    limits(&v, &s, &d, &j);
    for (i, rule) in [
        (5, insert(A, auth(0, 2), T).1),
        (6, remove(A, auth(4, 5), T, held(0, 1, 1)).1),
    ] {
        let mut p = d.clone();
        p.proof.steps[i].rule = rule;
        assert_eq!(
            run(&v, &s, &p),
            Err(Failure::Step {
                index: i,
                reason: Reason::Instance
            })
        );
    }
}
