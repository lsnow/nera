use super::{CompilerSession, db};
use Op::*;
use Rule::*;
use nera::{
    VirFunctionId, VirInstruction, VirLocation, VirRuntimeValue, interpret,
    predicate_logic::{LogicBudget, LogicError as L, MAX_SUBSTITUTION_NODES, lemmas::*},
    verification::VerificationPreview,
    verifier::proof::lemma::*,
};
#[path = "lemma/rejections.rs"]
mod rejections;
const SOURCE: &str = include_str!("../support/lemma-frame.nera");
const F: VirFunctionId = VirFunctionId::new(0);
fn budget() -> LogicBudget {
    LogicBudget::default()
}
fn preview(src: &str) -> VerificationPreview {
    let v = CompilerSession::new(db(&[("input", src)]), Default::default())
        .unwrap()
        .verify("input")
        .unwrap();
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    v
}
fn addition(v: &VerificationPreview) -> VirLocation {
    let f = &v.validated_unit().unwrap().runtime().functions[0];
    let bb = &f.blocks[0];
    let ordinal = bb
        .instructions
        .iter()
        .position(|x| matches!(x.instruction, VirInstruction::WordAdd { .. }))
        .unwrap() as u64;
    VirLocation::Instruction {
        function: F,
        block: bb.id,
        ordinal,
    }
}
fn rw(side: usize, end: usize, rule: Rule) -> Rewrite {
    Rewrite { side, end, rule }
}
fn app(lemma: usize, args: &[usize], evidence: &[usize]) -> Apply {
    Apply {
        lemma,
        arguments: args.to_vec(),
        evidence: evidence.to_vec(),
    }
}
fn equation(parameters: Vec<Sort>, requires: Vec<Guard>, left: Expr, right: Expr) -> Declaration {
    Declaration::Equation(Statement {
        parameters,
        requires,
        conclusion: Conclusion::Equal([left, right]),
    })
}
fn model(d: &Declaration, arguments: Vec<Value>) -> Model {
    let Declaration::Equation(Statement {
        requires,
        conclusion: Conclusion::Equal(eq),
        ..
    }) = d
    else {
        panic!()
    };
    Model {
        arguments,
        guards: requires.clone(),
        equation: eq.clone(),
    }
}
fn direct(end: usize, rule: Rule) -> Body {
    Body::Equation(Proof::Direct(vec![rw(0, end, rule)]))
}
fn word() -> Declaration {
    equation(
        vec![Sort::Word; 2],
        vec![Guard::Fits(0, 1)],
        vec![Var(0), Var(1), WordAdd, Lift],
        vec![Var(0), Lift, Var(1), Lift, Add],
    )
}
fn join() -> Body {
    Body::Spatial {
        induction: Induction {
            on: 0,
            base: vec![1],
            child_field: 1,
            ih: app(0, &[3, 1, 2], &[1]),
            take: vec![0, 1],
            fold: 0,
            step: vec![2],
        },
        order: app(2, &[0, 1, 2], &[]),
    }
}
fn library(v: &VerificationPreview) -> (Spec, Vec<Body>) {
    use Sort::*;
    let mut library = vec![
        equation(
            vec![Set, Object],
            vec![Guard::Apart(1, 0)],
            vec![Var(0), Var(1), Insert, Var(1), Remove],
            vec![Var(0)],
        ),
        equation(
            vec![Set, Object],
            vec![Guard::Member(1, 0)],
            vec![Var(0), Var(1), Remove, Var(1), Insert],
            vec![Var(0)],
        ),
        equation(
            vec![Seq; 3],
            vec![],
            vec![Var(0), Var(1), Append, Var(2), Append],
            vec![Var(0), Var(1), Var(2), Append, Append],
        ),
        equation(
            vec![Map, Key, Value],
            vec![],
            vec![Var(0), Var(1), Var(2), Put, Var(1), Read],
            vec![Var(2), SomeValue],
        ),
        equation(
            vec![Map, Key, Value, Key],
            vec![Guard::Different(1, 3)],
            vec![Var(0), Var(1), Var(2), Put, Var(3), Read],
            vec![Var(0), Var(3), Read],
        ),
        equation(
            vec![Tree],
            vec![],
            vec![Var(0), Mirror, Mirror],
            vec![Var(0)],
        ),
        // A dependent lemma uses associativity under one outer constructor.
        equation(
            vec![Seq; 4],
            vec![],
            vec![Var(0), Var(3), Var(2), Append, Var(1), Append, Append],
            vec![Var(0), Var(3), Var(2), Var(1), Append, Append, Append],
        ),
        word(),
    ];
    let models = {
        use super::lemma::Value as V;
        let mut ms = vec![
            model(&library[0], vec![V::Set([1, 2].into()), V::Object(3)]),
            model(&library[1], vec![V::Set([1, 2, 3].into()), V::Object(3)]),
            model(&library[2], vec![V::Seq; 3]),
            model(&library[3], vec![V::Map, V::Key(None), V::Value]),
            model(
                &library[4],
                vec![V::Map, V::Key(Some(9)), V::Value, V::Key(Some(11))],
            ),
            model(
                &library[5],
                vec![V::Tree(vec![Some(7), None, Some(8), None, None])],
            ),
            model(&library[6], vec![V::Seq; 4]),
        ];
        // Renamed actuals and an extra key. Guard position 0 is irrelevant.
        ms.push(Model {
            arguments: vec![
                V::Key(Some(99)),
                V::Key(Some(11)),
                V::Value,
                V::Map,
                V::Key(Some(9)),
            ],
            guards: vec![Guard::Different(0, 1), Guard::Different(4, 1)],
            equation: [
                vec![Var(3), Var(4), Var(2), Put, Var(1), Read],
                vec![Var(3), Var(1), Read],
            ],
        });
        ms
    };
    library.push(Declaration::Spatial(0));
    let bodies = vec![
        direct(5, Guarded(0)),
        direct(5, Guarded(0)),
        Body::Equation(Proof::Induct {
            parameter: 0,
            base: vec![rw(0, 3, Compute), rw(1, 5, Compute)],
            step: vec![
                rw(0, 5, Compute),
                rw(0, 7, Compute),
                rw(0, 6, Child(0)),
                rw(1, 7, Compute),
            ],
        }),
        direct(6, Compute),
        direct(6, Guarded(0)),
        Body::Equation(Proof::Induct {
            parameter: 0,
            base: vec![rw(0, 2, Compute), rw(0, 2, Compute)],
            step: vec![
                rw(0, 5, Compute),
                rw(0, 7, Compute),
                rw(0, 4, Child(0)),
                rw(0, 5, Child(1)),
            ],
        }),
        direct(6, Use(app(2, &[3, 2, 1], &[]))),
        direct(4, Guarded(0)),
        join(),
    ];
    (
        Spec {
            library,
            models,
            additions: vec![addition(v)],
        },
        bodies,
    )
}
#[test]
fn hand_written_application_reorders_the_frame_but_cannot_lose_its_empty_instance() {
    let src = SOURCE
        .replace(
            "let tmp=keep",
            "let marker=null<Cell>(); fold Path(marker,marker); let tmp=keep",
        )
        .replace(
            "let answer=",
            "unfold Path(marker,marker); finish Path(marker,marker); let answer=",
        );
    let v = preview(&src);
    let (mut s, mut bodies) = library(&v);
    s.models.clear();
    s.additions.clear();
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    // Same equation, but settle the right-hand side first. No search.
    let Body::Equation(Proof::Induct { step, base, .. }) = &mut bodies[2] else {
        panic!()
    };
    step.rotate_right(1);
    base.reverse();
    let steps = g
        .targets()
        .iter()
        .map(|(_, target)| {
            let mut flow = target.clone().unwrap();
            assert_eq!(flow.frame.len(), 2);
            flow.frame.reverse();
            Step {
                application: app(8, &[0, 1, 2], &[0]),
                flow: Some(flow),
            }
        })
        .collect();
    let mut d = g.candidate(bodies, steps);
    let j = run(&v, &s, &d).unwrap();
    assert_eq!(j.evidence(), &d);
    let flow = d.proof.steps[1].flow.as_mut().unwrap();
    let base = flow.frame[0];
    flow.frame.remove(0);
    assert_eq!(run(&v, &s, &d), Err(Failure::Flow(1)));
    let flow = d.proof.steps[1].flow.as_mut().unwrap();
    flow.frame.push(base);
    flow.boundary = base.instance;
    assert_eq!(run(&v, &s, &d), Err(Failure::Flow(1)));
}

#[test]
fn unique_proposal_requires_a_lemma_or_argument_only_when_ambiguous() {
    let v = preview(SOURCE);
    let (mut s, mut bodies) = library(&v);
    s.models.clear();
    s.additions.clear();
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    let p = propose_unique(&g, &mut budget()).unwrap();
    assert_eq!(
        run(&v, &s, &g.candidate(bodies.clone(), p.steps))
            .unwrap()
            .products()
            .len(),
        2
    );
    s.library.push(s.library[8].clone());
    bodies.push(join());
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    assert_eq!(
        propose_unique(&g, &mut budget()),
        Err(Failure::Ambiguous {
            target: 0,
            argument: None
        })
    );
    let explicit = g
        .targets()
        .iter()
        .map(|(_, flow)| Step {
            application: app(9, &[0, 1, 2], &[0]),
            flow: flow.clone(),
        })
        .collect();
    assert_eq!(
        run(&v, &s, &g.candidate(bodies, explicit))
            .unwrap()
            .products()
            .len(),
        2
    );
    let v = preview("fn main()->u64{return 42;}");
    let d = equation(vec![Sort::Object; 2], vec![], vec![Var(0)], vec![Var(0)]);
    let s = Spec {
        models: vec![model(&d, vec![Value::Object(10), Value::Object(11)])],
        library: vec![d],
        additions: vec![],
    };
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    assert_eq!(
        propose_unique(&g, &mut budget()),
        Err(Failure::Ambiguous {
            target: 0,
            argument: Some(1)
        })
    );
    let d = g.candidate(
        vec![Body::Equation(Proof::Direct(vec![]))],
        vec![Step {
            application: app(0, &[0, 1], &[]),
            flow: None,
        }],
    );
    run(&v, &s, &d).unwrap();
}
#[test]
fn proposal_and_last_publication_have_independent_limits() {
    let v = preview(SOURCE);
    let (s, bodies) = library(&v);
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    let cap = |n| {
        let mut b = budget();
        b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
        b
    };
    let p = propose(&g, &mut cap(2332)).unwrap();
    assert_eq!(propose(&g, &mut cap(2331)), Err(Failure::Budget));
    let d = g.candidate(bodies, p.steps);
    let j = check(&v, F, &s, &d, &mut cap(1713)).unwrap();
    assert_eq!(check(&v, F, &s, &d, &mut cap(1712)), Err(Failure::Budget));
    assert_eq!(run(&v, &s, &d), Ok(j));
}

fn prepare(v: &VerificationPreview) -> (Spec, Derivation) {
    let (s, bodies) = library(v);
    let g = goal(v, F, &s, &mut budget()).unwrap();
    let p = propose(&g, &mut budget()).unwrap();
    assert_eq!(p.logic_steps, 2332);
    (s, g.candidate(bodies, p.steps))
}
fn run(v: &VerificationPreview, s: &Spec, d: &Derivation) -> Result<Judgment, Failure> {
    check(v, F, s, d, &mut budget())
}
#[test]
fn one_application_rule_covers_models_and_both_live_concatenations() {
    let v = preview(SOURCE);
    let (s, d) = prepare(&v);
    let j = run(&v, &s, &d).unwrap();
    assert_eq!(j.logic_steps(), 1713);
    assert_eq!(j.evidence(), &d);
    assert_eq!(j.evidence().proof.steps.len(), 11);
    assert_eq!(d.proof.steps[7].application, app(4, &[3, 4, 2, 1], &[1]));
    let [a, z] = j.products() else { panic!() };
    assert_eq!(a.whole, z.whole);
    assert_eq!(a.whole.pieces().len(), 2);
    let x = d.proof.steps[9].flow.as_ref().unwrap();
    let y = d.proof.steps[10].flow.as_ref().unwrap();
    assert_eq!(x.frame, y.frame);
    assert_eq!(x.frame.len(), 1);
    assert_ne!(x.arguments, y.arguments);
    assert_eq!(x.consume, y.consume);
    assert_ne!(x.site, y.site);
    assert_eq!((a.logic_steps, z.logic_steps), (83, 93));
    assert_eq!(v.counts().unwrap().total(), 322);
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}
