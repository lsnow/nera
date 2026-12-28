use super::*;

#[test]
fn formation_and_discharge_are_required_even_when_the_equation_is_reflexive() {
    let v = preview(SOURCE);
    let (spec, d) = prepare(&v);
    for i in [0, 1] {
        let mut s = spec.clone();
        s.models[i].arguments[1] = Value::Object(if i == 0 { 1 } else { 4 });
        assert_eq!(run(&v, &s, &d), Err(Failure::Model(i, L::Unproved)));
        let mut s = spec.clone();
        let Declaration::Equation(decl) = &mut s.library[i] else {
            panic!()
        };
        decl.requires.clear();
        let Conclusion::Equal(eq) = &mut decl.conclusion else {
            panic!()
        };
        eq[1] = eq[0].clone();
        assert_eq!(
            run(&v, &s, &d),
            Err(Failure::Declaration(i, L::MissingWitness))
        );
        let mut p = d.clone();
        p.proof.steps[i].application.evidence.clear();
        assert_eq!(
            run(&v, &spec, &p),
            Err(Failure::Application(i, L::MissingWitness))
        );
    }
    for (value, error) in [(None, L::MissingWitness), (Some(9), L::Unproved)] {
        let mut s = spec.clone();
        s.models[4].arguments[3] = Value::Key(value);
        assert_eq!(run(&v, &s, &d), Err(Failure::Model(4, error)));
    }
    let mut p = d.clone();
    p.proof.steps[7].application.evidence[0] = 0;
    assert_eq!(
        run(&v, &spec, &p),
        Err(Failure::Application(7, L::MissingWitness))
    );
    let mut p = d.clone();
    p.bodies[4] = direct(6, Compute);
    assert_eq!(
        run(&v, &spec, &p),
        Err(Failure::Declaration(4, L::Unproved))
    );
    let mut p = d.clone();
    p.proof.steps[7].application.arguments.swap(1, 3);
    assert!(matches!(
        run(&v, &spec, &p),
        Err(Failure::Application(7, _))
    ));
    let mut p = d.clone();
    p.proof.steps[7].application.arguments.swap(0, 2);
    assert_eq!(
        run(&v, &spec, &p),
        Err(Failure::Application(7, L::TypeMismatch))
    );
}

#[test]
fn all_constructors_and_unused_declarations_are_checked_without_circular_dependencies() {
    let v = preview(SOURCE);
    let (spec, d) = prepare(&v);
    for (i, mutation) in [
        (2, 0),
        (2, 1),
        (2, 2),
        (2, 3),
        (5, 0),
        (5, 1),
        (5, 2),
        (5, 4),
    ] {
        let mut p = d.clone();
        let Body::Equation(Proof::Induct { base, step, .. }) = &mut p.bodies[i] else {
            panic!()
        };
        match mutation {
            0 => base.clear(),
            1 => step.clear(),
            2 => step[2].rule = Child(7),
            3 => step[2].rule = Use(app(2, &[0, 1, 2], &[])),
            _ => step[3].rule = Child(0),
        }
        assert!(matches!(run(&v,&spec,&p),Err(Failure::Declaration(j,_)) if j==i));
    }
    // The actual tree is empty here; the Step proof is still required.
    let mut s = spec.clone();
    s.models[5].arguments[0] = Value::Tree(vec![None]);
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    let mut p = g.candidate(d.bodies.clone(), d.proof.steps.clone());
    run(&v, &s, &p).unwrap();
    let Body::Equation(Proof::Induct { step, .. }) = &mut p.bodies[5] else {
        panic!()
    };
    step.pop();
    assert!(matches!(run(&v, &s, &p), Err(Failure::Declaration(5, _))));
    // A constructor-local tail is not visible in another theorem.
    let mut s = spec.clone();
    let Declaration::Equation(x) = &mut s.library[2] else {
        panic!()
    };
    let Conclusion::Equal(eq) = &mut x.conclusion else {
        panic!()
    };
    eq[0][0] = Var(4);
    assert_eq!(run(&v, &s, &d), Err(Failure::Declaration(2, L::Unbound)));
    let mut p = d.clone();
    p.bodies[6] = direct(6, Use(app(2, &[3, 1, 2], &[])));
    assert_eq!(
        run(&v, &spec, &p),
        Err(Failure::Declaration(6, L::Unproved))
    );
    let mut s = spec.clone();
    s.library.push(s.library[2].clone());
    let g = goal(&v, F, &s, &mut budget()).unwrap();
    let mut p = g.candidate(d.bodies.clone(), d.proof.steps.clone());
    p.bodies.push(direct(5, Use(app(9, &[0, 1, 2], &[]))));
    assert_eq!(
        run(&v, &s, &p),
        Err(Failure::Declaration(9, L::InvalidNode))
    );
}

#[test]
fn an_equal_size_ih_forged_base_and_duplicate_tail_are_not_structural_descent() {
    let v = preview(SOURCE);
    let (s, d) = prepare(&v);
    for i in 0..12 {
        let mut p = d.clone();
        let Body::Spatial {
            induction: t,
            order,
        } = &mut p.bodies[8]
        else {
            panic!()
        };
        match i {
            0 => t.base.clear(),
            1 => t.base[0] = 0,
            2 => t.child_field = 0,
            3 => {
                t.ih.arguments[0] = 0;
                t.ih.evidence[0] = 0;
            }
            4 => t.ih.arguments[0] = 4,
            5 => t.ih.evidence.clear(),
            6 => t.take[1] = 0,
            7 => t.step.clear(),
            8 => t.fold = 1,
            9 => order.arguments.swap(1, 2),
            10 => order.lemma = 8,
            _ => t.on = 1,
        }
        assert!(
            matches!(
                run(&v, &s, &p),
                Err(Failure::Declaration(8, _) | Failure::Schema)
            ),
            "{i}"
        );
    }
}

#[test]
fn both_reuses_rebind_the_original_package_arguments_generation_and_frame() {
    let v = preview(SOURCE);
    let (s, d) = prepare(&v);
    let first = d.proof.steps[9].flow.clone().unwrap();
    let old = v.verification().unwrap().clone();
    for i in 0..12 {
        let mut p = d.clone();
        let w = p.proof.steps[10].flow.as_mut().unwrap();
        match i {
            0 => w.arguments.clone_from(&first.arguments),
            1 => w.arguments.swap(1, 2),
            2 => w.boundary = w.consume[1].instance,
            3 => w.consume[1] = w.consume[0],
            4 => w.produce.instance = w.consume[0].instance,
            5 => w.frame.clear(),
            6 => w.frame[0] = w.consume[1],
            7 => w.frame.push(w.frame[0]),
            8 => w.case = 1,
            9 => w.instance = first.instance,
            10 => w.produce.holder = w.frame[0].holder,
            _ => p.proof.steps[10] = p.proof.steps[9].clone(),
        }
        assert_eq!(run(&v, &s, &p), Err(Failure::Flow(10)), "{i}");
    }
    let mut p = d.clone();
    p.proof.steps.pop();
    assert_eq!(run(&v, &s, &p), Err(Failure::Coverage));
    let mut p = d.clone();
    p.proof.steps[10].application.evidence.clear();
    assert_eq!(
        run(&v, &s, &p),
        Err(Failure::Application(10, L::MissingWitness))
    );
    let mut p = d.clone();
    p.proof.steps[10].application.arguments.swap(0, 1);
    assert!(matches!(run(&v, &s, &p), Err(Failure::Application(10, _))));
    let other = preview(&SOURCE.replace("spare.value=22;", "spare.value=23;"));
    assert_eq!(run(&other, &s, &d), Err(Failure::Binding));
    assert_eq!(v.verification(), Some(&old));
}

#[test]
fn safe_machine_wrap_is_not_a_witness_for_the_natural_equation() {
    for (x, y, ok) in [(41, 1, true), (u64::MAX, 0, true), (u64::MAX, 1, false)] {
        let v = preview(&format!("fn main()->u64 {{ let x={x};return x+{y}; }}"));
        let s = Spec {
            library: vec![word()],
            models: vec![],
            additions: vec![addition(&v)],
        };
        let g = goal(&v, F, &s, &mut budget());
        if !ok {
            assert_eq!(g.unwrap_err(), Failure::Model(0, L::Overflow));
            continue;
        }
        let g = g.unwrap();
        let mut d = g.candidate(
            vec![direct(4, Guarded(0))],
            vec![Step {
                application: app(0, &[0, 1], &[0]),
                flow: None,
            }],
        );
        run(&v, &s, &d).unwrap();
        d.proof.steps[0].application.arguments.swap(0, 1);
        assert_eq!(
            run(&v, &s, &d),
            Err(Failure::Application(0, L::MissingWitness))
        );
    }
}
