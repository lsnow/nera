use super::*;
use crate::{
    SourceFile,
    predicate_logic::{MAX_EXPRESSION_NODES, MAX_SUBSTITUTION_NODES},
    verification::verify_source,
};

// Only the first arm runs for this client; both store the same word, return
// the same value, and use the same incoming allocation and loan.
const BRANCH: &str =
    "fn main()->u64 { let p=alloc<u64>(1); *p=3; let n=choose(&mut *p,true); free(p); return n; }
fn choose(p:&mut u64,x:bool)->u64 {
    if x { *p=21; return 42; }
    *p=21; return 42;
}";
fn preview(text: &str, config: CfgAnalysisConfig) -> VerificationPreview {
    verify_source(&SourceFile::from_text("proof.nera", text), config)
}
fn function(v: &VerificationPreview, name: &str) -> VirFunctionId {
    v.validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id
}
fn budget() -> LogicBudget {
    LogicBudget::default()
}
fn limit(units: usize) -> LogicBudget {
    let mut b = budget();
    b.charge(MAX_SUBSTITUTION_NODES - units).unwrap();
    b
}
fn fixture() -> (VerificationPreview, VirFunctionId, Goal, Derivation) {
    let v = preview(BRANCH, Default::default());
    let f = function(&v, "choose");
    let g = goal(&v, f, &mut budget()).unwrap();
    let d = propose(&g, &mut budget()).unwrap();
    (v, f, g, d)
}

#[test]
fn equal_returns_do_not_merge_the_two_continuations() {
    let (v, f, _, d) = fixture();
    let run = |p: &Derivation| check(&v, f, p, &mut budget());
    let j = run(&d).unwrap();
    assert_eq!(
        (
            j.instructions(),
            j.exits(),
            j.terms().len(),
            j.steps().len()
        ),
        (6, 2, 8, 6)
    );
    let [branch, left, end1, jump, right, end2] = j.steps() else {
        panic!()
    };
    assert_eq!((branch.rule, jump.rule), (Rule::Branch, Rule::Jump));
    assert_eq!(left.input, Input::Arm { step: 0, arm: 0 });
    assert_eq!(jump.input, Input::Arm { step: 0, arm: 1 });
    assert_eq!(right.input, Input::Arm { step: 3, arm: 0 });
    assert_eq!(
        (end1.conclusion.site.phase, end2.conclusion.site.phase),
        (Phase::Exit(0), Phase::Exit(1))
    );
    let (Claim::Write(a), Claim::Write(z)) = (&left.conclusion.claim, &right.conclusion.claim)
    else {
        panic!()
    };
    assert_eq!(
        (a.word, a.permission.allocation),
        (z.word, z.permission.allocation)
    );
    assert_ne!(a.permission.ssa, z.permission.ssa);
    let mut p = d.clone();
    p.steps.pop();
    assert_eq!(run(&p), Err(E::Missing(end2.conclusion.site)));
    p.steps.extend([end2.clone(), end2.clone()]);
    assert_eq!(run(&p), Err(E::Unexpected(6)));
    for (i, wrong) in [
        (0, Input::After(usize::MAX)),
        (1, jump.input),
        (2, Input::After(2)),
        (3, left.input),
        (4, Input::After(3)),
        (5, end1.input),
    ] {
        let mut p = d.clone();
        p.steps[i].input = wrong;
        assert_eq!(run(&p), Err(E::Input(i)));
    }
    let mut p = d.clone();
    p.steps.swap(1, 4);
    assert_eq!(
        run(&p),
        Err(E::Site {
            step: 1,
            expected: left.conclusion.site
        })
    );
    let mut p = d.clone();
    p.steps[1].rule = Rule::Close;
    assert_eq!(run(&p), Err(E::Rule(1)));
    let mut p = d.clone();
    let Claim::Branch { arms, .. } = &mut p.steps[0].conclusion.claim else {
        panic!()
    };
    arms.swap(0, 1);
    assert_eq!(run(&p), Err(E::Conclusion(0)));
    let mut p = d.clone();
    p.steps[4].conclusion.claim = left.conclusion.claim.clone();
    assert_eq!(run(&p), Err(E::Conclusion(4)));
    assert_eq!(run(&d), Ok(j));
}

#[test]
fn phase_case_predecessor_instance_and_exit_are_not_hints() {
    let (v, f, _, d) = fixture();
    for i in 0..7 {
        let mut bad = d.clone();
        let step = if i == 6 { 5 } else { 4 };
        let site = &mut bad.steps[step].conclusion.site;
        match i {
            0 => site.incoming.as_mut().unwrap().arm = 1,
            1 => site.incoming.as_mut().unwrap().case = 1,
            2 => site.incoming.as_mut().unwrap().block = VirBlockId::new(0),
            3 => site.case = 1,
            4 => site.instance = Some(1),
            5 => site.phase = Phase::Before,
            _ => site.phase = Phase::Exit(0),
        }
        assert_eq!(
            check(&v, f, &bad, &mut budget()),
            Err(E::Site {
                step,
                expected: d.steps[step].conclusion.site
            })
        );
    }
}

#[test]
fn typed_dag_rejects_cycles_permission_laundering_stale_snapshots_and_false_values() {
    use Expression::*;
    let (v, f, _, d) = fixture();
    let run = |p: &Derivation| check(&v, f, p, &mut budget());
    let Claim::Write(w) = &d.steps[1].conclusion.claim else {
        panic!()
    };
    for (index, expr, reason) in [
        (3, Symmetry(3), Reason::Reference),
        (3, Equal(1, 4), Reason::Reference),
        (3, Equal(usize::MAX, 2), Reason::Reference),
        (3, Equal(0, 2), Reason::Type),
        (3, Symmetry(1), Reason::Type),
        (1, Operand(w.permission.ssa), Reason::Operand),
        (7, Equal(1, 6), Reason::Scope),
    ] {
        let mut p = d.clone();
        p.terms[index].expression = expr;
        assert_eq!(run(&p), Err(E::Term { index, reason }));
    }
    let mut p = d.clone();
    p.terms[0].sort = Sort::Word;
    assert_eq!(
        run(&p),
        Err(E::Term {
            index: 0,
            reason: Reason::Type
        })
    );
    let mut p = d.clone();
    p.terms[2].expression = Literal(22);
    assert_eq!(
        run(&p),
        Err(E::Term {
            index: 3,
            reason: Reason::False
        })
    );
    let mut p = d.clone();
    p.terms[2].site.phase = Phase::Instruction;
    assert_eq!(
        run(&p),
        Err(E::Term {
            index: 2,
            reason: Reason::Scope
        })
    );
    let mut p = d.clone();
    p.terms.push(p.terms[2]);
    assert_eq!(
        run(&p),
        Err(E::Term {
            index: 8,
            reason: Reason::Unused
        })
    );
    for (address, value, equality, reason) in [
        (0, 2, 3, Reason::Operand),
        (0, 1, 7, Reason::Scope),
        (0, 1, usize::MAX, Reason::Reference),
        (1, 1, 3, Reason::Type),
    ] {
        let mut p = d.clone();
        p.steps[1].rule = Rule::Write {
            address,
            value,
            equality,
        };
        assert_eq!(run(&p), Err(E::Premise { step: 1, reason }));
    }
    // A true equation on constants does not mention the operand to be written.
    let mut p = d.clone();
    p.terms[3].expression = Equal(2, 2);
    assert_eq!(
        run(&p),
        Err(E::Premise {
            step: 1,
            reason: Reason::Operand
        })
    );
    // Changing both the alleged word and its supporting equation is not
    // a way to change the real program's obligation.
    let Claim::Write(w) = &mut p.steps[1].conclusion.claim else {
        panic!()
    };
    w.word = 22;
    p.terms[2].expression = Literal(22);
    assert_eq!(run(&p), Err(E::Conclusion(1)));
}

#[test]
fn check_only_accepts_a_hand_written_symmetric_proof_and_snapshots_its_actual_dependencies() {
    let v = preview("fn set(p:&mut u64) { *p=21; return; }", Default::default());
    let f = function(&v, "set");
    let g = goal(&v, f, &mut budget()).unwrap();
    let [write, exit] = g.objectives() else {
        panic!()
    };
    let Claim::Write(w) = &write.claim else {
        panic!()
    };
    let site = write.site.before();
    let node = |sort, expression| Term {
        site,
        sort,
        expression,
    };
    use Expression::*;
    let mut d = g.candidate(
        vec![
            node(Sort::Word, Literal(21)),
            node(Sort::Word, Operand(w.value)),
            node(Sort::Equality, Equal(0, 1)),
            node(Sort::Equality, Symmetry(2)),
            node(Sort::Pointer(w.access), Operand(w.pointer)),
        ],
        vec![
            Step {
                conclusion: write.clone(),
                input: Input::Entry,
                rule: Rule::Write {
                    address: 4,
                    value: 1,
                    equality: 3,
                },
            },
            Step {
                conclusion: exit.clone(),
                input: Input::After(0),
                rule: Rule::Return,
            },
        ],
    );
    let judgment = check(&v, f, &d, &mut budget()).unwrap();
    assert_eq!(judgment.terms(), d.terms);
    assert_eq!(judgment.steps(), d.steps);
    d.steps.clear();
    d.terms.clear();
    assert_eq!(check(&v, f, &d, &mut budget()), Err(E::Missing(write.site)));
    assert_eq!(judgment.terms()[3].expression, Symmetry(2));
    assert_eq!(judgment.steps()[1].input, Input::After(0));
}

#[test]
fn same_shaped_program_function_configuration_and_version_must_match() {
    let (v, f, _, d) = fixture();
    let other = preview(&BRANCH.replace("21", "22"), Default::default());
    let config = CfgAnalysisConfig {
        max_block_visits: 9999,
        ..Default::default()
    };
    let different = preview(BRANCH, config);
    for changed in [&other, &different] {
        assert!(changed.is_checked());
        assert_eq!(check(changed, f, &d, &mut budget()), Err(E::Binding));
    }
    let mut p = d.clone();
    p.binding.versions.summary_schema -= 1;
    assert_eq!(check(&v, f, &p, &mut budget()), Err(E::Binding));
    let twin = preview(
        "fn first(p:&mut u64){*p=7;return;} fn second(p:&mut u64){*p=7;return;}",
        Default::default(),
    );
    let g = goal(&twin, function(&twin, "first"), &mut budget()).unwrap();
    let d = propose(&g, &mut budget()).unwrap();
    assert_eq!(
        check(&twin, function(&twin, "second"), &d, &mut budget()),
        Err(E::Binding)
    );
    assert_eq!(
        goal(&v, function(&v, "main"), &mut budget()),
        Err(E::Unsupported)
    );
    let unchecked = preview(
        "fn main()->u64{assert false; return 0;}",
        Default::default(),
    );
    assert_eq!(
        goal(&unchecked, VirFunctionId::new(0), &mut budget()),
        Err(E::Unchecked)
    );
}

#[test]
fn pure_linear_and_last_publication_charges_are_independent() {
    let (v, f, g, d) = fixture();
    let j = check(&v, f, &d, &mut budget()).unwrap();
    assert_eq!(j.logic_steps(), 52);
    for (n, stage) in [
        (0, Stage::Goal),
        (23, Stage::Pure),
        (35, Stage::Linear),
        (51, Stage::Finish),
    ] {
        assert_eq!(check(&v, f, &d, &mut limit(n)), Err(E::Budget(stage)));
    }
    assert_eq!(check(&v, f, &d, &mut limit(52)), Ok(j));
    assert_eq!(propose(&g, &mut limit(17)), Err(E::Budget(Stage::Proposal)));
    assert_eq!(propose(&g, &mut limit(18)), Ok(d.clone()));
    let mut p = d.clone();
    p.terms.resize(MAX_EXPRESSION_NODES + 1, p.terms[0]);
    assert_eq!(check(&v, f, &p, &mut budget()), Err(E::Budget(Stage::Pure)));
    let mut p = d.clone();
    let Claim::Return { values, .. } = &mut p.steps[2].conclusion.claim else {
        panic!()
    };
    values.resize(MAX_SUBSTITUTION_NODES, VirValueId::new(0));
    assert_eq!(
        check(&v, f, &p, &mut budget()),
        Err(E::Budget(Stage::Linear))
    );
}
