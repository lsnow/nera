//! Stage 8.7.6: a retained relation and its use by an instruction are different facts.
use nera::{
    verification::{
        costs::{Work, measure},
        *,
    },
    verifier::summary::{CallSummaryOutcome, SummaryState},
    *,
};
const SRC: &str = "fn main()->u64 {return choose(true,3);}
fn choose(flag:bool,x:u64)->u64 requires x<=3; ensures result==old(x); {
    let mut y=0; if flag {y=x;} else {y=x;} assert y==x; return y;
}";

fn paired(src: &str) -> VerificationPreview {
    let file = SourceFile::from_text("merge.nera", src);
    let control = verify_source(&file, Default::default());
    let (p, m) = measure(|| verify_source(&file, Default::default()));
    assert_eq!(p, control);
    assert_eq!(m.programs, 1);
    assert!(p.trust_report().unwrap().entries().is_empty());
    let (_, read) = measure(|| {
        for mode in [TextReportMode::Summary, TextReportMode::Explain] {
            assert_eq!(render_text(&p, mode), render_text(&control, mode));
        }
        assert_eq!(p.verification_costs(), control.verification_costs());
        assert!(p.assertion_bounds(usize::MAX).is_none());
        for i in 0..p.diagnostics().unwrap().len() {
            assert_eq!(p.assertion_bounds(i), control.assertion_bounds(i));
        }
    });
    assert_eq!((read.programs, read.work), (0, Work::default()));
    assert_eq!(p, control);
    p
}

#[test]
fn retained_merge_bounds_are_not_a_query_a_counterexample_or_a_new_premise() {
    for (op, predicate) in [
        ("==", VirIntegerPredicate::Equal),
        ("!=", VirIntegerPredicate::NotEqual),
    ] {
        let source = SRC.replace("y==x", &format!("y{op}x"));
        let p = paired(&source);
        let resolved = p.validated_unit().unwrap().resolve().unwrap();
        let [main, choose] = resolved.runtime().functions else {
            panic!()
        };
        let functions = p.verification().unwrap().functions();
        let body = &functions[&choose.id];
        let cfg = body.cfg();
        let [post] = body.postconditions() else {
            panic!()
        };
        assert_eq!(post.check().status, ObligationStatus::Proven);
        let [call] = functions[&main.id].summary().call_uses.as_slice() else {
            panic!()
        };
        let check = cfg
            .obligations()
            .iter()
            .find(|c| {
                matches!(
                    c.obligation().kind(),
                    ResourceObligationKind::CheckTrue { .. }
                )
            })
            .unwrap();
        let span = check.finding().source_span();
        assert_eq!(&source[span.start()..span.end()], format!("assert y{op}x;"));
        let execution = interpret(resolved.runtime());
        if op == "==" {
            assert_eq!(execution.unwrap().values(), [VirRuntimeValue::U64(3)]);
        } else {
            let fault = execution.unwrap_err();
            assert_eq!(fault.kind(), &VirExecutionErrorKind::CheckFailed);
            assert_eq!(fault.source_span(), span);
            assert!(!p.is_checked());
        }
        // Do not require an imprecise answer forever if Compare later gains
        // a checked rule. While unresolved, the original verdict must stand.
        if check.obligation().status() != ObligationStatus::Unknown {
            assert_eq!(check.obligation().is_proven(), op == "==");
            continue;
        }
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
        assert_ne!(body.summary().state, SummaryState::Closed);
        assert_eq!(call.outcome, CallSummaryOutcome::NotClosed);
        assert!(cfg.relation_queries().is_empty());
        let diagnostics = p.diagnostics().unwrap();
        let i = diagnostics
            .iter()
            .position(|d| d.finding() == check.finding())
            .unwrap();
        let d = &diagnostics[i];
        assert_eq!(d.reason(), DiagnosticReason::MissingFact);
        assert_eq!(d.advice().target, AdviceTarget::Local);
        assert!(d.bound_conflict().is_none() && d.relation_queries().is_empty());
        let observation = p.assertion_bounds(i).unwrap();
        assert_eq!(observation.predicate, predicate);
        assert_eq!(
            (observation.left_minus_right, observation.right_minus_left),
            (0, 0)
        );
        let VirLocation::Instruction {
            function,
            block,
            ordinal,
        } = observation.comparison
        else {
            panic!()
        };
        assert_eq!(
            check.location(),
            VirLocation::Instruction {
                function,
                block,
                ordinal: ordinal + 1
            }
        );
        let incoming = choose
            .blocks
            .iter()
            .filter_map(|b| match &b.terminator.terminator {
                VirTerminator::Jump { target } if target.block == block => Some(&target.arguments),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(incoming.len(), 2);
        for args in incoming {
            assert_eq!(args.len(), 2);
            assert_eq!(args[0], args[1]);
        }
        let b = choose.blocks.iter().find(|b| b.id == block).unwrap();
        let VirInstruction::Compare { left, right, .. } =
            b.instructions[ordinal as usize].instruction
        else {
            panic!()
        };
        assert_ne!(left, right);
        assert_eq!((observation.left, observation.right), (left, right));
        let state = cfg.blocks()[&block].entry_state().unwrap();
        for (a, b) in [(left, right), (right, left)] {
            assert!(
                state
                    .relations()
                    .bounds()
                    .any(|r| r.left == Some(a) && r.right == Some(b) && r.bound == 0)
            );
        }
        let caller = diagnostics
            .iter()
            .position(|d| {
                d.function() == main.id && d.reason() == DiagnosticReason::SummaryUnavailable
            })
            .unwrap();
        assert!(p.assertion_bounds(caller).is_none());
        let text = render_text(&p, TextReportMode::Explain);
        assert_eq!(text.matches("(observation only):").count(), 1);
        assert!(text.contains("comparison result unknown"));
        assert!(!render_text(&p, TextReportMode::Summary).contains("recorded before"));
    }
}

#[test]
fn identical_intervals_or_an_unrelated_comparison_do_not_supply_paired_bounds() {
    for src in [
        "fn f(x:u64,y:u64)->u64 requires x<=3; requires y<=3; {assert y==x; return x;}",
        "fn f(flag:bool,x:u64,y:u64)->u64 {let ignored=x==y; assert flag; return x;}",
        "fn f(x:u64)->u64 {assert false; return x;}",
    ] {
        let p = paired(src);
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
        let mut assertions = 0;
        for (i, d) in p.diagnostics().unwrap().iter().enumerate() {
            if matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),ResourceObligationKind::CheckTrue{..}))
            {
                assertions += 1;
            }
            assert!(p.assertion_bounds(i).is_none());
        }
        assert_eq!(assertions, 1);
        assert!(!render_text(&p, TextReportMode::Explain).contains("recorded before"));
    }
}
