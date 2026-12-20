//! Stage 8.7.2: bind each negative control to the failed check and its consumer.
use ObligationStatus::{Proven, Refuted, Unknown};
use ResourceObligationKind as K;
use nera::{
    verification::{
        DiagnosticCheck, DiagnosticReason, PreviewFailure, PreviewOutcome, VerificationPreview,
        verify_source,
    },
    verifier::summary::{CallSummaryOutcome as Call, SccOutcome, SummaryState},
    *,
};
use std::collections::BTreeSet;

fn verify(src: &str) -> VerificationPreview {
    let p = verify_source(
        &SourceFile::from_text("audit.nera", src),
        Default::default(),
    );
    assert!(
        p.trust_report()
            .unwrap_or_else(|| panic!("{:?} {:?}", p.failure(), p.frontend_issues()))
            .entries()
            .is_empty()
    );
    p
}
fn function<'a>(p: &'a VerificationPreview, name: &str) -> &'a VirFunction {
    p.validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
}
fn body<'a>(p: &'a VerificationPreview, name: &str) -> &'a FunctionVerification {
    &p.verification().unwrap().functions()[&function(p, name).id]
}
fn run(p: &VerificationPreview) -> u64 {
    let result = interpret(p.validated_unit().unwrap().resolve().unwrap().runtime()).unwrap();
    let [VirRuntimeValue::U64(value)] = result.values() else {
        panic!()
    };
    *value
}
// All fixtures have exactly one direct call from main. A failed precondition
// is different from failure to publish the implementation's summary.
fn consumer(p: &VerificationPreview, callee: &str, expected: Call) {
    let caller = body(p, "main");
    let [use_site] = caller.summary().call_uses.as_slice() else {
        panic!("expected one call")
    };
    assert_eq!(use_site.symbol, callee);
    assert_eq!(use_site.outcome, expected);
    let target = body(p, callee);
    assert_eq!(p.is_checked(), expected == Call::Applied);
    assert_eq!(
        target.summary().state == SummaryState::Closed,
        expected != Call::NotClosed
    );
    if expected != Call::Applied {
        assert_eq!(p.outcome(), PreviewOutcome::Unproved);
        assert!(!matches!(caller.summary().state, SummaryState::Closed));
    }
    if expected == Call::NotClosed {
        let expected_contract = function(p, callee).contract;
        assert!(caller.cfg().obligations().iter().any(|c| {
            matches!(c.obligation().kind(), K::CallContractAvailable { contract } if contract == expected_contract)
                && c.obligation().status() == Unknown
        }));
    }
}

const UPDATE: &str = "fn main()->u64 {let mut n=1; update(&mut n,3); return n;}
fn update(p:&mut u64,x:u64)
requires x<=3; requires x<=3; requires writable(p,0..1);
{assert x<=3; *p=x; assert x<=3; return;}";

#[test]
fn repeated_pure_clauses_keep_both_origins_but_exclusive_authority_is_linear() {
    for (src, status, call) in [
        (UPDATE.to_owned(), Proven, Call::Applied),
        (UPDATE.replace("n,3", "n,4"), Refuted, Call::Preconditions),
    ] {
        let p = verify(&src);
        consumer(&p, "update", call);
        let mut pure = BTreeSet::new();
        let mut writes = 0;
        for c in body(&p, "main").cfg().obligations() {
            let K::CallContractPrecondition {
                clause,
                fact_origin,
                ..
            } = c.obligation().kind()
            else {
                continue;
            };
            assert_eq!(clause, fact_origin.clause());
            let span = fact_origin.source_span();
            match &src[span.start()..span.end()] {
                "requires x<=3;" => {
                    assert_eq!(c.obligation().status(), status);
                    pure.insert(span.start());
                }
                "requires writable(p,0..1);" => {
                    assert!(c.obligation().is_proven());
                    writes += 1;
                }
                _ => panic!("unexpected requirement"),
            }
        }
        assert_eq!(
            pure.into_iter().collect::<Vec<_>>(),
            src.match_indices("requires x<=3;")
                .map(|(pos, _)| pos)
                .collect::<Vec<_>>()
        );
        assert_eq!(writes, 1);
        let assertions = body(&p, "update")
            .cfg()
            .obligations()
            .iter()
            .filter(|c| matches!(c.obligation().kind(), K::CheckTrue { .. }))
            .map(|c| {
                assert!(c.obligation().is_proven());
                c.location()
            })
            .collect::<BTreeSet<_>>();
        assert_eq!(assertions.len(), 2);
        if status == Proven {
            assert_eq!(run(&p), 3);
        }
    }
    let duplicate = UPDATE.replace(
        "requires writable",
        "requires writable(p,0..1); requires writable",
    );
    let p = verify_source(
        &SourceFile::from_text("audit.nera", duplicate),
        Default::default(),
    );
    let Some(PreviewFailure::Verification(VerificationError::Cfg {
        function: id,
        error: CfgAnalysisError::ContractInstantiation,
    })) = p.failure()
    else {
        panic!("{:?}", p.failure())
    };
    assert_eq!(*id, function(&p, "update").id);
    assert!(p.verification().is_none() && p.counts().is_none());
}

#[test]
fn standalone_entry_cannot_discharge_its_own_requirement() {
    let src = "fn main(x:u64)->u64 requires x<=3; {return x;}";
    let p = verify(src);
    assert_eq!(p.outcome(), PreviewOutcome::Unproved);
    let d = p
        .diagnostics()
        .unwrap()
        .iter()
        .find(|d| matches!(d.check(), DiagnosticCheck::EntryRequirement(_)))
        .unwrap();
    assert_eq!(d.function(), function(&p, "main").id);
    assert_eq!(
        &src[d.source_span().start()..d.source_span().end()],
        "requires x<=3;"
    );
    assert!(!d.status().is_proven());
    let caller = verify(&format!(
        "fn main()->u64 {{return f(3);}} {}",
        src.replace("main(", "f(")
    ));
    consumer(&caller, "f", Call::Applied);
    assert_eq!(run(&caller), 3);
}

#[test]
fn merged_assertion_checks_the_branch_not_taken_by_main() {
    let src = "fn main()->u64 {return choose(true,3);} fn choose(flag:bool,x:u64)->u64 requires x<=3; {let mut y=0; if flag {y=x;} else {y=2;} assert y<=3; return y;}";
    for (src, status) in [
        (src.to_owned(), Proven),
        (src.replace("y=2;", "y=7;"), Refuted),
    ] {
        let p = verify(&src);
        let checks = body(&p, "choose")
            .cfg()
            .obligations()
            .iter()
            .filter(|c| matches!(c.obligation().kind(), K::CheckTrue { .. }))
            .collect::<Vec<_>>();
        assert_eq!(checks.len(), 1);
        let c = checks[0];
        let span = c.finding().source_span();
        assert_eq!(&src[span.start()..span.end()], "assert y<=3;");
        assert_eq!(c.obligation().status(), status);
        let incoming = function(&p,"choose").blocks.iter().filter(|b| {
            matches!(&b.terminator.terminator, VirTerminator::Jump { target } if target.block == c.block())
        }).count();
        assert_eq!(incoming, 2);
        consumer(
            &p,
            "choose",
            if status == Proven {
                Call::Applied
            } else {
                Call::NotClosed
            },
        );
        // Execution is just a control: main always selects the unchanged arm.
        assert_eq!(run(&p), 3);
    }
}

#[test]
fn old_value_is_checked_independently_at_every_normal_return() {
    let src = "fn main()->u64 {return choose(true,3);} fn choose(flag:bool,x:u64)->u64 requires x<=3; ensures result==old(x); {if flag {return x;} return x;}";
    for bad in [None, Some(0), Some(1)] {
        let mut src = src.to_owned();
        if let Some(i) = bad {
            let at = src.match_indices("return x;").nth(i).unwrap().0;
            src.replace_range(at..at + "return x;".len(), "return 7;");
        }
        let p = verify(&src);
        let f = function(&p, "choose");
        let v = body(&p, "choose");
        assert!(v.cfg().all_obligations_proven());
        let posts = v.postconditions();
        assert_eq!(posts.len(), 2);
        assert_eq!(posts[0].check().clause, posts[1].check().clause);
        let mut exits = BTreeSet::new();
        for post in posts {
            let Some(VirLocation::Terminator { function, block }) = post.finding().occurrence()
            else {
                panic!()
            };
            assert_eq!(function, f.id);
            assert!(exits.insert(block));
            let end = &f.blocks.iter().find(|b| b.id == block).unwrap().terminator;
            assert!(matches!(end.terminator, VirTerminator::Return { .. }));
            let span = end.source_span;
            let expected = match &src[span.start()..span.end()] {
                "return x;" => Proven,
                "return 7;" => Refuted,
                s => panic!("{s}"),
            };
            assert_eq!(post.check().status, expected);
        }
        assert_eq!(
            posts.iter().filter(|c| c.check().status == Refuted).count(),
            usize::from(bad.is_some())
        );
        consumer(
            &p,
            "choose",
            if bad.is_some() {
                Call::NotClosed
            } else {
                Call::Applied
            },
        );
    }
}

#[test]
fn frame_bounds_cover_effects_outside_the_executed_path() {
    let src = "fn main()->u64 {let mut n=1; update(&mut n,true);return n;} fn update(p:&mut u64,b:bool) writes (); {if b {return;} return;}";
    let good = verify(src);
    consumer(&good, "update", Call::Applied);
    let bad = verify(&src.replace("} return;}", "} *p=7; return;}"));
    assert!(body(&bad, "update").cfg().all_obligations_proven());
    assert!(
        bad.diagnostics()
            .unwrap()
            .iter()
            .any(|d| d.function() == function(&bad, "update").id
                && matches!(d.check(), DiagnosticCheck::Frame { write: true, .. })
                && d.status() == Refuted)
    );
    consumer(&bad, "update", Call::NotClosed);
    assert_eq!((run(&good), run(&bad)), (1, 1));
}

const LOOP: &str = "fn main()->u64 {return count(3,false);} fn count(n:u64,skip:bool)->u64 ensures result==n; {let mut i=0; while i<n {invariant i<=n; if skip {i=i+1;continue;} i=i+1;} return i;}";
#[test]
fn invariant_entry_both_back_edges_and_exit_are_separate_checks() {
    // Each edge must agree with its own update, not a block ID from another unit.
    for (i, src) in [
        LOOP.to_owned(),
        LOOP.replace("i=0", "i=1"),
        LOOP.replace("i+1;continue", "i+2;continue"),
        LOOP.replace("} i=i+1", "} i=i+2"),
        LOOP.replace("return i;", "return 7;"),
    ]
    .iter()
    .enumerate()
    {
        let p = verify(src);
        let v = body(&p, "count");
        let mut origins = BTreeSet::new();
        let mut edges = BTreeSet::new();
        let mut entries = 0;
        let mut failures = 0;
        for c in v.cfg().obligations() {
            let K::LoopInvariantEstablished {
                invariant,
                back_edge,
            } = c.obligation().kind()
            else {
                continue;
            };
            origins.insert(invariant);
            if back_edge {
                assert!(edges.insert(c.block()));
                let edge = function(&p, "count")
                    .blocks
                    .iter()
                    .find(|b| b.id == c.block())
                    .unwrap();
                let changed = edge.instructions.iter().any(|ins| {
                    matches!(
                        ins.instruction,
                        VirInstruction::Constant {
                            value: VirConstant::U64(2),
                            ..
                        }
                    )
                });
                assert_eq!(!c.obligation().is_proven(), changed);
            } else {
                entries += 1;
            }
            if !c.obligation().is_proven() {
                assert_eq!(c.obligation().status(), Unknown);
                assert_eq!(back_edge, i != 1);
                failures += 1;
            }
        }
        assert_eq!(
            (origins.len(), entries, edges.len(), failures),
            (1, 1, 2, usize::from((1..=3).contains(&i)))
        );
        let [post] = v.postconditions() else { panic!() };
        assert_eq!(post.check().status, if i == 4 { Unknown } else { Proven });
        consumer(
            &p,
            "count",
            if i == 0 {
                Call::Applied
            } else {
                Call::NotClosed
            },
        );
        if i == 0 {
            assert!(v.cfg().closure_audited());
            assert_eq!(run(&p), 3);
        }
    }
    let zero = verify(&LOOP.replace("count(3,false)", "count(0,true)"));
    consumer(&zero, "count", Call::Applied);
    assert_eq!(run(&zero), 0);
}

#[test]
fn early_break_exports_only_the_written_prefix() {
    let src = include_str!("../spec/cases/verify/loop-arena-initialize.nera")
        .replace("p[i] = 42;", "if i == 3usize { break; } p[i] = 42;");
    for (read, expected) in [("p[1]", Call::Applied), ("p[3]", Call::NotClosed)] {
        let src = src.replace("let value = p[1];", &format!("let value = {read};"));
        let p = verify(&src);
        let v = body(&p, "initialize");
        let at = src.find(&format!("{read};")).unwrap();
        let mut found = false;
        for c in v.cfg().obligations() {
            let span = c.finding().source_span();
            if matches!(
                c.obligation().kind(),
                K::MemoryInitialized { .. } | K::ObjectValueBytesInitialized { .. }
            ) && span.start() < at + read.len()
                && span.end() > at
            {
                found = true;
                assert_eq!(c.obligation().is_proven(), expected == Call::Applied);
            }
        }
        assert!(found);
        consumer(&p, "initialize", expected);
        if expected == Call::Applied {
            assert_eq!(run(&p), 58);
        }
    }
}

#[test]
fn no_loop_closure_budget_cannot_publish_a_partial_report() {
    let p = verify_source(
        &SourceFile::from_text("audit.nera", LOOP),
        CfgAnalysisConfig {
            max_closure_audit_steps: 0,
            ..Default::default()
        },
    );
    let failure = p.failure().unwrap();
    let PreviewFailure::Verification(VerificationError::Cfg {
        function: id,
        error: CfgAnalysisError::ClosureAuditBudgetExceeded { limit: 0 },
    }) = failure
    else {
        panic!("{failure:?}")
    };
    assert_eq!(*id, function(&p, "count").id);
    assert_eq!(failure.reason(), DiagnosticReason::BudgetExhausted);
    assert!(p.verification().is_none() && p.counts().is_none());
}

#[test]
fn mutual_recursion_requires_final_recheck_of_the_whole_component() {
    let src = "fn main()->u64 {return even(0);} fn even(n:u64)->u64 ensures result==42; reads (); writes (); {if n==4 {return 42;} return odd(n+1);} fn odd(n:u64)->u64 {if n==3 {return 42;} return even(n+1);}";
    for (src, expected) in [
        (src.to_owned(), SccOutcome::Closed),
        (
            src.replace("n==3 {return 42", "n==3 {return 7"),
            SccOutcome::Unsupported,
        ),
        (src.to_owned(), SccOutcome::AnalysisBudget),
    ] {
        let mut config = CfgAnalysisConfig::default();
        if expected == SccOutcome::AnalysisBudget {
            config.summary_limits.max_body_analyses = 0;
        }
        let p = verify_source(&SourceFile::from_text("audit.nera", src), config);
        assert!(p.trust_report().unwrap().entries().is_empty());
        let closed = expected == SccOutcome::Closed;
        let members = ["even", "odd"].map(|name| function(&p, name).id);
        for name in ["even", "odd"] {
            let s = body(&p, name).summary();
            let a = s.recursion.as_ref().unwrap();
            assert_eq!(a.members.len(), 2);
            assert!(members.iter().all(|id| a.members.contains(id)));
            assert_eq!(a.outcome, expected);
            assert_eq!(a.final_recheck, closed);
            assert_eq!(s.state == SummaryState::Closed, closed);
            let [call] = s.call_uses.as_slice() else {
                panic!()
            };
            assert_eq!(
                call.outcome,
                if closed {
                    Call::Inductive
                } else {
                    Call::NotClosed
                }
            );
        }
        consumer(
            &p,
            "even",
            if closed {
                Call::Applied
            } else {
                Call::NotClosed
            },
        );
    }
}
