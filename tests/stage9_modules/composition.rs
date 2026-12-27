//! 9.R.II.1: freeze the evidence boundary, not a proposed new proof rule.
use super::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    session::ProviderError,
    verification::{
        VerificationPreview,
        costs::{SourceCost, measure},
    },
    verifier::{
        owner_sets::graph,
        resource_steps::{ReplayError, propose, replay},
    },
};
use std::fmt::Write;
#[path = "../support/composition/samples.rs"]
mod samples;
use samples::*;

fn edit(src: &str, before: &str, after: &str) -> String {
    assert_eq!(src.matches(before).count(), 1, "{before}");
    src.replace(before, after)
}

fn issue(s: Sample, src: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[(s.library, src)]), Default::default())
        .unwrap()
        .verify_provider(s.library)
}

fn checked(v: &VerificationPreview, s: Sample) -> VirFunctionId {
    assert!(v.is_checked(), "{}: {:?}", s.library, v.diagnostics());
    let proof = v.verification().unwrap();
    assert!(proof.trust_report().entries().is_empty());
    assert_eq!(proof.functions().len(), 2);
    for f in proof.functions().values() {
        assert!(f.is_verified() && f.cfg().all_obligations_proven());
        assert!(f.summary().audit_complete && f.summary().state == SummaryState::Closed);
    }
    let name = format!("{}::{}", s.library, s.operation);
    v.validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id
}

fn local_allocations(
    unit: &ValidatedVirUnit,
    id: VirFunctionId,
) -> (&VirBasicBlock, Vec<AbstractAllocationId>) {
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == id)
        .unwrap();
    let [block] = f.blocks.as_slice() else {
        panic!("expected one local block")
    };
    let allocations = block
        .instructions
        .iter()
        .filter_map(|op| match op.instruction {
            VirInstruction::Allocate { pointer_result, .. } => {
                Some(AbstractAllocationId::vir_allocation_site(pointer_result.id))
            }
            _ => None,
        })
        .collect();
    (block, allocations)
}

#[test]
fn closed_bodies_step_replay_and_strong_edges_have_different_domains() {
    let mut rows = String::from(
        "library lines statements asserts checks cfg visits journal diff steps execution replay strong\n",
    );
    for s in SAMPLES {
        let cost = SourceCost::parse(&SourceFile::from_text("lib.nera", s.source), true).unwrap();
        assert_eq!(
            (
                cost.functions,
                cost.annotation_lines,
                cost.actions,
                cost.contracts()
            ),
            (1, 0, 0, 0)
        );
        let session = s.full(s.source, "");
        let (v, m) = measure(|| session.verify("app").unwrap());
        assert_eq!(m.programs, 1);
        assert!(!m.truncated);
        let id = checked(&v, s);
        let unit = v.validated_unit().unwrap();
        let run = interpret(unit.resolve().unwrap().runtime()).unwrap();
        assert_eq!(run.values(), [VirRuntimeValue::U64(42)]);
        let w = m.work;
        write!(
            rows,
            "{} {} {} {} {} {} {} {} {} {} {}",
            s.library,
            cost.code_lines,
            cost.statements,
            cost.asserts,
            v.counts().unwrap().total(),
            w.cfg_attempts,
            w.block_visits,
            w.journal_queries,
            w.difference_queries,
            w.difference_steps,
            run.steps()
        )
        .unwrap();
        let plan = propose(&v, id, &mut LogicBudget::default());
        if s.library == REUSE.library {
            assert_eq!(plan, Err(ReplayError::Unsupported));
            rows.push_str(" unsupported -\n");
            continue;
        }
        let plan = plan.unwrap();
        let r = replay(&v, id, &plan, &mut LogicBudget::default()).unwrap();
        let mut budget = LogicBudget::default();
        budget
            .charge(MAX_SUBSTITUTION_NODES - r.logic_steps + 1)
            .unwrap();
        assert_eq!(replay(&v, id, &plan, &mut budget), Err(ReplayError::Budget));
        let mut exact = LogicBudget::default();
        exact
            .charge(MAX_SUBSTITUTION_NODES - r.logic_steps)
            .unwrap();
        assert_eq!(replay(&v, id, &plan, &mut exact), Ok(r));
        write!(rows, " {}/{}/{}", r.instructions, r.steps, r.logic_steps).unwrap();
        let result = graph::check(&v, id, &plan, &[], &mut LogicBudget::default());
        if s.library == BUCKETS.library {
            assert_eq!(result, Err(graph::Failure::Schema));
            rows.push_str(" schema\n");
        } else {
            let report = result.unwrap();
            assert_eq!(report.partition.replay, r);
            let (_, allocations) = local_allocations(unit, id);
            let mut order = 0;
            for (_, event) in report.observations {
                if let graph::Observation::Removed { vertex, .. } = event {
                    let index = allocations.iter().position(|v| *v == vertex).unwrap();
                    order = order * 10 + index as u64 + 1;
                }
            }
            assert_eq!(order, s.order);
            writeln!(rows, " {}", report.logic_steps).unwrap();
        }
    }
    assert_eq!(rows, include_str!("composition.txt"));
}

#[test]
fn one_static_site_is_executed_three_times_with_cleanup_before_each_reuse() {
    let s = REUSE;
    let v = s.full(s.source, "").verify("app").unwrap();
    let id = checked(&v, s);
    let unit = v.validated_unit().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == id)
        .unwrap();
    let mut alloc = None;
    let mut cleanup = None;
    for block in &f.blocks {
        for (i, ins) in block.instructions.iter().enumerate() {
            let site = VirTraceEvent {
                function: id,
                block: block.id,
                point: VirTracePoint::Instruction(i as u64),
            };
            match ins.instruction {
                VirInstruction::Allocate {
                    pointer_result,
                    permission_result,
                    ..
                } => assert!(
                    alloc
                        .replace((site, pointer_result.id, permission_result.id))
                        .is_none()
                ),
                VirInstruction::DropOwn {
                    pointer,
                    permission,
                    ..
                } => assert!(cleanup.replace((site, pointer, permission)).is_none()),
                VirInstruction::Free { .. } => panic!("expected lexical drop, not explicit free"),
                _ => {}
            }
        }
    }
    let (first, p, t) = alloc.unwrap();
    let (last, q, u) = cleanup.unwrap();
    assert_eq!((p, t), (q, u));
    let run = interpret(unit.resolve().unwrap().runtime()).unwrap();
    let events = run
        .trace()
        .iter()
        .copied()
        .filter(|e| *e == first || *e == last)
        .collect::<Vec<_>>();
    assert_eq!(events, [first, last].repeat(3));
}

#[test]
fn making_the_loop_bound_dynamic_preserves_safety_but_loses_the_summary() {
    use nera::verifier::summary::SummaryLoss::{AnalysisPrecision, ResourceProjection};
    let s = REUSE;
    let src = edit(
        &edit(s.source, "()->u64", "(input:u64)->u64"),
        "i<3",
        "i<input",
    );
    let v = s.full(&src, "3").verify("app").unwrap();
    assert!(v.is_checked());
    let proof = v.verification().unwrap();
    let runtime = v.validated_unit().unwrap().runtime();
    assert_eq!(runtime.functions.len(), 2);
    for f in runtime.functions {
        let summary = proof.functions()[&f.id].summary();
        let loss = if f.id == runtime.entry {
            assert_eq!(summary.call_uses.len(), 1);
            assert_eq!(summary.call_uses[0].outcome, CallSummaryOutcome::NotClosed);
            ResourceProjection
        } else {
            let cfg = proof.functions()[&f.id].cfg();
            assert_eq!(cfg.widened_blocks().len(), 2);
            assert!(cfg.widened_blocks().iter().all(|id| {
                cfg.guarded_precision_losses()[id]
                    .contains(&nera::verifier::GuardedStatePrecisionLoss::LoopWidening)
            }));
            assert!(summary.pool_proof().is_none());
            AnalysisPrecision
        };
        assert_eq!(summary.state, SummaryState::Unknown(vec![loss]));
    }
    assert!(matches!(issue(s,&src),Err(ProviderError::Unclosed(name)) if name=="reuse::repeat"));
}

#[test]
fn a_signed_nullary_body_is_not_an_importable_word_operation() {
    for (s, init, replacement, argument) in [
        (ROTATION, "c.key=50;", "c.key=input;", "50"),
        (BUCKETS, "b.key=43;", "b.key=input;", "43"),
        (EVICTION, "b.key=20;", "b.key=input;", "20"),
        (DIAMOND, "b.value=1;", "b.value=input;", "1"),
        (REUSE, "*p=i;", "*p=input;", "3"),
    ] {
        let original = issue(s, s.source).unwrap();
        assert_eq!(original.verified_function_count(), 1);
        let result = app(&s.client("")).verify_caller("app", &[original.root()]);
        assert!(matches!(result, Err(CallerError::Import(ref name)) if name == s.operation));

        // A separate source and fresh signature. The real argument supplies
        // a stored value; no container crosses the interface.
        let source = edit(
            &edit(s.source, "()->u64", "(input:u64)->u64"),
            init,
            replacement,
        );
        let provider = issue(s, &source).unwrap();
        let caller = app(&s.client(argument));
        let proof = caller.verify_caller("app", &[provider.root()]).unwrap();
        assert_eq!(proof.calls().len(), 1);
        let full = s.full(&source, argument);
        let linked = full.link_application(&proof, &[], &[&provider]).unwrap();
        let r = linked
            .replay_protocols(&full, &mut LogicBudget::default())
            .unwrap();
        assert_eq!((r.sites, r.observations, r.unreachable), (1, 1, 0));
        assert_eq!(r.caller.operations.len(), 1);
        let op = r.caller.operations.values().next().unwrap();
        assert!(
            op.inputs.is_empty()
                && op.buffers.is_empty()
                && op.branches.iter().all(|b| b.flows.is_empty())
        );
        checked(linked.preview(), s);
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn adjacent_errors_fail_at_the_written_assertion_before_signature_issue() {
    use ObligationStatus::{Refuted, Unknown};
    for (s, old, new, at, status) in [
        (
            ROTATION,
            "b.parent=px;",
            "b.parent=py;",
            "assert b.parent==px;",
            Unknown,
        ),
        (
            BUCKETS,
            "next.odd=second;",
            "next.odd=first;",
            "assert next.odd==pb;",
            Unknown,
        ),
        (
            EVICTION,
            "b.chain=c.chain;",
            "b.chain=pc;",
            "assert b.chain==pa;",
            Unknown,
        ),
        (
            DIAMOND,
            "d.refs=d.refs+18446744073709551615; free(c);",
            "d.refs=d.refs+0; free(c);",
            "assert d.refs==0;",
            Refuted,
        ),
    ] {
        let src = edit(s.source, old, new);
        let v = s.full(&src, "").verify("app").unwrap();
        let Err(ProviderError::Unproved(ds)) = issue(s, &src) else {
            panic!("{}", s.library)
        };
        for diagnostics in [v.diagnostics().unwrap(), &ds] {
            let d = diagnostics.first().unwrap();
            assert_eq!(d.status(), status);
            assert_eq!(d.source_span().start(), src.find(at).unwrap());
            assert!(
                matches!(d.check(), DiagnosticCheck::Resource(o) if matches!(o.kind(),ResourceObligationKind::CheckTrue{..}))
            );
        }
    }
}

#[test]
fn undeclared_semantics_need_separate_checks_even_on_these_fixed_inputs() {
    for (s, old, new, before, assertion, strong_links) in [
        (
            ROTATION,
            "b.key=20;",
            "b.key=42;",
            "let answer=y.key;",
            "assert b.key<y.key;",
            Some(6),
        ),
        (
            BUCKETS,
            "b.key=43;",
            "b.key=44;",
            "let answer=a.key;",
            "assert b.key==43;",
            None,
        ),
        (
            EVICTION,
            "c.next=nil;",
            "c.next=pa;",
            "let answer=c.key;",
            "assert c.next==nil;",
            Some(7),
        ),
        (
            DIAMOND,
            "b.left=pd;",
            "b.left=nil;",
            "assert d.refs==2;",
            "assert b.left==pd;",
            Some(3),
        ),
    ] {
        let changed = edit(s.source, old, new);
        let v = s.full(&changed, "").verify("app").unwrap();
        let id = checked(&v, s);
        issue(s, &changed).unwrap();
        if let Some(links) = strong_links {
            let p = propose(&v, id, &mut LogicBudget::default()).unwrap();
            let r = graph::check(&v, id, &p, &[], &mut LogicBudget::default()).unwrap();
            assert!(
                matches!(r.observations[0].1, graph::Observation::Published {non_null,..} if non_null==links)
            );
        }
        // Only add a local witness; the existing checks remain in both versions.
        let require = |src: &str| edit(src, before, &format!("{assertion} {before}"));
        issue(s, &require(s.source)).unwrap();
        let negative = require(&changed);
        let Err(ProviderError::Unproved(ds)) = issue(s, &negative) else {
            panic!("{}", s.library)
        };
        assert_eq!(
            ds[0].source_span().start(),
            negative.find(assertion).unwrap()
        );
        assert!(
            matches!(ds[0].check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),ResourceObligationKind::CheckTrue{..}))
        );
    }
}

#[test]
fn redirecting_the_bucket_after_eviction_passes_the_final_checks_but_not_strong_edges() {
    // Same final assertions, but a live source still points to c at its drop.
    let s = EVICTION;
    let src = edit(
        s.source,
        "b.chain=c.chain; c.chain=nil;\n    free(c);",
        "let rest=c.chain; c.chain=nil; free(c); b.chain=rest;",
    );
    let v = s.full(&src, "").verify("app").unwrap();
    let id = checked(&v, s);
    let p = propose(&v, id, &mut LogicBudget::default()).unwrap();
    let (block, allocations) = local_allocations(v.validated_unit().unwrap(), id);
    let drop = block
        .instructions
        .iter()
        .position(|op| matches!(op.instruction, VirInstruction::ObjectDrop { .. }))
        .unwrap();
    assert_eq!(
        graph::check(&v, id, &p, &[], &mut LogicBudget::default()),
        Err(graph::Failure::Incoming {
            site: VirLocation::Instruction {
                function: id,
                block: block.id,
                ordinal: drop as u64
            },
            target: allocations[2],
            edge: graph::Edge {
                source: allocations[1],
                field: VirFieldId::new(3)
            },
        })
    );
}

#[test]
fn expression_layout_and_induction_limits_precede_any_resource_proof() {
    use FrontendIssueKind::{Elaboration, Unsupported};
    for (s, old, new, kind, at, message) in [
        (
            ROTATION,
            "b.parent=px;",
            "middle.parent=px;",
            Elaboration,
            "middle.parent",
            "assignment destination is not mutable",
        ),
        (
            ROTATION,
            "let middle=y.left;\n    x.right=middle; b.parent=px;",
            "let mut middle=y.left;\n    x.right=middle; middle.parent=px;",
            Elaboration,
            ".parent",
            "named field projection requires a struct",
        ),
        (
            BUCKETS,
            "let next=alloc<Pair>(1);",
            "let n=2usize; let next=alloc<Pair>(n);",
            Unsupported,
            "n",
            "Core0 allocation count must be an integer literal",
        ),
        (
            BUCKETS,
            "alloc<Pair>(1)",
            "alloc<Pair>(2)",
            Unsupported,
            "alloc<Pair>(2)",
            "alloc requires u64 storage or one fixed aggregate with supported resource leaves; repeated aggregates and nested tagged payloads are not supported",
        ),
        (
            DIAMOND,
            "d.refs+18446744073709551615; free(b);",
            "d.refs-1; free(b);",
            Unsupported,
            "-",
            "this expression feature is valid Nera syntax but is not supported by the current frontend",
        ),
        (
            REUSE,
            "while i<3 {",
            "while i<3 { invariant i<=3;",
            Unsupported,
            "invariant i<=3;",
            "loop invariant is outside the structured stable-resource induction profile",
        ),
    ] {
        let src = edit(s.source, old, new);
        let (v, m) = measure(|| s.full(&src, "").verify("app").unwrap());
        assert_eq!(m.programs, 0);
        assert!(v.validated_unit().is_none() && v.verification().is_none());
        let Err(ProviderError::Frontend(ds)) = issue(s, &src) else {
            panic!("{}", s.library)
        };
        for issues in [v.frontend_issues(), &ds] {
            let first = &issues[0];
            assert_eq!(first.kind(), kind);
            assert_eq!(first.diagnostic().message(), message);
            let span = first.diagnostic().primary_span().unwrap();
            assert_eq!(&src[span.start()..span.end()], at);
        }
    }
}
