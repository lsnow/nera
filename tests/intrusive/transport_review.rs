//! Compare separately issued implementations, not two interpretations of
//! one proof. The application never sees the private representation.
use super::{
    parent_tree::{GARDEN, NURSERY, NURSERY_EXPLICIT},
    *,
};
use nera::session::{LinkError, ReuseKind};
#[path = "transport_review/checks.rs"]
mod checks;
#[path = "../support/transport_flow.rs"]
mod flow;

#[test]
fn omitted_result_or_insert_transfers_are_not_repaired_or_blamed_on_the_client() {
    let broken = SEARCH.replace("attach_owner(item,root);", "");
    let missing = RELOCATE.replace("attach_owner(item,next);", "");
    for (name, src, caller, session, site, message) in [
        (
            "search",
            &broken,
            "found",
            search(&broken, FOUND_MATCH),
            "let item=detach_owner",
            "conditional owner extraction requires a complete explicit transfer protocol",
        ),
        (
            "relocate",
            &missing,
            "rehome",
            rehome(&missing, REHOME_MATCH),
            "let next=detach_owner(root,b)",
            "owner detach requires",
        ),
    ] {
        let preview = session.verify(caller).unwrap();
        let first = preview.frontend_issues().first().unwrap();
        assert_eq!(first.kind(), FrontendIssueKind::Unsupported);
        assert_eq!(first.source_id(), session.sources().id(name));
        assert_eq!(
            first.diagnostic().primary_span().unwrap().start(),
            src.find(site).unwrap()
        );
        assert!(first.diagnostic().message().starts_with(message));
        let provider = CompilerSession::new(db(&[(name, src)]), Default::default()).unwrap();
        let Err(nera::session::ProviderError::Frontend(issues)) = provider.verify_provider(name)
        else {
            panic!("{name}")
        };
        assert_eq!(issues[0].diagnostic(), first.diagnostic());
    }
}

// Allocate in reverse order to separate physical identity from traversal order.
fn long_lists(n: usize, explicit: bool) -> String {
    use std::fmt::Write;
    let source = if explicit {
        RELOCATE_EXPLICIT
    } else {
        RELOCATE
    };
    let mut result = source.split_once("pub fn create").unwrap().0.to_owned();
    for factory in ["create", "empty"] {
        writeln!(
            result,
            "pub fn {factory}()->Own<List> {{ let nil=null<List>();"
        )
        .unwrap();
        for i in (0..n).rev() {
            writeln!(result, "let x{i}=alloc<List>(1); let p{i}=&raw mut *x{i};").unwrap();
        }
        let prior = |i: usize| {
            if i == 0 {
                "nil".to_owned()
            } else {
                format!("p{}", i - 1)
            }
        };
        for i in 0..n {
            let key = if factory == "create" && i + 2 == n {
                42
            } else {
                7
            };
            let next = if i + 1 == n {
                "nil".to_owned()
            } else {
                format!("p{}", i + 1)
            };
            writeln!(
                result,
                "x{i}.key={key}; x{i}.prev={}; x{i}.next={next};",
                prior(i)
            )
            .unwrap();
        }
        writeln!(result, "fold Chain(nil,nil,p{});", n - 1).unwrap();
        for i in (0..n).rev() {
            writeln!(result, "fold Chain(x{i},nil,{});", prior(i)).unwrap();
        }
        if explicit {
            for i in (0..n - 1).rev() {
                writeln!(result, "attach_owner(x{i},x{});", i + 1).unwrap();
            }
        }
        result.push_str("return x0; }\n");
    }
    result.push_str(&source[source.find("pub fn take").unwrap()..]);
    result
}

#[test]
fn inference_neither_spends_nor_bypasses_the_concrete_list_budget() {
    for explicit in [false, true] {
        let short = rehome(&long_lists(16, explicit), REHOME_MATCH)
            .verify("rehome")
            .unwrap();
        assert!(short.is_checked());
        let report = short.verification().unwrap();
        assert_eq!(
            report
                .functions()
                .values()
                .map(|f| f.cfg().obligations().len() + f.postconditions().len())
                .sum::<usize>(),
            3913
        );
        let large = rehome(&long_lists(19, explicit), REHOME_MATCH)
            .verify("rehome")
            .unwrap();
        assert_eq!(large.outcome(), verification::PreviewOutcome::Unproved);
        let d = large.diagnostics().unwrap().first().unwrap();
        let DiagnosticCheck::Resource(o) = d.check() else {
            panic!()
        };
        assert_eq!(
            d.source_span().start(),
            REHOME_MATCH.find("take(left,42)").unwrap()
        );
        assert_eq!(d.status(), Unknown);
        assert!(matches!(
            o.kind(),
            K::PredicateInterfaceValid { ensures: false, .. }
        ));
        assert_eq!(
            o.failure(),
            Some(ResourceFailure::Predicate(
                nera::verifier::PredicateError::Budget
            ))
        );
    }
}

// Origin IDs index the source map of one compilation, not the runtime loan.
// Compare copies only, after validation and link replay of both originals.
fn operation(op: &VirInstruction) -> VirInstruction {
    let mut copy = op.clone();
    match &mut copy {
        VirInstruction::LoanBeginChecked { effect, .. } | VirInstruction::LoanEnd { effect } => {
            effect.origin = VirOriginId::new(0)
        }
        _ => {}
    }
    copy
}

#[test]
fn inferred_providers_preserve_public_assumptions_and_every_actual_call_world() {
    for (name, old, new, client, app, answer) in [
        ("stream", STREAM_EXPLICIT, STREAM, "keep", KEEP, 42),
        ("double", DOUBLE_EXPLICIT, DOUBLE, "held", HELD, 42),
        ("search", SEARCH_EXPLICIT, SEARCH, "found", FOUND_MATCH, 42),
        (
            "relocate",
            RELOCATE_EXPLICIT,
            RELOCATE,
            "rehome",
            REHOME_MATCH,
            42,
        ),
        ("enclosed", ENCLOSED_EXPLICIT, ENCLOSED, "probe", PROBE, 43),
        ("nursery", NURSERY_EXPLICIT, NURSERY, "garden", GARDEN, 42),
    ] {
        compare(name, old, new, client, app, answer);
    }
}

#[test]
fn original_operands_survive_named_guards_sibling_reads_and_nonadjacent_delivery() {
    let (auto, explicit) = (flow::trees(NURSERY), flow::trees(NURSERY_EXPLICIT));
    assert!(
        auto.contains("if vacant")
            && auto.contains("if nil!=high")
            && auto.contains("let third=9;")
    );
    compare("nursery", &explicit, &auto, "garden", GARDEN, 42);
    let (auto, explicit) = (flow::lists(DOUBLE), flow::lists(DOUBLE_EXPLICIT));
    assert!(
        auto.contains("let present=end!=saved;")
            && auto.contains("let after_release=true;")
            && auto.contains("let unrelated=true;")
    );
    compare("double", &explicit, &auto, "held", HELD, 42);
}

fn compare(name: &str, old: &str, new: &str, client: &str, app: &str, answer: u64) {
    let issue = |text| {
        CompilerSession::new(db(&[(name, text)]), Default::default())
            .unwrap()
            .verify_provider(name)
            .unwrap()
    };
    let application = |inputs: &[(&str, &str)]| {
        CompilerSession::modules(db(inputs), Default::default(), format!("{client}::main")).unwrap()
    };
    let explicit = issue(old);
    let inferred = issue(new);
    let caller = application(&[(client, app)]);
    assert_eq!(caller.sources().entries().len(), 1);
    let proof = caller.verify_caller(client, &[explicit.root()]).unwrap();
    assert_eq!(
        proof.check_reuse(&caller, &[inferred.root()]),
        Ok(ReuseKind::Exact),
        "{name}"
    );
    let independent = caller.verify_caller(client, &[inferred.root()]).unwrap();
    assert_eq!(proof.verification_cost(), independent.verification_cost());
    assert_eq!(
        explicit.verification_cost(),
        inferred.verification_cost(),
        "{name}"
    );
    let before = application(&[(name, old), (client, app)]);
    let after = application(&[(name, new), (client, app)]);
    let first = before.analyze(client).unwrap();
    let second = after.analyze(client).unwrap();
    let before_cost = first.source_costs().unwrap();
    let after_cost = second.source_costs().unwrap();
    assert_eq!(before_cost[client], after_cost[client]);
    let c = after_cost[client];
    assert_eq!((c.contracts(), c.actions, c.lifetimes), (0, 0, 0));
    let (a, mut b) = (before_cost[name], after_cost[name]);
    assert!(a.statements > b.statements);
    b.statements = a.statements;
    b.code_lines = a.code_lines;
    assert_eq!(a, b, "{name}");
    assert!(
        matches!(after.link_application(&proof,&[],&[&explicit]),Err(LinkError::Input(s)) if s==name)
    );
    let left = before.link_application(&proof, &[], &[&explicit]).unwrap();
    let right = after.link_application(&proof, &[], &[&inferred]).unwrap();
    left.replay(&before).unwrap();
    right.replay(&after).unwrap();
    let x = left.preview().verification().unwrap();
    let y = right.preview().verification().unwrap();
    assert!(x.trust_report().entries().is_empty() && y.trust_report().entries().is_empty());
    assert_eq!(x.functions().len(), y.functions().len());
    for (id, old) in x.functions() {
        let new = &y.functions()[id];
        let (a, b) = (old.summary(), new.summary());
        assert_eq!(
            (&a.state, &b.state),
            (&SummaryState::Closed, &SummaryState::Closed)
        );
        assert!(a.audit_complete && b.audit_complete);
        assert_eq!(a.effects, b.effects, "{name} {id:?}");
        assert_eq!(a.normal_returns, b.normal_returns, "{name} {id:?}");
        assert_eq!(old.cfg().obligations().len(), new.cfg().obligations().len());
        assert_eq!(
            old.cfg().relation_queries().len(),
            new.cfg().relation_queries().len()
        );
        assert_eq!(a.call_uses.len(), b.call_uses.len());
        for (l, r) in a.call_uses.iter().zip(&b.call_uses) {
            assert_eq!(l.symbol, r.symbol);
            assert_eq!(l.outcome, r.outcome);
            assert_eq!(l.observation.mapping_loss, None);
            assert_eq!(r.observation.mapping_loss, None);
            assert_eq!(
                l.observation.worlds, r.observation.worlds,
                "{name} {}",
                l.symbol
            );
        }
    }
    let u = left.validated_unit().resolve().unwrap();
    let v = right.validated_unit().resolve().unwrap();
    // Compare all emitted operations, including unexecuted arms. Source
    // spans and HIR attribution deliberately differ.
    for (f, g) in u.runtime().functions.iter().zip(v.runtime().functions) {
        assert_eq!(f.blocks.len(), g.blocks.len());
        for (a, b) in f.blocks.iter().zip(&g.blocks) {
            assert_eq!(a.parameters, b.parameters);
            assert_eq!(a.terminator.terminator, b.terminator.terminator);
            assert_eq!(a.instructions.len(), b.instructions.len());
            for (old, new) in a.instructions.iter().zip(&b.instructions) {
                assert_eq!(
                    operation(&old.instruction),
                    operation(&new.instruction),
                    "{name} {} {:?}",
                    f.name,
                    a.id
                );
            }
        }
    }
    let run = interpret(u.runtime()).unwrap();
    let other = interpret(v.runtime()).unwrap();
    assert_eq!(run.values(), [VirRuntimeValue::U64(answer)]);
    assert_eq!(run.values(), other.values());
    assert_eq!(run.steps(), other.steps());
    assert!(
        run.trace()
            .iter()
            .map(|e| (e.function, e.block, e.point))
            .eq(other.trace().iter().map(|e| (e.function, e.block, e.point)))
    );
}
