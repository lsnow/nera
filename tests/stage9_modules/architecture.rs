//! 9.R.1: observe actual imports, not declarations. Each edited provider
//! must be verified from scratch; the inventory never authorizes a call.
use super::*;
use ResourceObligationKind as K;
use nera::{
    interface_contract::EffectTarget,
    predicate_logic::{LogicBudget, LogicError, inductive::evaluation::BranchError},
    session::ProviderError,
    verifier::{PredicateError, inductive::extraction::sequence::SequenceSpec},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

const NURSERY: &str = include_str!("../../spec/cases/modules/intrusive/nursery.nera");
const EXPLICIT: &str = include_str!("../support/nursery-explicit.nera");
const GARDEN: &str = include_str!("../../spec/cases/modules/intrusive/garden.nera");

fn targets(set: &BTreeSet<EffectTarget>) -> String {
    if set.is_empty() {
        return "-".into();
    }
    set.iter()
        .map(|target| match target {
            EffectTarget::Fresh => "fresh".into(),
            EffectTarget::Parameter(i) => format!("p{i}"),
            EffectTarget::ResultBuffer(i) => format!("out{i}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}

pub(super) const CASES: [(&str, &str, &str, &str); 11] = [
    ("bump", BUMP, "app", ARENA),
    ("pool", POOL, "app", CLIENT),
    ("buddy", BUDDY, "app", ALLOCATE),
    ("regions", REGIONS, "app", PAGE),
    ("graph", GRAPH, "app", WALK),
    (
        "chain",
        include_str!("../../spec/cases/modules/intrusive/chain.nera"),
        "client",
        include_str!("../../spec/cases/modules/intrusive/client.nera"),
    ),
    (
        "splice",
        include_str!("../../spec/cases/modules/intrusive/splice.nera"),
        "exchange",
        include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
    ),
    (
        "double",
        include_str!("../../spec/cases/modules/intrusive/double.nera"),
        "held",
        include_str!("../../spec/cases/modules/intrusive/held.nera"),
    ),
    ("relocate", LIST, "rehome", REHOME),
    (
        "orchard",
        include_str!("../../spec/cases/modules/intrusive/orchard.nera"),
        "harvest",
        include_str!("../../spec/cases/modules/intrusive/harvest.nera"),
    ),
    ("nursery", NURSERY, "garden", GARDEN),
];

#[test]
fn observed_public_dispositions_are_not_identified_by_their_may_effects() {
    let mut rows = String::from("operation calls exit read write free\n");
    let mut by_effects = BTreeMap::new();
    for (lib, source, client, app) in CASES {
        let signed = provider(lib, source);
        let only = caller(client, app, "main");
        let proof = only.verify_caller(client, &[signed.root()]).unwrap();
        let imports = &proof.assumptions()[lib];
        let mut counts = BTreeMap::new();
        for call in proof.calls() {
            *counts.entry(&call.target).or_insert(0usize) += 1;
        }
        for (key, count) in counts {
            let InterfaceDeclarationIdentity::Named { module, name } = key else {
                panic!()
            };
            assert_eq!(module.path, [lib]);
            let effect = &imports.effects[key];
            assert_eq!(effect, &signed.root().effects()[key]);
            let exit = imports
                .exits
                .get(key)
                .map_or_else(|| "-".into(), |e| format!("{e:?}"));
            let read = targets(&effect.may_read);
            let write = targets(&effect.may_write);
            let free = targets(&effect.may_free);
            writeln!(rows, "{lib}::{name} {count} {exit} {read} {write} {free}").unwrap();
            by_effects
                .entry((read, write, free))
                .or_insert_with(BTreeSet::new)
                .insert(exit);
        }
    }
    assert_eq!(rows, include_str!("dispositions.txt"));
    // Count the word-only protocol as one effect set but not as an exit.
    let mut exits = by_effects
        .values()
        .flatten()
        .map(String::as_str)
        .collect::<BTreeSet<_>>();
    assert!(exits.remove("-"));
    assert_eq!(exits.len(), 22);
    assert_eq!(by_effects.len(), 15);
    assert_eq!(by_effects.values().filter(|s| s.len() > 1).count(), 7);
}

fn edit(source: &str, old: &str, new: &str) -> String {
    assert_eq!(source.matches(old).count(), 1);
    source.replace(old, new)
}

fn issue(lib: &str, source: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[(lib, source)]), Default::default())
        .unwrap()
        .verify_provider(lib)
}

fn rejected_transfer(lib: &str, source: &str, site: &str) {
    let Err(ProviderError::Unproved(ds)) = issue(lib, source) else {
        panic!("{lib}: expected a verifier failure")
    };
    let at = source.find(site).unwrap();
    assert!(
        ds.iter().any(|d| {
            let DiagnosticCheck::Resource(o) = d.check() else {
                return false;
            };
            d.source_span().start() == at
                && d.status() == ObligationStatus::Unknown
                && matches!(o.kind(), K::PredicateCarrierMovable { .. })
        }),
        "{lib}: {:?}",
        ds.first()
    );
}

#[test]
fn opening_at_the_write_and_closing_at_the_exit_are_separate_debts() {
    const BODY: &str = "unfold Live(p);\n    p.cursor=0usize;\n    fold Live(p);";
    let reset = |source: &str| {
        let v = caller_with_library("bump", source, "app", ARENA)
            .verify("app")
            .unwrap();
        let f = v
            .validated_unit()
            .unwrap()
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == "bump::reset")
            .unwrap();
        assert_eq!(f.blocks.len(), 1);
        let ops = f.blocks[0]
            .instructions
            .iter()
            .map(|i| i.instruction.clone())
            .collect::<Vec<_>>();
        (v, ops)
    };
    let (original, baseline) = reset(BUMP);
    assert!(original.is_checked());
    assert!(
        baseline
            .iter()
            .any(|i| matches!(i, VirInstruction::Write { .. }))
    );
    enum Failure {
        Write,
        Return,
        Close,
    }
    for (body, failure) in [
        ("p.cursor=0usize; fold Live(p);", Failure::Write),
        ("p.cursor=0usize;", Failure::Write),
        ("unfold Live(p); p.cursor=0usize;", Failure::Return),
        (
            "unfold Live(p); p.cursor=9usize; fold Live(p);",
            Failure::Close,
        ),
    ] {
        let source = edit(BUMP, BODY, body);
        let (preview, runtime) = reset(&source);
        assert!(!preview.is_checked());
        let start = BUMP.find(BODY).unwrap();
        let at = |s: &str| start + source[start..].find(s).unwrap();
        if !matches!(failure, Failure::Close) {
            assert_eq!(runtime, baseline);
        }
        let Err(ProviderError::Unproved(ds)) = issue("bump", &source) else {
            panic!("{body}")
        };
        assert!(
            ds.iter().any(|d| {
                let DiagnosticCheck::Resource(o) = d.check() else {
                    return false;
                };
                let pos = d.source_span().start();
                match failure {
                    Failure::Close => {
                        pos == start + body.rfind("fold Live(p);").unwrap()
                            && d.status() == ObligationStatus::Unknown
                            && matches!(o.kind(), K::PredicateActionValid { .. })
                            && o.failure()
                                == Some(ResourceFailure::Predicate(
                                    PredicateError::UnprovedRepresentation,
                                ))
                    }
                    Failure::Return => {
                        pos == at("return;")
                            && d.status() == ObligationStatus::Unknown
                            && matches!(o.kind(), K::PredicateInterfaceValid { ensures: true, .. })
                            && o.failure()
                                == Some(ResourceFailure::Predicate(PredicateError::MissingHolder))
                    }
                    Failure::Write => {
                        pos == at("p.cursor=")
                            && d.status() == ObligationStatus::Refuted
                            && matches!(o.kind(), K::PermissionAvailable { .. })
                    }
                }
            }),
            "{body}: {:?}",
            ds.first()
        );
    }
}

fn caller_with_library(lib: &str, source: &str, client: &str, app: &str) -> CompilerSession {
    CompilerSession::modules(
        db(&[(lib, source), (client, app)]),
        Default::default(),
        format!("{client}::main"),
    )
    .unwrap()
}

// Compare both explicit bodies, not just the number of constants: lowering
// also introduces boolean constants for control flow.
fn check_explicit_paths(word: &VirFunction, boolean: &VirFunction) {
    use VirInstruction as I;
    let (mut changed, mut detach, mut attach) = (0, 0, 0);
    assert_eq!(word.blocks.len(), boolean.blocks.len());
    for (a, b) in word.blocks.iter().zip(&boolean.blocks) {
        assert_eq!(a.id, b.id);
        assert_eq!(a.parameters, b.parameters);
        assert_eq!(a.terminator.terminator, b.terminator.terminator);
        assert_eq!(a.instructions.len(), b.instructions.len());
        for (left, right) in a.instructions.iter().zip(&b.instructions) {
            if let (
                I::Constant {
                    result: x,
                    value: VirConstant::U64(7),
                },
                I::Constant {
                    result: y,
                    value: VirConstant::Bool(true),
                },
            ) = (&left.instruction, &right.instruction)
            {
                assert_eq!(x.id, y.id);
                changed += 1;
                continue;
            }
            assert_eq!(left.instruction, right.instruction);
            match left.instruction {
                I::PermissionDetachAt { .. } => detach += 1,
                I::PermissionAttachAt { .. } => attach += 1,
                _ => {}
            }
        }
    }
    assert_eq!((changed, detach, attach), (1, 1, 1));
}

#[test]
fn both_redundant_bindings_survive_inference_and_all_four_structural_paths() {
    let add = |source: &str, value: &str| {
        edit(
            source,
            "let slot=target.right;",
            &format!("let slot=target.right; let unused={value};"),
        )
    };
    // Exact 9.R.1 inputs: both inferred variants failed in HIR and the
    // explicit integer variant also failed independently at the detach.
    let old = provider("nursery", NURSERY);
    let client = caller("garden", GARDEN, "main");
    let proof = client.verify_caller("garden", &[old.root()]).unwrap();
    let check = |changed: String| {
        let new = provider("nursery", &changed);
        assert_eq!(
            proof.check_reuse(&client, &[new.root()]),
            Ok(ReuseKind::Exact)
        );
        let full = caller_with_library("nursery", &changed, "garden", GARDEN);
        let linked = full.link_application(&proof, &[], &[&new]).unwrap();
        linked.replay(&full).unwrap();
        let report = linked.preview().verification().unwrap();
        let resolved = linked.validated_unit().resolve().unwrap();
        let unit = resolved.runtime();
        let f = unit
            .functions
            .iter()
            .find(|f| f.name == "nursery::graft")
            .unwrap();
        assert_eq!(report.functions()[&f.id].cfg().returns().len(), 4);
        assert_eq!(
            interpret(unit).unwrap().values(),
            [VirRuntimeValue::U64(42)]
        );
        f.clone()
    };
    for source in [EXPLICIT, NURSERY] {
        check_explicit_paths(&check(add(source, "7")), &check(add(source, "true")));
    }
}

// The two sides use the same unmodified application. Timing is informational;
// equal work and public obligations must not depend on the spelling of moves.
#[test]
fn inferred_transport_and_public_replay_account_for_different_kinds_of_work() {
    use nera::verification::costs::measure;
    let mut previous = None;
    for (mode, text) in [("explicit", EXPLICIT), ("inferred", NURSERY)] {
        let (signed, issue) = measure(|| provider("nursery", text));
        let client = caller("garden", GARDEN, "main");
        let (proof, independent) =
            measure(|| client.verify_caller("garden", &[signed.root()]).unwrap());
        let full = caller_with_library("nursery", text, "garden", GARDEN);
        let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
        let (_, original) = measure(|| linked.replay(&full).unwrap());
        let (report, compared) = measure(|| {
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
        });
        assert_eq!(
            (
                issue.programs,
                independent.programs,
                original.programs,
                compared.programs
            ),
            (1, 1, 3, 4)
        );
        assert_eq!((report.caller.logic_steps, report.logic_steps), (21, 63));
        assert_eq!(
            compared.work.cfg_attempts,
            original.work.cfg_attempts + independent.work.cfg_attempts
        );
        assert_eq!(
            compared.work.journal_queries,
            original.work.journal_queries + independent.work.journal_queries
        );
        for (stage, m) in [
            ("issue", &issue),
            ("caller", &independent),
            ("replay", &original),
            ("compare", &compared),
        ] {
            eprintln!(
                "transport {mode} {stage} cfg={} journal={} diff={} total_ns={}",
                m.work.cfg_attempts,
                m.work.journal_queries,
                m.work.difference_queries,
                m.elapsed.as_nanos()
            );
        }
        let evidence = (
            report,
            issue.work,
            independent.work,
            original.work,
            compared.work,
        );
        if let Some(old) = previous.replace(evidence) {
            assert_eq!(previous.as_ref(), Some(&old))
        }
    }
}

#[test]
fn reordering_independent_link_writes_preserves_the_two_insertion_equations() {
    let changed = edit(
        LIST,
        "item.next=b; next.prev=x;",
        "next.prev=x; item.next=b;",
    );
    let equations = |source: &str| {
        let session =
            CompilerSession::new(db(&[("relocate", source)]), Default::default()).unwrap();
        let signed = session.verify_provider("relocate").unwrap();
        let spec = session
            .verify_provider_sequence(
                &signed,
                "insert",
                SequenceSpec::after_root(),
                &mut LogicBudget::default(),
            )
            .unwrap();
        assert_eq!(spec.equations.len(), 2);
        let client = caller("rehome", REHOME, "main");
        let proof = client.verify_caller("rehome", &[signed.root()]).unwrap();
        let full = caller_with_library("relocate", source, "rehome", REHOME);
        let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        spec.equations
    };
    assert_eq!(equations(LIST), equations(&changed));
    let bad = edit(
        &changed,
        "next.prev=x; item.next=b;",
        "next.prev=a; item.next=b;",
    );
    rejected_transfer("relocate", &bad, "let next=detach_owner(root,b);");
}

#[test]
fn incoming_edges_can_be_redirected_in_either_order_but_not_after_deletion() {
    // Move entire operations, including the original predicate actions.
    // Only the placement of the release differs in the negative case.
    let a = "    unfold Edge(a,y,z);\n    a.jump=y;\n    fold Edge(a,y,y);\n";
    let b = "    unfold Edge(b,x,z);\n    b.jump=x;\n    fold Edge(b,x,x);\n";
    let c = "    unfold Edge(c,home,y);\n    unfold Edge(home,home,c); finish Edge(home,home,c);\n    free(c); finish Edge(c,home,y);\n";
    let before = format!("{a}{b}{c}");
    let changed = edit(GRAPH, &before, &format!("{b}{a}{c}"));
    let signed = provider("graph", &changed);
    let only = caller("app", WALK, "main");
    let proof = only.verify_caller("app", &[signed.root()]).unwrap();
    let full = caller_with_library("graph", &changed, "app", WALK);
    let linked = full.link_application(&proof, &[], &[&signed]).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );

    let early = edit(GRAPH, &before, &format!("{b}{c}{a}"));
    let Err(ProviderError::Unproved(ds)) = issue("graph", &early) else {
        panic!()
    };
    let at = early.rfind("unfold Edge(a,y,z);").unwrap();
    let failure = PredicateError::InductiveBranch(BranchError::Logic(LogicError::Unproved));
    assert!(
        ds.iter().any(|d| {
            let DiagnosticCheck::Resource(o) = d.check() else {
                return false;
            };
            d.source_span().start() == at
                && d.status() == ObligationStatus::Unknown
                && matches!(o.kind(), K::PredicateActionValid { .. })
                && o.failure() == Some(ResourceFailure::Predicate(failure))
        }),
        "{:?}",
        ds.first()
    );
}
