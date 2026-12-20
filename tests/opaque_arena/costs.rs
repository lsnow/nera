use super::{
    caller::{app, provider, relay},
    fixture::{self, APP, FORWARD, LIBRARY},
};
use nera::verification::costs::{Work, measure};

#[test]
fn private_loop_inference_needs_no_new_import_or_caller_annotation() {
    use nera::{
        SourceFile, VirRuntimeValue, interpret, session::ReuseKind, verification::costs::SourceCost,
    };
    let inferred = LIBRARY
        .lines()
        .filter(|l| !l.trim_start().starts_with("invariant "))
        .collect::<Vec<_>>()
        .join("\n");
    let written =
        |text: &str| SourceCost::parse(&SourceFile::from_text("arena.nera", text), true).unwrap();
    let (before, after) = (written(LIBRARY), written(&inferred));
    assert_eq!((before.invariants, after.invariants), (2, 0));
    assert_eq!(
        (
            before.contracts(),
            before.actions,
            before.statements,
            before.asserts
        ),
        (
            after.contracts(),
            after.actions,
            after.statements,
            after.asserts
        )
    );
    let (original, old) = measure(|| provider(LIBRARY));
    let (replacement, new) = measure(|| provider(&inferred));
    assert_eq!(original.root(), replacement.root());
    assert!(!replacement.issued(original.root()));
    eprintln!("provider explicit {:?} automatic {:?}", old.work, new.work);
    let middle = relay(FORWARD);
    let r = middle.verify_caller("forward", &[original.root()]).unwrap();
    let source = app(APP, "app::main");
    let a = source
        .verify_caller("app", &[original.root(), r.relay().unwrap()])
        .unwrap();
    assert_eq!(
        r.check_reuse(&middle, &[replacement.root()]),
        Ok(ReuseKind::Exact)
    );
    assert_eq!(
        a.check_reuse(&source, &[replacement.root(), r.relay().unwrap()]),
        Ok(ReuseKind::Exact)
    );
    let session = fixture::session(&inferred, FORWARD, APP);
    assert!(session.link_application(&a, &[&r], &[&original]).is_err());
    let linked = session
        .link_application(&a, &[&r], &[&replacement])
        .unwrap();
    assert!(
        linked
            .preview()
            .trust_report()
            .unwrap()
            .entries()
            .is_empty()
    );
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(49)]
    );
}

#[test]
fn independent_measurements_do_not_charge_the_application_for_provider_work() {
    let (p, make) = measure(|| provider(LIBRARY));
    let (r, delegate) = measure(|| {
        relay(FORWARD)
            .verify_caller("forward", &[p.root()])
            .unwrap()
    });
    let s = app(APP, "app::main");
    let (a, application) = measure(|| {
        s.verify_caller("app", &[p.root(), r.relay().unwrap()])
            .unwrap()
    });
    let ((pc, rc, ac), read) = measure(|| {
        (
            p.verification_cost(),
            r.verification_cost(),
            a.verification_cost().unwrap(),
        )
    });
    assert_eq!(read.programs, 0);
    assert_eq!(read.work, Work::default());
    assert_eq!((pc.functions, ac.functions), (4, 7));
    assert!(rc.is_none());
    assert_eq!(
        (make.programs, delegate.programs, application.programs),
        (1, 0, 1)
    );
    assert_eq!(delegate.work, Work::default());
    assert_eq!(r.calls().len(), 4);
    let (_, reuse) = measure(|| a.check_reuse(&s, &[p.root(), r.relay().unwrap()]).unwrap());
    assert_eq!(reuse.programs, 0);
    assert_eq!(reuse.work, Work::default());
    let full = fixture::session(LIBRARY, FORWARD, APP);
    let (linked, link) = measure(|| full.link_application(&a, &[&r], &[&p]).unwrap());
    let (_, replay) = measure(|| linked.replay(&full).unwrap());
    assert_eq!((link.programs, replay.programs), (3, 3));
    assert_eq!(link.unattributed, replay.unattributed);
    assert_eq!(link.work, replay.work);
    assert_eq!(link.layers, replay.layers);
    assert_eq!(link.layers.len(), 5);
    // Both single-source proofs use source zero. Only the program ordinal
    // separates them from one another and from the closed application's files.
    let (closed, whole) = measure(|| full.verify("app").unwrap());
    assert_eq!(linked.preview(), &closed);
    for (run, isolated) in [(1, &make), (2, &application), (3, &whole)] {
        assert_eq!(isolated.programs, 1);
        assert_eq!(isolated.layers.len(), if run == 3 { 3 } else { 1 });
        for (&(ordinal, source), work) in &isolated.layers {
            assert_eq!(ordinal, 1);
            assert_eq!(link.layers.get(&(run, source)), Some(work));
        }
    }
    for counter in [
        (|w: &Work| w.cfg_attempts) as fn(&Work) -> u64,
        |w| w.block_visits,
        |w| w.journal_queries,
        |w| w.difference_queries,
        |w| w.difference_steps,
        |w| w.link_rounds,
        |w| w.accepted_rounds,
    ] {
        assert_eq!(
            counter(&link.work),
            counter(&make.work) + counter(&application.work) + counter(&whole.work)
        );
    }
    assert!(linked.preview().is_checked());
    assert_eq!(linked.preview().counts().unwrap().total(), 1821);
    assert_eq!(
        linked
            .preview()
            .verification_costs()
            .unwrap()
            .values()
            .map(|c| c.retained.total())
            .sum::<usize>(),
        1821
    );
    for (phase, m) in [
        ("provider", make),
        ("delegate", delegate),
        ("application", application),
        ("reuse", reuse),
        ("closed", whole),
        ("link", link),
        ("replay", replay),
    ] {
        assert!(!m.truncated);
        assert_eq!(
            m.layers.values().map(|w| w.difference_queries).sum::<u64>()
                + m.unattributed.difference_queries,
            m.work.difference_queries
        );
        eprintln!(
            "{phase} programs={} {:?} {:?}",
            m.programs, m.work, m.elapsed
        );
    }
    eprintln!("provider_final={pc:?} application_final={ac:?}");
}
