use super::{
    caller::{app, provider, relay},
    fixture::{self, APP, FORWARD, LIBRARY},
    independent_baseline::direct_initialization,
};
use nera::{
    SourceFile, VirRuntimeValue, interpret,
    session::{
        CompilerSession, LinkError as E, LinkStep, ReuseError, ReuseKind, VerifiedCaller,
        VerifiedProvider,
    },
    source::{SourceDatabase, SourceInput},
};

fn proofs() -> (VerifiedProvider, VerifiedCaller, VerifiedCaller) {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let a = app(APP, "app::main")
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    (p, r, a)
}

#[test]
fn same_caller_evidence_links_against_two_real_implementations() {
    let (p, r, a) = proofs();
    let first = fixture::session(LIBRARY, FORWARD, APP);
    let direct = direct_initialization();
    let second = fixture::session(&direct, FORWARD, APP);
    let new = provider(&direct);
    let left = first.link_application(&a, &[&r], &[&p]).unwrap();
    let right = second.link_application(&a, &[&r], &[&new]).unwrap();
    assert_eq!(left.steps(), right.steps());
    assert_eq!(
        left.steps(),
        &[
            LinkStep::Provider {
                root: "arena".into(),
                modules: vec!["arena".into()]
            },
            LinkStep::Caller {
                module: "forward".into(),
                imports: vec!["arena".into()],
                reuse: ReuseKind::Exact
            },
            LinkStep::Caller {
                module: "app".into(),
                imports: vec!["arena".into(), "forward".into()],
                reuse: ReuseKind::Exact
            },
        ]
    );
    assert_ne!(left.validated_unit(), right.validated_unit());
    for (session, linked) in [(&first, &left), (&second, &right)] {
        let analysis = session.analyze("app").unwrap();
        assert!(
            linked
                .preview()
                .checked_evidence_identity(&analysis)
                .is_some()
        );
        let unit = linked.validated_unit().resolve().unwrap();
        assert_eq!(
            interpret(unit.runtime()).unwrap().values(),
            [VirRuntimeValue::U64(49)]
        );
    }
    left.replay(&first).unwrap();
    assert_eq!(left.replay(&second), Err(E::Input("arena".into())));
    assert_eq!(
        second.link_application(&a, &[&r], &[&p]).unwrap_err(),
        E::Input("arena".into())
    );
    assert_eq!(
        first.link_application(&a, &[&r], &[&new]).unwrap_err(),
        E::Input("arena".into())
    );
}

#[test]
fn direct_app_compatibility_does_not_discharge_a_stronger_relay_dependency() {
    let (p, _, a) = proofs();
    let stronger = LIBRARY.replace(
        "ensures len(result)<=count;",
        "ensures len(result)<=count; ensures len(result)<=6usize;",
    );
    let strict = provider(&stronger);
    let old = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let selected = fixture::session(&stronger, FORWARD, APP);
    let refined = selected.link_application(&a, &[&old], &[&strict]).unwrap();
    assert!(refined.steps()[1..].iter().all(|step| matches!(
        step,
        LinkStep::Caller {
            reuse: ReuseKind::Refinement,
            ..
        }
    )));
    let r = relay(FORWARD)
        .verify_caller("forward", &[strict.root()])
        .unwrap();
    assert_eq!(
        a.check_reuse(&app(APP, "app::main"), &[p.root(), r.relay().unwrap()]),
        Ok(ReuseKind::Exact)
    );
    let full = fixture::session(LIBRARY, FORWARD, APP);
    assert!(
        matches!(full.link_application(&a,&[&r],&[&p]),Err(E::Import{caller,error:ReuseError::Incompatible{..}}) if caller=="forward")
    );
}

#[test]
fn link_requires_exact_coverage_of_sources_and_proofs() {
    let (p, r, a) = proofs();
    let full = fixture::session(LIBRARY, FORWARD, APP);
    let link = |rs: &[&VerifiedCaller], ps: &[&VerifiedProvider]| {
        full.link_application(&a, rs, ps).unwrap_err()
    };
    assert_eq!(link(&[], &[&p]), E::MissingProof("forward".into()));
    assert_eq!(link(&[&r], &[]), E::MissingProof("arena".into()));
    assert_eq!(link(&[&r, &r], &[&p]), E::Duplicate("forward".into()));
    assert_eq!(link(&[&r], &[&p, &p]), E::Duplicate("arena".into()));
    let partial = app(APP, "app::main");
    assert_eq!(
        partial.link_application(&a, &[&r], &[&p]).unwrap_err(),
        E::MissingSource("arena".into())
    );
    let changed = fixture::session(LIBRARY, &format!("{FORWARD}\n"), APP);
    let entry = fixture::session_entry(LIBRARY, FORWARD, APP, "app::empty");
    for (session, name) in [(changed, "forward"), (entry, "app")] {
        assert_eq!(
            session.link_application(&a, &[&r], &[&p]).unwrap_err(),
            E::Import {
                caller: name.into(),
                error: ReuseError::CallerInput
            }
        );
    }
    let mut request = full.requested().clone();
    request.analysis.max_summary_evidence = 0;
    let other = CompilerSession::modules(full.sources().clone(), request, "app::main").unwrap();
    assert_eq!(
        other.link_application(&a, &[&r], &[&p]).unwrap_err(),
        E::Input("arena".into())
    );
}

#[test]
fn separately_valid_delegations_cannot_form_a_cycle_at_link_time() {
    let (p, r, a) = proofs();
    let extra = "module other; use arena::Arena; use arena::Ready; use forward::create; pub fn construct()->Own<Arena> ensures Ready(result); { return create(); }";
    let input = SourceInput::new("other", SourceFile::from_text("other.nera", extra));
    let other = CompilerSession::new(
        SourceDatabase::new(vec![input.clone()]).unwrap(),
        Default::default(),
    )
    .unwrap()
    .verify_caller("other", &[p.root(), r.relay().unwrap()])
    .unwrap();
    let source = FORWARD
        .replace("arena::make", "other::construct")
        .replace("return make()", "return construct()");
    let cycle = relay(&source)
        .verify_caller("forward", &[p.root(), other.relay().unwrap()])
        .unwrap();
    let complete = |forward| {
        let mut db = fixture::session(LIBRARY, forward, APP)
            .sources()
            .entries()
            .to_vec();
        db.push(input.clone());
        CompilerSession::modules(
            SourceDatabase::new(db).unwrap(),
            Default::default(),
            "app::main",
        )
        .unwrap()
    };
    let full = complete(&source);
    for relays in [[&cycle, &other], [&other, &cycle]] {
        assert_eq!(
            full.link_application(&a, &relays, &[&p]).unwrap_err(),
            E::Cycle("forward".into())
        );
    }
    let acyclic = complete(FORWARD);
    assert_eq!(
        acyclic
            .link_application(&a, &[&r, &other], &[&p])
            .unwrap_err(),
        E::Unused("other".into())
    );
    assert_eq!(
        acyclic.link_application(&a, &[&r], &[&p]).unwrap_err(),
        E::MissingProof("other".into())
    );
}

#[test]
fn source_closed_provider_replays_all_its_private_dependencies_together() {
    let (p, r, a) = proofs();
    let full = fixture::session(LIBRARY, FORWARD, APP);
    let inputs = full
        .sources()
        .entries()
        .iter()
        .filter(|s| s.logical_name() != "app")
        .cloned()
        .collect();
    let combined = CompilerSession::new(SourceDatabase::new(inputs).unwrap(), Default::default())
        .unwrap()
        .verify_provider("forward")
        .unwrap();
    assert_eq!(
        full.link_application(&a, &[&r], &[&combined]).unwrap_err(),
        E::Duplicate("forward".into())
    );
    assert_eq!(
        full.link_application(&a, &[], &[&combined, &p])
            .unwrap_err(),
        E::Duplicate("arena".into())
    );
    let linked = full.link_application(&a, &[], &[&combined]).unwrap();
    assert_eq!(linked.steps().len(), 2);
    let changed = fixture::session(&direct_initialization(), FORWARD, APP);
    assert_eq!(
        changed.link_application(&a, &[], &[&combined]).unwrap_err(),
        E::Input("forward".into())
    );
}
