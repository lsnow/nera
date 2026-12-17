use super::{
    caller::{app, provider, relay},
    fixture::{self, APP, FORWARD, LIBRARY},
    independent_baseline::direct_initialization,
};
use nera::session::{
    CompilerSession, Incompatibility as Why, ReuseError,
    ReuseKind::{Exact, Refinement},
};

#[test]
fn one_caller_proof_accepts_fresh_private_implementations_not_old_issuances() {
    let original = provider(LIBRARY);
    let middle = relay(FORWARD);
    let relay_proof = middle.verify_caller("forward", &[original.root()]).unwrap();
    let view = relay_proof.relay().unwrap();
    let main = app(APP, "app::main");
    let proof = main.verify_caller("app", &[view, original.root()]).unwrap();
    let assumptions = proof.assumptions().clone();
    for replacement in [
        direct_initialization(),
        LIBRARY.replace(
            "cursor:usize, slots:[u64;6],",
            "slots:[u64;6], cursor:usize,",
        ),
    ] {
        assert_ne!(replacement, LIBRARY);
        let new = provider(&replacement);
        assert!(!new.issued(original.root()));
        assert!(!original.issued(new.root()));
        assert_eq!(relay_proof.check_reuse(&middle, &[new.root()]), Ok(Exact));
        assert_eq!(proof.check_reuse(&main, &[new.root(), view]), Ok(Exact));
        assert_eq!(proof.assumptions(), &assumptions);
    }
}

#[test]
fn input_entry_budget_and_full_direct_import_set_are_mandatory() {
    let p = provider(LIBRARY);
    let r = relay(FORWARD)
        .verify_caller("forward", &[p.root()])
        .unwrap();
    let v = r.relay().unwrap();
    let main = app(APP, "app::main");
    let proof = main.verify_caller("app", &[p.root(), v]).unwrap();
    assert_eq!(
        proof.check_reuse(&main, &[v]),
        Err(ReuseError::Missing("arena".into()))
    );
    assert_eq!(
        proof.check_reuse(&main, &[p.root()]),
        Err(ReuseError::Missing("forward".into()))
    );
    assert_eq!(
        proof.check_reuse(&main, &[v, p.root(), v]),
        Err(ReuseError::Duplicate("forward".into()))
    );
    assert_eq!(
        r.check_reuse(&relay(FORWARD), &[p.root(), v]),
        Err(ReuseError::Unexpected("forward".into()))
    );
    let mut config = main.requested().clone();
    config.analysis.max_summary_evidence = 0;
    let changed = CompilerSession::modules(main.sources().clone(), config, "app::main").unwrap();
    for other in [
        changed,
        app(&format!("{APP}\n// changed caller"), "app::main"),
        app(APP, "app::empty"),
    ] {
        assert_eq!(
            proof.check_reuse(&other, &[p.root(), v]),
            Err(ReuseError::CallerInput)
        );
    }
}

#[test]
fn weaker_unsigned_admission_and_stronger_post_are_directional() {
    let old = provider(LIBRARY);
    let middle = relay(FORWARD);
    let proof = middle.verify_caller("forward", &[old.root()]).unwrap();
    let (larger, forward, _) = fixture::instance(8);
    let expanded = provider(&larger);
    assert_eq!(
        proof.check_reuse(&middle, &[expanded.root()]),
        Ok(Refinement)
    );
    let larger_relay = relay(&forward);
    let reverse = larger_relay
        .verify_caller("forward", &[expanded.root()])
        .unwrap();
    assert!(matches!(
        reverse.check_reuse(&larger_relay, &[old.root()]),
        Err(ReuseError::Incompatible {
            reason: Why::Requires,
            ..
        })
    ));
    let strengthened = provider(&LIBRARY.replace(
        "ensures len(result)<=count;",
        "ensures len(result)<=count; ensures len(result)<=6usize;",
    ));
    assert_eq!(
        proof.check_reuse(&middle, &[strengthened.root()]),
        Ok(Refinement)
    );
    let strict = middle
        .verify_caller("forward", &[strengthened.root()])
        .unwrap();
    assert!(matches!(
        strict.check_reuse(&middle, &[old.root()]),
        Err(ReuseError::Incompatible {
            reason: Why::Ensures,
            ..
        })
    ));
}

#[test]
fn changed_contracts_fail_even_with_fresh_successful_provider_checks() {
    let old = provider(LIBRARY);
    let middle = relay(FORWARD);
    let proof = middle.verify_caller("forward", &[old.root()]).unwrap();
    for (source, reason) in [
        (
            LIBRARY.replace(
                "requires count<=6usize;",
                "requires count<=6usize; requires count<=5usize;",
            ),
            Why::Requires,
        ),
        // True over the same usize inputs, but not the supported <= rule.
        (
            LIBRARY.replace("count<=6usize", "count<7usize"),
            Why::Requires,
        ),
        (
            LIBRARY.replace("ensures len(result)<=count;", ""),
            Why::Ensures,
        ),
        (
            LIBRARY.replace("ensures p.cursor==0usize;", ""),
            Why::Ensures,
        ),
        (LIBRARY.replace("Ready", "Valid"), Why::Predicate),
        (
            LIBRARY.replace(
                "p.cursor=0usize;\n    fold Ready(p);",
                "let before=p.cursor; p.cursor=0usize;\n    fold Ready(p);",
            ),
            Why::Read,
        ),
        (LIBRARY.replace("fn reset(", "fn clear("), Why::Declaration),
    ] {
        assert_ne!(source, LIBRARY);
        let new = provider(&source);
        let result = proof.check_reuse(&middle, &[new.root()]);
        assert!(
            matches!(&result,Err(ReuseError::Incompatible{module,reason:actual,..}) if module=="arena" && *actual==reason),
            "{reason:?}: {result:?}"
        );
    }
}

#[test]
fn empty_implementation_can_narrow_effects_but_not_authorize_new_writes() {
    let mut empty = LIBRARY.to_owned();
    empty.replace_range(
        empty.find("    let start=p.cursor;").unwrap()..empty.find("    let empty=").unwrap(),
        "",
    );
    let quiet = provider(&empty);
    let read_only = provider(&empty.replace("let empty=", "let before=p.cursor; let empty="));
    let normal = provider(LIBRARY);
    let middle = relay(FORWARD);
    let full = middle.verify_caller("forward", &[normal.root()]).unwrap();
    assert_eq!(full.check_reuse(&middle, &[quiet.root()]), Ok(Refinement));
    let reader = middle
        .verify_caller("forward", &[read_only.root()])
        .unwrap();
    assert!(matches!(
        reader.check_reuse(&middle, &[normal.root()]),
        Err(ReuseError::Incompatible {
            reason: Why::Write,
            ..
        })
    ));
    let less = middle.verify_caller("forward", &[quiet.root()]).unwrap();
    assert!(matches!(
        less.check_reuse(&middle, &[normal.root()]),
        Err(ReuseError::Incompatible {
            reason: Why::Read | Why::Write,
            ..
        })
    ));
}
