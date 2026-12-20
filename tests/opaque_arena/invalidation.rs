//! Stage 8.7.5: exercise real issuances, not edited public descriptions.
use super::{
    caller::{app, provider, relay},
    fixture::{self, APP, FORWARD, LIBRARY},
};
use nera::session::{CallerError, Incompatibility, LinkError, ReuseError, ReuseKind};

#[test]
fn same_predicate_inventory_does_not_preserve_the_responsibility_of_reset() {
    let declaration =
        &LIBRARY[LIBRARY.find("pub predicate").unwrap()..LIBRARY.find("pub fn make").unwrap()];
    let source = LIBRARY.replace(
        declaration,
        &format!("{declaration}{}", declaration.replace("Ready", "Valid")),
    );
    let p = provider(&source);
    let middle = relay(FORWARD);
    let r = middle.verify_caller("forward", &[p.root()]).unwrap();
    let client = app(APP, "app::main");
    let a = client
        .verify_caller("app", &[p.root(), r.relay().unwrap()])
        .unwrap();
    let full = fixture::session(&source, FORWARD, APP);
    let linked = full.link_application(&a, &[&r], &[&p]).unwrap();
    let reset =
        &source[source.find("pub fn reset").unwrap()..source.find("pub fn destroy").unwrap()];
    let changed = source.replace(reset, &reset.replace("Ready", "Valid"));
    let new = provider(&changed);
    assert_eq!(p.root().summary().module(), new.root().summary().module());
    assert_eq!(
        p.root().summary().contracts().predicates,
        new.root().summary().contracts().predicates
    );
    let selected = fixture::session(&changed, FORWARD, APP);
    assert_eq!(
        linked.replay(&selected),
        Err(LinkError::Input("arena".into()))
    );
    let error = r.check_reuse(&middle, &[new.root()]).unwrap_err();
    assert!(
        matches!(&error,ReuseError::Incompatible{module,function:Some(key),reason:Incompatibility::Predicate} if module=="arena" && matches!(key.as_ref(),nera::InterfaceDeclarationIdentity::Named{name,..} if name=="reset"))
    );
    assert_eq!(
        selected.link_application(&a, &[&r], &[&new]).unwrap_err(),
        LinkError::Import {
            caller: "forward".into(),
            error
        }
    );
    assert!(
        matches!(middle.verify_caller("forward",&[new.root()]),Err(CallerError::Import(name)) if name=="reset")
    );
}

#[test]
fn compatible_private_witness_change_requires_new_issuance_and_real_replay() {
    let changed = LIBRARY
        .replace("used:usize", "cursor_snapshot:usize")
        .replace("used<=", "cursor_snapshot<=");
    let old = provider(LIBRARY);
    let new = provider(&changed);
    assert_eq!(old.root(), new.root());
    assert!(!new.issued(old.root()));
    let middle = relay(FORWARD);
    let r = middle.verify_caller("forward", &[old.root()]).unwrap();
    let client = app(APP, "app::main");
    let a = client
        .verify_caller("app", &[old.root(), r.relay().unwrap()])
        .unwrap();
    let selected = fixture::session(&changed, FORWARD, APP);
    assert_eq!(r.check_reuse(&middle, &[new.root()]), Ok(ReuseKind::Exact));
    assert_eq!(
        a.check_reuse(&client, &[new.root(), r.relay().unwrap()]),
        Ok(ReuseKind::Exact)
    );
    assert_eq!(
        selected.link_application(&a, &[&r], &[&old]).unwrap_err(),
        LinkError::Input("arena".into())
    );
    selected
        .link_application(&a, &[&r], &[&new])
        .unwrap()
        .replay(&selected)
        .unwrap();
}
