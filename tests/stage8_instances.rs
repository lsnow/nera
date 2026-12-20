//! Generic projection is not an authorization to import generic bodies.
use nera::{
    session::{CompilerSession, ProviderError},
    source::{SourceDatabase, SourceInput},
    verifier::{
        relation::audit::RelationReplayCache,
        summary::{SummaryValidationError, audit::SummaryAudit},
    },
    *,
};
fn source(args: &str, first: bool) -> String {
    let tag = "pub fn tag<T,const N:usize>()->u64 { return 42; }";
    let main = format!("fn main()->u64 {{return tag<{args}>();}}");
    if first {
        format!("module app; {tag} {main}")
    } else {
        format!("module app; {main} {tag}")
    }
}
fn db(src: &str) -> SourceDatabase {
    SourceDatabase::new(vec![SourceInput::new(
        "app",
        SourceFile::from_text("app.nera", src),
    )])
    .unwrap()
}
fn checked(
    src: &str,
) -> (
    nera::session::SourceAnalysis,
    nera::verification::VerificationPreview,
) {
    let s = CompilerSession::modules(db(src), Default::default(), "app::main").unwrap();
    let a = s.analyze("app").unwrap();
    let p = s.verify("app").unwrap();
    assert!(p.checked_evidence_identity(&a).is_some());
    let unit = p.validated_unit().unwrap().resolve().unwrap();
    assert_eq!(
        interpret(unit.runtime()).unwrap().values(),
        [VirRuntimeValue::U64(42)]
    );
    (a, p)
}
#[test]
fn phantom_arguments_do_not_authorize_another_closed_instance() {
    let (a, old) = checked(&source("u64 ,1+1", true));
    let description = a.public_module_summary("app").unwrap();
    let original = old.verification().unwrap();
    let audit = SummaryAudit::from_report(original);
    let base = old.validated_unit().unwrap();
    // Equal width keeps all offsets, generated names and erased instructions
    // identical. Changing the spelling of an equal constant is not a new key.
    let (normalized, proof) = checked(&source("u64 ,0+2", true));
    assert_eq!(
        description,
        normalized.public_module_summary("app").unwrap()
    );
    assert_eq!(Some(base), proof.validated_unit());
    assert!(old.checked_evidence_identity(&normalized).is_none());
    let equivalent = proof.validated_unit().unwrap().resolve().unwrap();
    assert!(
        RelationReplayCache::new(&equivalent, proof.config())
            .unwrap()
            .accepts_summary_audit(&audit)
    );
    for (args, first, equal) in [
        ("u64 ,2", true, true),
        ("u64 ,1+1", false, true),
        ("bool,1+1", true, false),
        ("u64 ,1+2", true, false),
    ] {
        let (b, new) = checked(&source(args, first));
        let now = b.public_module_summary("app").unwrap();
        assert_eq!(
            description.module().functions[0].result,
            now.module().functions[0].result
        );
        assert_eq!(description == now, equal);
        assert!(old.checked_evidence_identity(&b).is_none());
        assert!(new.checked_evidence_identity(&a).is_none());
        let resolved = new.validated_unit().unwrap().resolve().unwrap();
        let cache = RelationReplayCache::new(&resolved, new.config()).unwrap();
        assert!(
            cache.accepts_summary_audit(&SummaryAudit::from_report(new.verification().unwrap()))
        );
        if !equal {
            assert_eq!(base.as_unit(), new.validated_unit().unwrap().as_unit());
            assert_ne!(Some(base), new.validated_unit());
        }
        for (&id, f) in original.functions() {
            assert_eq!(
                f.summary().validate_structure(&resolved, id, new.config()),
                Err(SummaryValidationError::Binding),
                "{args}"
            );
        }
        assert!(!cache.accepts_summary_audit(&audit));
    }
}
#[test]
fn swapping_two_phantom_instances_preserves_the_set_but_not_the_slots() {
    let pair = |left: &str, right: &str| {
        format!(
            "module app; pub fn tag<T>()->u64 {{return 42;}} fn main()->u64 {{let ignored=tag<{left}>();return tag<{right}>();}}"
        )
    };
    let (a, p) = checked(&pair("u64 ", "bool"));
    let (b, q) = checked(&pair("bool", "u64 "));
    assert_eq!(
        a.public_module_summary("app").unwrap(),
        b.public_module_summary("app").unwrap()
    );
    let left = p.validated_unit().unwrap();
    let right = q.validated_unit().unwrap();
    assert_eq!(left.as_unit(), right.as_unit());
    assert_ne!(left, right);
    let resolved = right.resolve().unwrap();
    let previous = p.verification().unwrap();
    for (&id, f) in previous.functions() {
        assert_eq!(
            f.summary().validate_structure(&resolved, id, q.config()),
            Err(SummaryValidationError::Binding)
        );
    }
    assert!(
        !RelationReplayCache::new(&resolved, q.config())
            .unwrap()
            .accepts_summary_audit(&SummaryAudit::from_report(previous))
    );
}

#[test]
fn raw_revalidation_cannot_reconstruct_a_source_instance_binding() {
    let (_, proof) = checked(&source("u64,2", true));
    let source = proof.validated_unit().unwrap();
    let raw = source.as_unit().clone().into_validated().unwrap();
    assert_eq!(source.as_unit(), raw.as_unit());
    let old = proof.verification().unwrap();
    let resolved = raw.resolve().unwrap();
    let new = verify_program(&resolved, proof.config()).unwrap();
    assert!(new.is_memory_checked_core0());
    for (from, to) in [(old, &resolved), (&new, &source.resolve().unwrap())] {
        for (&id, f) in from.functions() {
            assert_eq!(
                f.summary().validate_structure(to, id, proof.config()),
                Err(SummaryValidationError::Binding)
            );
        }
    }
}

#[test]
fn independent_provider_requires_concrete_declarations() {
    let verify = |s: &str| {
        CompilerSession::new(db(s), Default::default())
            .unwrap()
            .verify_provider("app")
    };
    verify("module app; pub fn tag()->u64{return 42;} fn run()->u64{return tag();}").unwrap();
    for arg in ["u64,2", "bool,2", "u64,3"] {
        let err = verify(&source(arg, true).replace("fn main", "fn run")).unwrap_err();
        assert!(
            matches!(err,ProviderError::Frontend(ref issues) if issues.iter().any(|i|i.diagnostic().message()=="provider requires concrete declarations")),
            "{err:?}"
        );
    }
}
