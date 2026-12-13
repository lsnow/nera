#[path = "support/frontend_checks.rs"]
mod frontend_checks;
use nera::predicate_logic::auxiliary::{
    Claim, Proof,
    induction::{IhArgument, InductionRule},
};
const DOUBLE: &str = include_str!("../spec/cases/verify/auxiliary-split.nera");
const SINGLE: &str = r#"
struct Cell { next:ptr<Cell>, }
predicate Path(stop:ptr<Cell>,start:ptr<Cell>) {
    if (start == stop) { }
    else { owns(start); initialized(start,0usize..1usize); Path(stop,start.next); }
}
lemma split_at(c:ptr<Cell>,a:ptr<Cell>,b:ptr<Cell>) {
    requires Path(c,a) && decomposes(Path(c,a),b);
    ensures Path(b,a) * Path(c,b);
    induction a;
}
fn main()->u64 { return 42; }
"#;
fn rejected(source: &str) {
    let output = nera::analyze(&nera::SourceFile::from_text("bad-split.nera", source));
    assert_ne!(
        output.status(),
        nera::FrontendStatus::AcceptedProposal,
        "{source}"
    );
    assert!(
        format!("{:?}", output.issues()).contains("auxiliary"),
        "{:?}",
        output.issues()
    );
}

#[test]
fn split_checks_single_backward_link_and_permuted_constructor_roles() {
    frontend_checks::checked("split.nera", DOUBLE, 42);
    frontend_checks::checked("split-single.nera", SINGLE, 42);
    frontend_checks::checked(
        "renamed.nera",
        &DOUBLE
            .replace("Chain", "Route")
            .replace("split_at", "divide"),
        42,
    );
}

#[test]
fn a_raw_cut_without_the_exact_decomposition_context_cannot_prove_a_split() {
    for source in [
        DOUBLE.replace(" && decomposes(Chain(a,c,p,q),b,m)", ""),
        DOUBLE.replace(
            "decomposes(Chain(a,c,p,q),b,m)",
            "outside(Chain(a,c,p,q),b)",
        ),
        DOUBLE.replace(
            "decomposes(Chain(a,c,p,q),b,m)",
            "decomposes(Chain(a,b,p,m),b,m)",
        ),
        DOUBLE.replace(
            "decomposes(Chain(a,c,p,q),b,m)",
            "decomposes(Chain(a,c,p,q),c,m)",
        ),
        DOUBLE.replace(
            "decomposes(Chain(a,c,p,q),b,m)",
            "decomposes(Chain(a,c,p,q),b,p)",
        ),
        DOUBLE.replace(
            "decomposes(Chain(a,c,p,q),b,m)",
            "decomposes(Chain(a,c,p,q),b)",
        ),
        DOUBLE.replace(
            "ensures Chain(a,b,p,m) * Chain(b,c,m,q)",
            "ensures Chain(a,b,p,m) * Chain(b,c,p,q)",
        ),
        DOUBLE.replace(
            "ensures Chain(a,b,p,m) * Chain(b,c,m,q)",
            "ensures Chain(a,b,p,m)",
        ),
        DOUBLE.replace("induction a", "induction b"),
        SINGLE.replace("decomposes(Path(c,a),b)", "decomposes(Path(c,a),b,c)"),
    ] {
        rejected(&source);
    }
}

#[test]
fn split_replay_rejects_forged_context_base_descent_substitution_and_extra_frame() {
    let output = frontend_checks::accepted("split-proof.nera", DOUBLE);
    for mutation in 0..11 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let h = &mut unit.specs.helpers[0];
        let Proof::Induction(p) = &mut h.proof else {
            panic!()
        };
        match mutation {
            0 => p.rule = InductionRule::Concatenate,
            1 => p.base.empty = 1,
            2 => p.base.retained = 0,
            3 => p.step.unfolded = 1,
            4 => p.step.branch = nera::predicate_logic::inductive::BranchId::Base,
            5 => p.step.child = 1,
            6 => p.step.frame = Some(1), // suffix must come from IH, not an extra input
            7 => p.step.substitution[0] = IhArgument::Parameter(0),
            8 => p.step.substitution[3] = IhArgument::Parameter(3),
            9 => p.step.substitution[4] = IhArgument::ChildRoot, // cut predecessor cannot change
            _ => {
                let Claim::Spatial(c) = &mut h.definition.premise else {
                    panic!()
                };
                c.decomposition = None;
            }
        }
        assert_eq!(
            unit.validate().unwrap_err().kind(),
            &nera::VirValidationErrorKind::InvalidAuxiliarySpecification,
            "mutation {mutation}"
        );
    }
}

#[test]
fn split_dependencies_are_checked_and_context_parameters_substitute_together() {
    let lemma = DOUBLE
        .split("lemma split_at")
        .nth(1)
        .unwrap()
        .split("fn main")
        .next()
        .unwrap();
    let reused = format!(
        "{DOUBLE}\nlemma again{}",
        lemma.replace("induction a;", "induction a; using split_at;")
    );
    frontend_checks::checked("dependency.nera", &reused, 42);
    rejected(&DOUBLE.replace("induction a;", "induction a; using split_at;"));
    let output = frontend_checks::accepted("substitute.nera", SINGLE);
    let claim = &output.vir().unwrap().as_unit().specs.helpers[0]
        .definition
        .premise;
    let Claim::Spatial(substituted) =
        nera::predicate_logic::auxiliary::substitute(claim, &[2, 0, 1]).unwrap()
    else {
        panic!()
    };
    let witness = substituted.decomposition.unwrap();
    assert_eq!(witness.whole, substituted.segments[0]);
    assert_eq!(witness.whole.arguments, [2, 0]);
    assert_eq!(witness.cut, 1);
    assert!(nera::predicate_logic::auxiliary::substitute(claim, &[0]).is_none());
}

#[test]
fn split_declarations_cannot_bypass_the_pending_multi_package_application_adapter() {
    let output = frontend_checks::accepted("split.nera", DOUBLE);
    let mut unit = output.vir().unwrap().as_unit().clone();
    unit.specs
        .helper_applications
        .push(nera::predicate_logic::auxiliary::Application {
            helper: 0,
            function: 0,
            parameters: vec![0; 6],
            target: nera::predicate_logic::auxiliary::Target::Clause(0),
        });
    assert_eq!(
        unit.validate().unwrap_err().kind(),
        &nera::VirValidationErrorKind::InvalidAuxiliarySpecification
    );
}
