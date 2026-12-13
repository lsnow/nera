#[path = "support/frontend_checks.rs"]
mod frontend_checks;
use nera::predicate_logic::auxiliary::{Claim, Proof, induction::IhArgument};

const DOUBLE: &str = include_str!("../spec/cases/verify/auxiliary-concat.nera");
const SINGLE: &str = r#"
struct Cell { next:ptr<Cell>, value:u64, }
predicate Path(start:ptr<Cell>,stop:ptr<Cell>) {
    if (start == stop) { }
    else { owns(start); initialized(start,0usize..1usize); Path(start.next,stop); }
}
lemma concatenate(a:ptr<Cell>,b:ptr<Cell>,c:ptr<Cell>) {
    requires (Path(a,b) * Path(b,c)) && outside(Path(a,b),c);
    ensures Path(a,c);
    induction a;
}
fn main()->u64 { return 42; }
"#;

fn rejected(source: &str) {
    let output = nera::analyze(&nera::SourceFile::from_text("bad-induction.nera", source));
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
fn structural_concatenation_checks_both_single_and_backward_link_definitions() {
    frontend_checks::checked("double.nera", DOUBLE, 42);
    frontend_checks::checked("single.nera", SINGLE, 42);
    // Declaration and field spellings have no semantic significance.
    frontend_checks::checked(
        "renamed.nera",
        &DOUBLE
            .replace("Chain", "Route")
            .replace("concatenate", "join_paths")
            .replace("next", "forward")
            .replace("prev", "backward"),
        42,
    );
}

#[test]
fn proof_uses_constructor_roles_instead_of_formal_parameter_positions() {
    let permuted = SINGLE
        .replace(
            "Path(start:ptr<Cell>,stop:ptr<Cell>)",
            "Path(stop:ptr<Cell>,start:ptr<Cell>)",
        )
        .replace("Path(start.next,stop)", "Path(stop,start.next)")
        .replace("Path(a,b)", "Path(b,a)")
        .replace("Path(b,c)", "Path(c,b)")
        .replace("Path(a,c)", "Path(c,a)")
        .replace(
            "a:ptr<Cell>,b:ptr<Cell>,c:ptr<Cell>",
            "c:ptr<Cell>,a:ptr<Cell>,b:ptr<Cell>",
        );
    frontend_checks::checked("permuted.nera", &permuted, 42);
}

#[test]
fn concatenation_requires_spatial_separation_endpoint_exclusion_and_matching_boundaries() {
    for source in [
        DOUBLE.replace(" && outside(Chain(a,b,p,m),c)", ""),
        DOUBLE.replace(" * Chain(b,c,m,q)", " && Chain(b,c,m,q)"),
        DOUBLE.replace("outside(Chain(a,b,p,m),c)", "outside(Chain(b,c,m,q),c)"),
        DOUBLE.replace("outside(Chain(a,b,p,m),c)", "outside(Chain(a,b,p,m),b)"),
        DOUBLE.replace("Chain(b,c,m,q)", "Chain(b,c,p,q)"),
        DOUBLE.replace("ensures Chain(a,c,p,q)", "ensures Chain(a,c,p,m)"),
        DOUBLE.replace("ensures Chain(a,c,p,q)", "ensures Chain(a,c,m,q)"),
        DOUBLE.replace("ensures Chain(a,c,p,q)", "ensures Chain(a,b,p,q)"),
        DOUBLE.replace("induction a;", "induction b;"),
        DOUBLE.replace("induction a;", "induction missing;"),
        DOUBLE.replace("induction a;", ""),
        DOUBLE.replace("ensures Chain(a,c,p,q)", "ensures true"),
    ] {
        rejected(&source);
    }
}

#[test]
fn extra_constructor_constraints_are_not_erased_by_the_induction_rule() {
    for source in [
        DOUBLE.replace("before == last;", "before == last; before == end;"),
        DOUBLE.replace(
            "root.prev == before;",
            "root.prev == before; root.next == end;",
        ),
        DOUBLE.replace(
            "exists next:ptr<Cell>=root.next;",
            "exists next:ptr<Cell>=root.next; exists extra:ptr<Cell>=root.prev;",
        ),
    ] {
        rejected(&source);
    }
}

#[test]
fn independent_replay_rejects_forged_base_step_descent_frame_and_substitution() {
    let output = frontend_checks::accepted("proof.nera", DOUBLE);
    for mutation in 0..14 {
        let mut unit = output.vir().unwrap().as_unit().clone();
        let h = &mut unit.specs.helpers[0];
        let Proof::Induction(p) = &mut h.proof else {
            panic!("missing induction proof")
        };
        match mutation {
            0 => p.base.empty = 1,
            1 => p.base.retained = 0,
            2 => p.step.unfolded = 1,
            3 => p.step.branch = nera::predicate_logic::inductive::BranchId::Base,
            4 => p.step.child = 1,
            5 => p.step.child_field = 1,
            6 => p.step.frame = Some(0),
            7 => p.step.substitution[0] = IhArgument::Parameter(0), // original goal
            8 => p.step.substitution[3] = IhArgument::Parameter(3), // old predecessor
            9 => p.step.substitution[2] = IhArgument::ChildRoot,    // unrelated endpoint
            10 => p.step.substitution.push(IhArgument::Parameter(0)),
            11 => h.definition.induction = None,
            12 => h.proof = Proof::Reflexivity,
            _ => {
                let Claim::Spatial(c) = &mut h.definition.premise else {
                    unreachable!()
                };
                c.outside = None;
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
fn induction_dependencies_are_replayed_without_becoming_axioms() {
    let lemma = DOUBLE
        .split("lemma concatenate")
        .nth(1)
        .unwrap()
        .split("fn main")
        .next()
        .unwrap();
    let reused = format!(
        "{DOUBLE}\nlemma again{}",
        lemma.replace("induction a;", "induction a; using concatenate;")
    );
    frontend_checks::checked("dependency.nera", &reused, 42);
    rejected(&DOUBLE.replace("induction a;", "induction a; using concatenate;"));
    rejected(&reused.replace("using concatenate;", "using again;"));
}

#[test]
fn induction_contract_applications_reject_wrong_endpoint_and_non_interface_targets() {
    let source = DOUBLE.replace(
        "fn main()->u64 { return 42; }",
        r#"
fn main()->u64 { return 42; }
fn use_it(node:Own<Cell>,end:ptr<Cell>,before:ptr<Cell>,last:ptr<Cell>)->Own<Cell>
requires Chain(node,end,before,last) using concatenate(node,end,last,before,last,last);
ensures Chain(result,end,before,last);
{ return node; }
"#,
    );
    rejected(&source);
    let output = frontend_checks::accepted("declaration.nera", DOUBLE);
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

#[test]
fn induction_declarations_are_erased_before_runtime_and_abi_planning() {
    for source in [
        DOUBLE,
        include_str!("../spec/cases/verify/auxiliary-split.nera"),
    ] {
        let runtime = "fn main()->u64 { let node=alloc<Cell>(1); free(node); return 42; }";
        let with = frontend_checks::accepted(
            "with.nera",
            &source.replace("fn main()->u64 { return 42; }", runtime),
        );
        // Keep exactly the same type schema; an unused recursive definition without
        // a checked theorem intentionally remains outside the runtime admission gate.
        let without = format!(
            "{}{runtime}",
            source.split("predicate Chain").next().unwrap()
        );
        let without = frontend_checks::accepted("without.nera", &without);
        let a = with.vir().unwrap().as_unit();
        let b = without.vir().unwrap().as_unit();
        assert_eq!(a.memory, b.memory);
        assert_eq!(a.runtime.abis, b.runtime.abis);
        assert_eq!(a.runtime.functions.len(), b.runtime.functions.len());
        for (a, b) in a.runtime.functions.iter().zip(&b.runtime.functions) {
            assert_eq!(a.signature, b.signature);
            assert_eq!(a.blocks.len(), b.blocks.len());
            for (a, b) in a.blocks.iter().zip(&b.blocks) {
                assert_eq!(
                    a.instructions
                        .iter()
                        .map(|i| &i.instruction)
                        .collect::<Vec<_>>(),
                    b.instructions
                        .iter()
                        .map(|i| &i.instruction)
                        .collect::<Vec<_>>()
                );
                assert_eq!(a.terminator.terminator, b.terminator.terminator);
            }
        }
    }
}

#[test]
fn declaration_admission_does_not_authorize_unrelated_definitions_or_runtime_actions() {
    let unrelated = DOUBLE.replace("lemma concatenate", "predicate Other(a:ptr<Cell>,b:ptr<Cell>) { if (a == b) { } else { owns(a); initialized(a,0usize..1usize); Other(a.next,b); } } lemma concatenate");
    let output = nera::analyze(&nera::SourceFile::from_text("unrelated.nera", &unrelated));
    assert_ne!(output.status(), nera::FrontendStatus::AcceptedProposal);
    assert!(format!("{:?}", output.issues()).contains("unused definitions"));
    let source = DOUBLE.replace(
        "return 42;",
        "let node=alloc<Cell>(1); let end=null<Cell>(); fold Chain(node,end,end,end); return 42;",
    );
    let output = nera::analyze(&nera::SourceFile::from_text("bad-action.nera", &source));
    assert_ne!(output.status(), nera::FrontendStatus::AcceptedProposal);
    assert!(format!("{:?}", output.issues()).contains("resource-checked tail selection"));
}

#[test]
fn disjoint_segments_alone_do_not_justify_a_cyclic_concatenation() {
    // 0 -> 1 -> 2 -> 1: left [0,1] and right [2] have disjoint ownership,
    // yet the proposed whole 0..1 contains only [0]. The final endpoint lies
    // inside the left segment, so folding the whole would lose two nodes.
    fn segment(next: &[usize], mut root: usize, end: usize) -> Option<Vec<usize>> {
        let mut nodes = Vec::new();
        while root != end {
            if nodes.contains(&root) {
                return None;
            }
            nodes.push(root);
            root = *next.get(root)?;
        }
        Some(nodes)
    }
    let next = [1, 2, 1];
    let left = segment(&next, 0, 2).unwrap();
    let right = segment(&next, 2, 1).unwrap();
    assert!(left.iter().all(|n| !right.contains(n)));
    assert!(left.contains(&1));
    assert_ne!(segment(&next, 0, 1).unwrap(), [left, right].concat());
}
