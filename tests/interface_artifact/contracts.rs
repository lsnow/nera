use super::session;
use nera::{
    BorrowAccess, HirSpecContractPosition as Side, InterfaceArtifactError,
    InterfaceBinder::{Parameter, Result as Output},
    InterfaceDeclarationIdentity as Key, PublicModuleSummary, SpecAssertionKind,
    interface_contract::*,
};
const ARENA: &str = include_str!("../../spec/cases/modules/arena/arena.nera");
const FORWARD: &str = include_str!("../../spec/cases/modules/arena/forward.nera");
const APP: &str = include_str!("../../spec/cases/modules/arena/app.nera");

fn shape(files: &[(&str, &str)], path: &str) -> PublicModuleSummary {
    let a = session(files, Default::default()).analyze("app").unwrap();
    assert!(a.frontend().vir().is_some(), "{:?}", a.frontend().issues());
    a.public_module_summary(path).unwrap()
}
fn contract<'a>(m: &'a PublicModuleSummary, name: &str) -> &'a FunctionContract {
    &m.contracts().functions[&Key::Named {
        module: m.module().identity.clone(),
        name: name.into(),
    }]
}
fn app(text: &str) -> PublicModuleSummary {
    shape(&[("app", &format!("module app; {text}"))], "app")
}

#[test]
fn sealed_predicates_move_and_restore_without_exporting_their_definition() {
    let files = [("app", APP), ("arena", ARENA), ("forward", FORWARD)];
    let provider = shape(&files, "arena");
    let forward = shape(&files, "forward");
    assert_eq!(
        provider.contracts().predicates,
        forward.contracts().predicates
    );
    let ready = Key::Named {
        module: provider.module().identity.clone(),
        name: "Ready".into(),
    };
    assert_eq!(provider.contracts().predicates[&ready].len(), 1);
    for (m, names) in [
        (&provider, ["make", "reserve", "reset", "destroy"]),
        (&forward, ["create", "allocate", "clear", "release"]),
    ] {
        let [make, reserve, reset, destroy] = names.map(|name| contract(m, name));
        for (f, expected) in [
            (make, vec![(Side::Ensures, Output)]),
            (
                reserve,
                vec![
                    (Side::Requires, Parameter(0)),
                    (Side::Ensures, Parameter(0)),
                ],
            ),
            (
                reset,
                vec![
                    (Side::Requires, Parameter(0)),
                    (Side::Ensures, Parameter(0)),
                ],
            ),
            (destroy, vec![(Side::Requires, Parameter(0))]),
        ] {
            assert!(f.entry_trust.is_empty());
            assert_eq!(f.predicates.len(), expected.len());
            for (usage, (side, resource)) in f.predicates.iter().zip(expected) {
                assert_eq!(usage.predicate, ready);
                assert_eq!(usage.side, side);
                assert_eq!(usage.resources, [resource]);
            }
        }
        assert_eq!(
            reserve.sealed_slice,
            Some(SealedSlice {
                restore_parameter: 0,
                access: BorrowAccess::Mutable
            })
        );
        assert!(reserve.reads.is_none() && reserve.writes.is_none());
        assert_eq!(reserve.requires.len(), 1);
        assert!(
            reserve.requires[0]
                .terms
                .iter()
                .any(|(_, t)| *t == Term::U64(6))
        );
        let upper = reserve.ensures.last().unwrap();
        let Root::Pure(root) = upper.root else {
            panic!()
        };
        let Term::LessOrEqual(left, right) = upper.terms[root].1 else {
            panic!()
        };
        assert_eq!(
            upper.terms[left].1,
            Term::Observe(Observation::Length {
                source: Output,
                entry: false
            })
        );
        assert!(matches!(
            upper.terms[right].1,
            Term::Observe(Observation::Value(Parameter(1)) | Observation::Entry(1))
        ));
    }
    assert_eq!(contract(&forward, "allocate").ensures.len(), 1);
    assert!(contract(&forward, "clear").ensures.is_empty());
    let reserve = contract(&provider, "reserve");
    assert_eq!(reserve.ensures.len(), 2);
    for (f, source, times) in [
        ("make", Output, vec![false]),
        ("reserve", Parameter(0), vec![false, true]),
        ("reset", Parameter(0), vec![false]),
    ] {
        let terms = &contract(&provider, f).ensures[0].terms;
        let observed: Vec<_> = terms
            .iter()
            .filter_map(|(_, t)| match t {
                Term::Observe(Observation::Memory {
                    source: s,
                    old,
                    path: MemoryPath::Abstract(0),
                }) if *s == source => Some(*old),
                _ => None,
            })
            .collect();
        assert_eq!(observed, times);
    }
}

#[test]
fn private_renaming_is_irrelevant_but_changed_postconditions_are_not() {
    let project = |src: &str| {
        shape(
            &[("arena", src), ("forward", FORWARD), ("app", APP)],
            "arena",
        )
    };
    let base = project(ARENA);
    assert_eq!(
        base,
        project(
            &ARENA
                .replace("cursor", "position")
                .replace("slots", "storage")
                .replace("used", "hidden")
        )
    );
    for changed in [
        ARENA.replace("ensures p.cursor==0usize;", "ensures p.cursor==1usize;"),
        ARENA.replace("old(p.cursor)", "p.cursor"),
        ARENA.replace("count<=6usize", "count<=5usize"),
        ARENA.replace("ensures len(result)<=count;", ""),
    ] {
        assert_ne!(base, project(&changed));
    }
}

#[test]
fn resource_clauses_keep_separate_ranges_and_indexed_old_values() {
    let src = include_str!("../../spec/cases/verify/contract-resources.nera")
        .replace("fn update", "pub fn update");
    let summary = app(&src);
    let f = contract(&summary, "update");
    assert_eq!((f.requires.len(), f.ensures.len()), (5, 2));
    assert!(
        matches!(f.requires[3].assertions.as_slice(),[SpecAssertionKind::Disjoint{left,right}] if left!=right)
    );
    assert!(f.ensures[1].terms.iter().any(|(_, term)| matches!(
        term,
        Term::Observe(Observation::Memory {
            source: Parameter(0),
            old: true,
            path: MemoryPath::Index(nera::SpecMemoryIndex::Constant(0))
        })
    )));
    assert_ne!(summary, app(&src.replace("old(p[0])", "old(p[1])")));
}

#[test]
fn explicit_ranges_empty_and_unspecified_are_different() {
    let source = include_str!("../../spec/cases/verify/contract-frame.nera")
        .replace("fn update", "pub fn update");
    let m = app(&source);
    let c = contract(&m, "update");
    assert_eq!(c.requires.len(), 1);
    let read = &c.reads.as_ref().unwrap()[0];
    assert!(matches!(
        read.assertions.as_slice(),
        [SpecAssertionKind::Footprint {
            write: false,
            range: None
        }]
    ));
    let writes = c.writes.as_ref().unwrap();
    assert_eq!(writes.len(), 2);
    assert_ne!(writes[0], writes[1]);
    assert_eq!(
        contract(&app(&source.replace("reads ();", "")), "update").reads,
        None
    );
    assert_ne!(m, app(&source.replace("writes p[1..2];", "")));
}

#[test]
fn clause_coordinates_survive_unrelated_dense_ids_and_parameter_renaming() {
    let src = include_str!("../../spec/cases/verify/contract-cell-target.nera")
        .replace("fn increment", "pub fn increment");
    let base = app(&src);
    assert_eq!(
        base,
        app(&format!(
            "fn helper(x:u64)->u64 ensures result==x; {{return x;}} {}",
            src.replace("value", "cell")
        ))
    );
    let f = contract(&base, "increment");
    assert_eq!(f.ensures.len(), 1);
    assert!(f.ensures[0].terms.iter().any(|(_, t)| matches!(
        t,
        Term::Observe(Observation::Memory {
            source: Parameter(0),
            old: true,
            path: MemoryPath::Cell
        })
    )));
    assert_ne!(base, app(&src.replace("old(*value)", "*value")));
}

#[test]
fn explicit_permissions_do_not_replace_inferred_sources_or_guards() {
    let src = "fn main()->u64{return 42;} pub fn hold(p:&mut u64)->&mut u64 ensures readable(result,0..1); reads (); writes (); {return p;}";
    let explicit = app(src);
    let implicit = app(&src.replace("ensures readable(result,0..1);", ""));
    assert_eq!(explicit.module(), implicit.module());
    assert_ne!(explicit, implicit);
    let relation = explicit.module().functions[0].borrow_result.unwrap();
    assert_eq!(
        (relation.parameter, relation.access),
        (0, BorrowAccess::Mutable)
    );
    let claim = &contract(&explicit, "hold").ensures[0];
    assert!(
        claim.assertions.iter().any(|a| matches!(
            a,
            SpecAssertionKind::PointsTo {
                memory: nera::SpecMemoryClaim {
                    pointer: Observation::Value(Output),
                    authority: Observation::Value(Output),
                    access: nera::SpecAccess::Read,
                    ..
                },
                value: None
            }
        )),
        "{claim:?}"
    );
    let choose = "fn main()->u64{return 42;} pub fn pick(flag:bool,a:&u64,b:&u64)->&u64 {if flag{return a;}else{return b;}}";
    let guarded = app(choose);
    assert_eq!(
        guarded.module().functions[0]
            .borrow_result_alternatives
            .len(),
        2
    );
    assert_ne!(
        guarded,
        app(&choose.replace("return a;}else{return b;", "return b;}else{return a;"))
    );
}

#[test]
fn transient_write_and_release_survive_physical_to_logical_slot_projection() {
    let src = "module app; pub fn touch(xs:&[u64],p:&mut u64,q:Own<u64>) {let saved=*p; *p=0; *p=saved; free(q); return;} fn main()->u64{return 42;}";
    let compiler = session(&[("app", src)], Default::default());
    let analysis = compiler.analyze("app").unwrap();
    assert!(
        analysis.frontend().vir().is_some(),
        "{:?}",
        analysis.frontend().issues()
    );
    let preview = compiler.verify("app").unwrap();
    let effects = preview.observed_module_effects(&analysis, "app").unwrap();
    let actual = effects.values().next().unwrap();
    assert_eq!(actual.may_read, [EffectTarget::Parameter(1)].into());
    assert_eq!(actual.may_write, [EffectTarget::Parameter(1)].into());
    assert_eq!(actual.may_free, [EffectTarget::Parameter(2)].into());
}

#[test]
fn hidden_fixed_field_borrow_is_not_advertised_as_a_whole_loan() {
    let src = "module app; pub opaque struct Boxed { secret:u64, other:u64, } pub fn view(p:&Boxed)->&u64 {return &p.other;} fn main()->u64{return 42;}";
    let a = session(&[("app", src)], Default::default())
        .analyze("app")
        .unwrap();
    assert!(a.frontend().vir().is_some(), "{:?}", a.frontend().issues());
    assert_eq!(
        a.public_module_summary("app"),
        Err(InterfaceArtifactError::Inconsistent(
            "unsupported opaque borrow projection"
        ))
    );
}
