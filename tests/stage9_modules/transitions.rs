//! Compare the old, independently signed operation with the new observation
//! of its real linked implementation. Neither oracle is an input to the other.
use super::*;
use SealedExit as E;
use nera::{
    interface_contract::ObservedEffects,
    verification::{
        VerificationPreview,
        costs::{Work, measure},
    },
    verifier::summary::{
        ResourceName, SummaryRange,
        transition::{Destination as D, Error, Frame, Partition, Role, Transition, observe},
    },
};
use std::collections::BTreeSet;

fn input(parameter: usize) -> ResourceName {
    ResourceName::Input {
        parameter,
        payload_offsets: vec![],
    }
}
fn field(parameter: usize, offset: u64) -> ResourceName {
    ResourceName::Input {
        parameter,
        payload_offsets: vec![offset],
    }
}

pub(super) fn id(v: &VerificationPreview, name: &str) -> VirFunctionId {
    v.validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id
}
fn observed<'a>(v: &'a VerificationPreview, name: &str) -> Transition<'a> {
    let f = id(v, name);
    let (t, m) = measure(|| observe(v, f));
    assert_eq!((m.programs, m.work), (0, Work::default()));
    let t = t.unwrap_or_else(|e| panic!("{name}: {e:?}"));
    let proof = &v.verification().unwrap().functions()[&f];
    assert_eq!(t.binding, &proof.summary().binding);
    assert_eq!(t.outcomes.len(), proof.cfg().returns().len());
    for o in &t.outcomes {
        assert!(std::ptr::eq(
            o.exit,
            &proof.cfg().returns()[o.world.return_evidence]
        ));
        assert_eq!(o.destinations.len(), o.world.resources.len());
    }
    assert!(!t.applications.is_empty());
    for a in &t.applications {
        let o = t
            .outcomes
            .iter()
            .find(|o| o.world.return_evidence == a.instance.return_evidence)
            .unwrap();
        assert_eq!(a.instance.alternative, o.alternative);
        assert_eq!(a.instance.effects, o.world.effects);
        assert!(a.actuals.keys().eq(o.destinations.keys()));
        if let Frame::Compared { changed, .. } = &a.frame {
            assert!(changed.is_empty(), "{name}: {changed:?}");
        }
    }
    t
}

pub(super) fn linked(
    (lib, source): (&str, &str),
    (client, app): (&str, &str),
    operation: &str,
    exit: SealedExit,
    check: impl FnOnce(&VerificationPreview, Transition<'_>),
) -> ObservedEffects {
    let signed = provider(lib, source);
    let only = caller(client, app, "main");
    let consumer = only.verify_caller(client, &[signed.root()]).unwrap();
    let imports = &consumer.assumptions()[lib];
    let key=&consumer.calls().iter().find(|c|matches!(&c.target, InterfaceDeclarationIdentity::Named{name,..} if name==operation)).unwrap().target;
    assert_eq!(imports.exits[key], exit);
    let session = CompilerSession::modules(
        db(&[(lib, source), (client, app)]),
        Default::default(),
        format!("{client}::main"),
    )
    .unwrap();
    let application = session
        .link_application(&consumer, &[], &[&signed])
        .unwrap();
    let v = application.preview();
    assert!(
        v.verification()
            .unwrap()
            .trust_report()
            .entries()
            .is_empty()
    );
    let t = observed(v, &format!("{lib}::{operation}"));
    let sites = t
        .applications
        .iter()
        .map(|a| a.site)
        .collect::<BTreeSet<_>>();
    assert_eq!(
        sites.len(),
        consumer.calls().iter().filter(|c| &c.target == key).count()
    );
    check(v, t);
    imports.effects[key].clone()
}

#[test]
fn equal_effects_keep_suspended_views_whole_loans_and_conditional_owners_distinct() {
    let reserve = linked(
        ("bump", BUMP),
        ("app", ARENA),
        "reserve",
        E::InputView,
        |v, t| {
            assert_eq!(t.inputs[&input(0)], Role::Loan(0));
            assert_eq!((t.outcomes.len(), t.applications.len()), (3, 26));
            assert!(t.applications.iter().all(|a| a.frame == Frame::Unpaired));
            let mut symbolic = 0;
            for o in &t.outcomes {
                let D::Restored {
                    permission: 3,
                    activity: LoanActivity::Suspended,
                    view: Some(view),
                } = o.destinations[&input(0)]
                else {
                    panic!()
                };
                assert_eq!((view.pointer, view.length, view.permission), (0, 1, 2));
                symbolic += usize::from(matches!(view.range, SummaryRange::Symbolic { .. }));
            }
            assert_eq!(symbolic, 2);
            let create = observed(v, "bump::create");
            let grow = observed(v, "bump::grow");
            let release = observed(v, "bump::release");
            let fresh = ResourceName::Fresh(0);
            assert!(create.inputs.is_empty());
            assert_eq!(
                create
                    .applications
                    .iter()
                    // Call-site numbers are local to each caller. All three
                    // callers can allocate a resource at their own site zero.
                    .map(|a| (a.site.function(), a.actuals[&fresh]))
                    .collect::<BTreeSet<_>>()
                    .len(),
                3
            );
            for t in [&create, &grow] {
                assert_eq!(
                    t.outcomes[0].destinations[&fresh],
                    D::Returned {
                        pointer: 0,
                        permission: 1
                    }
                );
            }
            for t in [&grow, &release] {
                assert_eq!(t.outcomes[0].destinations[&input(0)], D::Released);
            }
            for a in &grow.applications {
                assert_ne!(a.actuals[&input(0)], a.actuals[&fresh]);
            }
        },
    );
    let windows = linked(
        ("regions", REGIONS),
        ("app", PAGE),
        "windows",
        E::InitializedInput,
        |v, t| {
            assert_eq!(t.entry[0].size, 200);
            assert_eq!(t.outcomes.len(), 1);
            let o = &t.outcomes[0];
            assert!(!o.guard.is_empty());
            assert_eq!(
                o.destinations[&input(0)],
                D::Restored {
                    permission: 1,
                    activity: LoanActivity::Active,
                    view: None
                }
            );
            assert_eq!(observe(v, id(v, "app::main")), Err(Error::NotClosed));
        },
    );
    let take = linked(
        ("relocate", LIST),
        ("rehome", REHOME),
        "take",
        E::SegmentExtracted,
        |v, t| {
            assert_eq!(t.inputs[&input(0)], Role::Owner(0));
            let member = ResourceName::InductiveChild { parameter: 0 };
            let returned = D::Returned {
                pointer: 0,
                permission: 1,
            };
            assert_eq!(t.outcomes.len(), 5);
            for (i, o) in t.outcomes.iter().enumerate() {
                assert!(matches!(o.partition, Partition::Selection { .. }));
                if matches!(i, 2 | 4) {
                    assert_eq!(o.destinations[&member], returned);
                    assert_eq!(o.destinations[&input(0)], D::Carried { by: &member });
                } else {
                    assert_eq!(o.destinations.len(), 1);
                    assert_eq!(o.destinations[&input(0)], returned);
                }
            }
            let [first, miss, again] = t.applications.as_slice() else {
                panic!()
            };
            assert_eq!(
                [first, miss, again].map(|a| a.instance.return_evidence),
                [4, 3, 2]
            );
            assert_eq!(first.actuals[&member], again.actuals[&member]);
            assert_ne!(
                first.actuals[&member],
                first.instance.resources[1].allocation
            );
            assert_eq!(first.actuals[&input(0)], miss.actuals[&input(0)]);
            let Frame::Compared { unchanged, .. } = &first.frame else {
                panic!()
            };
            assert_eq!(unchanged.len(), 2);
            assert!(unchanged.contains(&again.actuals[&input(0)]));
            let inserted = observe(v, id(v, "relocate::insert")).unwrap();
            assert_eq!(inserted.inputs[&input(2)], Role::Owner(1));
            assert_eq!(inserted.outcomes.len(), 2);
            for (i, o) in inserted.outcomes.iter().enumerate() {
                assert!(
                    matches!(o.partition, Partition::Attachment { occupied, .. } if occupied == (i == 1))
                );
                assert_eq!(o.destinations[&input(0)], returned);
                assert_eq!(o.destinations[&input(2)], D::Carried { by: &input(0) });
            }
            let [put] = inserted.applications.as_slice() else {
                panic!()
            };
            assert_eq!(put.instance.return_evidence, 1);
            assert_eq!(put.actuals[&input(2)], first.actuals[&member]);
            assert_eq!(put.actuals[&input(0)], again.actuals[&input(0)]);
        },
    );
    assert_eq!(reserve, windows);
    assert_eq!(windows, take);
}

#[test]
fn equal_effects_preserve_ordered_payload_sources_or_two_complete_original_roots() {
    let merge = linked(
        (
            "splice",
            include_str!("../../spec/cases/modules/intrusive/splice.nera"),
        ),
        (
            "exchange",
            include_str!("../../spec/cases/modules/intrusive/exchange.nera"),
        ),
        "insert",
        E::PackageMerged,
        |v, t| {
            let o = &t.outcomes[0];
            assert_eq!(t.inputs[&input(0)], Role::ArgumentStorage(0));
            assert_eq!(t.inputs[&input(2)], Role::ArgumentStorage(1));
            assert_eq!(t.inputs[&input(4)], Role::ResultStorage(0));
            assert_eq!(o.destinations[&input(4)], D::Storage { permission: 0 });
            assert_eq!(o.destinations[&input(0)], D::Storage { permission: 1 });
            assert_eq!(o.destinations[&input(2)], D::Storage { permission: 2 });
            let call = &t.applications[0];
            let split = observed(v, "splice::remove");
            let [left, right] = split.applications.as_slice() else {
                panic!()
            };
            let Frame::Compared { unchanged, .. } = &call.frame else {
                panic!()
            };
            for (name, origin, offset) in [
                (field(0, 0), right, 0),
                (field(2, 0), left, 8),
                (field(0, 8), right, 16),
            ] {
                let D::Stored { buffer, key } = o.destinations[&name] else {
                    panic!()
                };
                assert_eq!((buffer, key.offset_bytes()), (&input(4), offset));
                assert_eq!(call.actuals[&name], origin.actuals[&field(0, offset)]);
                let other = if offset == 8 { right } else { left };
                assert!(unchanged.contains(&other.actuals[&field(0, offset)]));
            }
        },
    );
    let pair = linked(
        (
            "nursery",
            include_str!("../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        (
            "garden",
            include_str!("../../spec/cases/modules/intrusive/garden.nera"),
        ),
        "graft",
        E::TreeTransferred,
        |v, t| {
            assert_eq!(t.inputs.len(), 3);
            assert_eq!(t.outcomes.len(), 4);
            for (mask, o) in t.outcomes.iter().enumerate() {
                assert_eq!(o.destinations[&input(4)], D::Storage { permission: 0 });
                let Partition::Positions {
                    positions,
                    occupied,
                    ..
                } = o.partition
                else {
                    panic!()
                };
                assert_eq!(occupied, [mask & 1 != 0, mask & 2 != 0]);
                for (i, p) in [0, 2].into_iter().enumerate() {
                    assert_eq!(t.inputs[&input(p)], Role::Owner(i));
                    let D::Stored { buffer, key } = o.destinations[&input(p)] else {
                        panic!()
                    };
                    assert_eq!((buffer, key.offset_bytes()), (&input(4), 8 * i as u64));
                }
                assert_eq!(o.relocation.is_some(), mask == 1);
                if let Some((a, b)) = o.relocation {
                    assert_eq!([a.field, b.field], positions);
                    assert_eq!([a.root, b.root], [&input(0), &input(2)]);
                }
            }
            let [a] = t.applications.as_slice() else {
                panic!()
            };
            assert_eq!(
                (
                    a.instance.return_evidence,
                    a.instance.resources.len(),
                    a.actuals.len()
                ),
                (1, 7, 3)
            );
            assert!(matches!(a.frame, Frame::Compared { .. }));
            assert_eq!(
                observe(v, id(v, "nursery::create")),
                Err(Error::Unsupported)
            );
        },
    );
    assert_eq!(merge, pair);
}
