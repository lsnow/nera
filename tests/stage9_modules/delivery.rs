//! Source declarations are issuance obligations, not caller assumptions.
use super::*;
use nera::{predicate_logic::LogicBudget, session::ProviderError};

#[allow(dead_code)]
#[path = "../support/intrusive.rs"]
mod intrusive;

#[allow(dead_code)]
#[path = "../support/parent_tree.rs"]
mod trees;

#[test]
fn private_position_policies_follow_the_actual_donor_without_redefining_v4() {
    use nera::verifier::summary::{
        Knowledge, ResourceName,
        transition::{Role, observe},
    };
    let (both, twice) = trees::shuttle();
    for (lib, client, donors, applications) in [
        (
            trees::reverse_graft(trees::NURSERY),
            trees::GARDEN,
            &[1][..],
            &[1][..],
        ),
        (
            trees::reverse_graft(trees::NURSERY_EXPLICIT),
            trees::GARDEN,
            &[1][..],
            &[1][..],
        ),
        (both.clone(), trees::GARDEN, &[0, 1][..], &[0][..]),
        (
            both.replace(
                "root.left=b; root.right=nil;",
                "root.left=nil; root.right=b;",
            ),
            trees::GARDEN,
            &[0, 1][..],
            &[1][..],
        ),
        (both, twice.as_str(), &[0, 1][..], &[0, 1][..]),
    ] {
        let v = intrusive::garden(&lib, client).verify("garden").unwrap();
        assert!(v.is_checked());
        let id = transitions::id(&v, "nursery::graft");
        let t = observe(&v, id).unwrap();
        assert_eq!(t.outcomes.len(), 4);
        assert_eq!(
            t.outcomes.iter().filter(|o| o.relocation.is_some()).count(),
            donors.len()
        );
        assert_eq!(t.applications.len(), applications.len());
        for (app, &from) in t.applications.iter().zip(applications) {
            let o = &t.outcomes[app.instance.return_evidence];
            let (src, dst) = o.relocation.unwrap();
            assert_eq!(
                (t.inputs[src.root], t.inputs[dst.root]),
                (Role::Owner(from), Role::Owner(1 - from))
            );
            assert_eq!(app.instance.resources.len(), 7);
        }
        for effects in [&t.effects.may_read, &t.effects.may_write] {
            let Knowledge::Known(items) = effects else {
                panic!()
            };
            let actual = items
                .iter()
                .filter_map(|item| match item.resource {
                    ResourceName::InductiveChild { parameter } => Some(parameter),
                    _ => None,
                })
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(actual, donors.iter().map(|i| 2 * i).collect());
        }
        let replay = |b: &mut LogicBudget| nera::verifier::algebra::calls(&v, id, b);
        if applications.len() == 1 {
            assert_eq!(algebra::exact(replay).steps.len(), 1);
        } else {
            // Replaying both full heaps is separate from CFG verification.
            assert_eq!(
                replay(&mut LogicBudget::default()),
                Err(nera::verifier::algebra::Failure::Budget)
            );
        }
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
        let issuer =
            CompilerSession::new(intrusive::db(&[("nursery", &lib)]), Default::default()).unwrap();
        let err = issuer.verify_provider("nursery").unwrap_err();
        assert!(
            matches!(err, ProviderError::Interface(_))
                && format!("{err:?}").contains("incompatible position delivery"),
            "{err:?}"
        );
    }
}

#[test]
fn stored_roots_use_the_exact_private_frontier_even_when_all_returns_share_one_block() {
    use nera::verifier::summary::transition::{Destination, Partition, observe};
    let p = provider("nursery", trees::NURSERY);
    assert_eq!(p.protocol_steps(), 63);
    for mask in 0..4 {
        let source = trees::second_graft(mask);
        let app = caller("garden", &source, "main");
        let a = app.verify_caller("garden", &[p.root()]).unwrap();
        let full = intrusive::garden(trees::NURSERY, &source);
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        assert_eq!(linked.delivery_steps(), p.protocol_steps());
        let checked = linked.checked_protocols().unwrap();
        assert_eq!(checked.conservation.values().map(|x| x.0).sum::<usize>(), 2);
        assert_eq!(checked.logic_steps, [481, 508, 500, 523][mask]);
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "nursery::graft")).unwrap();
        assert_eq!(t.outcomes.len(), 4);
        for (i, o) in t.outcomes.iter().enumerate() {
            assert_eq!(o.exit.block(), t.outcomes[0].exit.block());
            assert_eq!((o.exit.case_ordinal(), o.world.return_evidence), (i, i));
            assert!(
                matches!(o.partition,Partition::Positions{occupied,..} if occupied == [i&1!=0,i&2!=0])
            );
            assert_eq!(o.relocation.is_some(), i == 1);
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Stored { .. }))
                    .count(),
                2
            );
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Storage { .. }))
                    .count(),
                1
            );
        }
        let [first, second] = t.applications.as_slice() else {
            panic!()
        };
        assert_eq!(
            (
                first.instance.return_evidence,
                second.instance.return_evidence
            ),
            (1, mask)
        );
        assert_eq!(second.instance.resources.len(), [5, 7, 7, 9][mask]);
        assert_eq!(
            checked.caller,
            linked
                .replay_protocols(&full, &mut LogicBudget::default())
                .unwrap()
                .caller
        );
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn ordered_private_cuts_do_not_issue_as_equality_or_skip_the_first_satisfying_member() {
    use nera::verifier::summary::transition::observe;
    for (test, limit, cuts, answer) in [
        ("item.key<key", 42, &[2, 3, 2][..], 42),
        ("key>=item.key", 11, &[2, 3, 2][..], 42),
        ("key<item.key", 11, &[4, 3, 2][..], 42),
        ("item.key>=key", 42, &[4, 3, 2][..], 42),
        ("item.key>key", 42, &[3][..], 0),
        ("item.key>=key", 11, &[2, 2][..], 2),
    ] {
        let lib = intrusive::RELOCATE.replace("item.key==key", test);
        let app = REHOME.replace(",42)", &format!(",{limit})"));
        let v = intrusive::rehome(&lib, &app).verify("rehome").unwrap();
        assert!(v.is_checked(), "{test} {limit}: {:?}", v.diagnostics());
        let id = transitions::id(&v, "relocate::take");
        let t = observe(&v, id).unwrap();
        assert_eq!(t.outcomes.len(), 5);
        assert_eq!(
            t.applications
                .iter()
                .map(|a| a.instance.return_evidence)
                .collect::<Vec<_>>(),
            cuts
        );
        let body = v.verification().unwrap().functions()[&id].summary();
        assert!(body.recursion.as_ref().unwrap().final_recheck);
        assert_eq!(body.call_uses[0].observation.worlds.len(), 4);
        assert_eq!(
            interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(answer)]
        );
        let err = sign("relocate", &lib).unwrap_err();
        assert!(
            matches!(err, ProviderError::Interface(_))
                && format!("{err:?}").contains("incompatible segment selector"),
            "{err:?}"
        );
    }
}

#[test]
fn the_comparison_not_load_order_selects_the_original_across_reissue() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::observe,
    };
    let sources = ["key", "rank"].map(intrusive::two_words);
    let old = provider("relocate", &sources[0]);
    let c = caller("rehome", REHOME, "main");
    let app = c.verify_caller("rehome", &[old.root()]).unwrap();
    for (i, src) in sources.iter().enumerate() {
        let p = provider("relocate", src);
        let full = intrusive::rehome(src, REHOME);
        assert_eq!(app.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
        if i == 1 {
            assert!(matches!(
                full.link_application(&app, &[], &[&old]),
                Err(LinkError::Input(_))
            ));
        }
        let linked = full.link_application(&app, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::take")).unwrap();
        assert_eq!(t.outcomes.len(), 5);
        let cuts = t
            .applications
            .iter()
            .map(|a| a.instance.return_evidence)
            .collect::<Vec<_>>();
        assert_eq!(cuts, [[4, 3, 2], [2, 3, 2]][i]);
        assert_eq!(linked.checked_protocols().unwrap().observations, 8);
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(42)]
        );
    }
}

#[test]
fn converged_insert_preserves_both_cuts_and_requires_reissue() {
    use nera::{
        session::{LinkError, ReuseKind},
        verifier::summary::transition::{Destination, Partition, observe},
    };
    let old = provider("relocate", LIST);
    let c = caller("rehome", REHOME, "main");
    let a = c.verify_caller("rehome", &[old.root()]).unwrap();
    for (lib, selected, result) in [
        (LIST, 1, 42),
        (&intrusive::singleton_destination(), 0, 1),
        (&intrusive::matching_destination(), 1, 42),
    ] {
        let src = intrusive::shared_insert(lib);
        let p = provider("relocate", &src);
        let full = intrusive::rehome(&src, REHOME);
        assert_eq!(a.check_reuse(&c, &[p.root()]), Ok(ReuseKind::Exact));
        assert!(matches!(
            full.link_application(&a, &[], &[&old]),
            Err(LinkError::Input(_))
        ));
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        let v = linked.preview();
        let t = observe(v, transitions::id(v, "relocate::insert")).unwrap();
        assert_eq!(t.outcomes.len(), 2);
        for (i, o) in t.outcomes.iter().enumerate() {
            assert_eq!(o.exit.block(), t.outcomes[0].exit.block());
            assert_eq!((o.exit.case_ordinal(), o.world.return_evidence), (i, i));
            assert!(matches!(o.partition,Partition::Attachment{occupied,..} if occupied==(i==1)));
            assert_eq!(
                o.destinations
                    .values()
                    .filter(|d| matches!(d, Destination::Carried { .. }))
                    .count(),
                1
            );
        }
        let [call] = t.applications.as_slice() else {
            panic!()
        };
        assert_eq!(call.instance.return_evidence, selected);
        assert_eq!(linked.delivery_steps(), 41);
        assert_eq!(linked.checked_protocols().unwrap().observations, 8);
        linked.replay(&full).unwrap();
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(result)]
        );
    }
}

#[test]
fn direct_delivery_checks_all_five_private_cuts_and_both_attachment_frontiers() {
    use nera::verifier::summary::transition::observe;
    let swapped = REHOME
        .replace("let left=create();", "let left=empty();")
        .replace("let right=empty();", "let right=create();");
    let short = intrusive::singleton_destination();
    for (lib, src, cuts, attachments, value) in [
        (LIST, REHOME, vec![4, 3, 2], vec![1], 42),
        (&short, REHOME, vec![4, 3, 1], vec![0], 1),
        (LIST, swapped.as_str(), vec![1], vec![], 0),
        (&short, swapped.as_str(), vec![0], vec![], 0),
    ] {
        let p = provider("relocate", lib);
        let c = caller("rehome", src, "main");
        let a = c.verify_caller("rehome", &[p.root()]).unwrap();
        let full = intrusive::rehome(lib, src);
        let linked = full.link_application(&a, &[], &[&p]).unwrap();
        let prod = linked.checked_protocols().unwrap();
        assert_eq!(linked.delivery_steps(), p.protocol_steps());
        assert_eq!(p.protocol_steps(), 41);
        let replay = linked
            .replay_protocols(&full, &mut LogicBudget::default())
            .unwrap();
        assert_eq!(prod.caller, replay.caller);
        assert_eq!(prod.sites, prod.unreachable + prod.observations);
        assert_eq!(
            prod.conservation.values().map(|x| x.0).sum::<usize>(),
            cuts.len() + attachments.len()
        );
        let v = linked.preview();
        for (name, count, expected) in [("take", 5, cuts), ("insert", 2, attachments)] {
            let t = observe(v, transitions::id(v, &format!("relocate::{name}"))).unwrap();
            assert_eq!(t.outcomes.len(), count);
            assert!(
                t.outcomes
                    .iter()
                    .map(|o| o.world.return_evidence)
                    .eq(0..count)
            );
            assert_eq!(
                t.applications
                    .iter()
                    .map(|a| a.instance.return_evidence)
                    .collect::<Vec<_>>(),
                expected
            );
        }
        assert_eq!(
            interpret(linked.validated_unit().resolve().unwrap().runtime())
                .unwrap()
                .values(),
            [VirRuntimeValue::U64(value)]
        );
    }
}

const LIB: &str = include_str!("../../spec/cases/modules/intrusive/splice.nera");
const APP: &str = include_str!("../../spec/cases/modules/intrusive/exchange.nera");

fn sign(name: &str, text: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[(name, text)]), Default::default())
        .unwrap()
        .verify_provider(name)
}

#[test]
fn an_exact_tail_call_cannot_reissue_a_structured_delivery_as_a_relay() {
    use nera::session::diagnostics::ModuleReason;
    let chain = include_str!("../../spec/cases/modules/intrusive/chain.nera");
    for (lib, source, types, delegations) in [
        (
            "splice",
            LIB,
            "List Short Item Parts",
            &[
                ("create", "()->List", "()"),
                ("remove", "(q:List)->Parts", "(q)"),
                ("insert", "(q:Short,x:Item)->List", "(q,x)"),
                ("release", "(x:Item)->u64", "(x)"),
            ][..],
        ),
        (
            "chain",
            chain,
            "List",
            &[("rotate", "(q:List)->List", "(q)")][..],
        ),
        (
            "relocate",
            LIST,
            "List",
            &[
                ("take", "(x:Own<List>,k:u64)->Own<List>", "(x,k)"),
                ("insert", "(x:Own<List>,y:Own<List>)->Own<List>", "(x,y)"),
            ][..],
        ),
        (
            "nursery",
            trees::NURSERY,
            "Node Roots",
            &[("graft", "(x:Own<Node>,y:Own<Node>)->Roots", "(x,y)")][..],
        ),
        (
            "orchard",
            trees::ORCHARD,
            "Node Roots",
            &[("transplant", "()->Roots", "()")][..],
        ),
    ] {
        let p = provider(lib, source);
        let imports = types
            .split_whitespace()
            .map(|t| format!("use {lib}::{t};\n"))
            .collect::<String>();
        for &(op, sig, args) in delegations {
            let relay = format!(
                "module relay;\n{imports}use {lib}::{op};\npub fn forward{sig} {{return {op}{args};}}"
            );
            let local = CompilerSession::new(db(&[("relay", &relay)]), Default::default()).unwrap();
            let failure = local
                .verify_caller_detailed("relay", &[p.root()])
                .unwrap_err();
            assert_eq!(
                failure.diagnostic.reason,
                ModuleReason::DelegateMismatch,
                "{lib}::{op}"
            );
            assert!(matches!(
                failure.error,
                CallerError::Unsupported("structured delivery requires a direct application")
            ));
            let site = failure.diagnostic.primary.unwrap();
            assert_eq!(&relay[site.start()..site.end()], format!("{op}{args}"));
        }
    }
}

#[test]
fn issued_equations_replay_on_the_closed_abi_not_the_provider_numbering() {
    let p = provider("splice", LIB);
    assert_eq!(p.protocol_steps(), 31);
    let c = caller("exchange", APP, "main");
    let a = c.verify_caller("exchange", &[p.root()]).unwrap();
    let old = a.replay_protocols(&mut LogicBudget::default()).unwrap();
    assert_eq!(a.protocols(), Some(&old));
    assert_eq!(old.calls, 8);
    let changed = LIB
        .replace(
            "result.rest.head == q.head;\n    result.rest.last == q.last;",
            "result.rest.last == q.last;\n    result.rest.head == q.head;",
        )
        .replace("first", "middle")
        .replace("Linked", "Adjacent");
    assert_ne!(changed, LIB);
    let fresh = provider("splice", &changed);
    assert_eq!(a.check_reuse(&c, &[fresh.root()]), Ok(ReuseKind::Exact));
    let full = CompilerSession::modules(
        db(&[("exchange", APP), ("splice", &changed)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    assert!(matches!(
        full.link_application(&a, &[], &[&p]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&a, &[], &[&fresh]).unwrap();
    assert_eq!(linked.delivery_steps(), 31);
    let audit = linked.checked_protocols().unwrap();
    assert_eq!(
        (audit.sites, audit.unreachable, audit.observations),
        (8, 0, 8)
    );
    assert_eq!(audit.conservation.values().map(|x| x.0).sum::<usize>(), 3);
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn a_reversed_joint_fold_is_not_a_reversed_delivery() {
    let original = provider("splice", LIB);
    let customer = caller("exchange", APP, "main");
    let application = customer
        .verify_caller("exchange", &[original.root()])
        .unwrap();
    let reverse = LIB.replace(
        "fold Pair(h,b);\n    fold Detached(a);",
        "fold Detached(a);\n    fold Pair(h,b);",
    );
    assert_ne!(reverse, LIB);
    let fresh = provider("splice", &reverse);
    assert_eq!(fresh.protocol_steps(), 31);
    assert_eq!(
        application.check_reuse(&customer, &[fresh.root()]),
        Ok(ReuseKind::Exact)
    );
    let full = CompilerSession::modules(
        db(&[("exchange", APP), ("splice", &reverse)]),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    assert!(matches!(
        full.link_application(&application, &[], &[&original]),
        Err(LinkError::Input(_))
    ));
    let linked = full.link_application(&application, &[], &[&fresh]).unwrap();
    let report = linked.checked_protocols().unwrap();
    assert_eq!(
        (
            report.observations,
            report.logic_steps,
            linked.delivery_steps()
        ),
        (8, 871, 31)
    );
    linked.replay(&full).unwrap();
    assert_eq!(
        interpret(linked.validated_unit().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
    // Same underlying permutation of folded records; no change to the
    // public result field order or to the original leaf equation is implied.
    let wrong = reverse
        .replace(
            "result.rest.last == q.last;",
            "result.rest.last == q.first;",
        )
        .replace(
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        );
    assert!(matches!(
        sign("splice", &wrong),
        Err(ProviderError::Interface(_))
    ));
}

#[test]
fn missing_mistyped_or_duplicated_delivery_is_not_an_implicit_permutation() {
    let (body, defs) = LIB.split_once("delivery remove").unwrap();
    for text in [
        body.to_owned(),
        format!(
            "{body}delivery remove{}",
            defs.split_once("delivery insert").unwrap().0
        ),
    ] {
        assert!(matches!(
            sign("splice", &text),
            Err(ProviderError::Interface(_))
        ));
    }
    for (from, to) in [
        ("result.rest.head == q.head;", ""),
        ("result.rest.head == q.head;", "result.rest.last == q.head;"),
        (
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        ),
        (
            "result.item.node == q.first;",
            "result.item.key == q.first;",
        ),
        ("result.first == item.node;", "result.first == other.node;"),
        ("delivery insert", "pub delivery insert"),
        ("delivery remove", "delivery private_operation"),
    ] {
        let text = LIB.replace(from, to);
        assert_ne!(text, LIB);
        assert!(
            matches!(sign("splice", &text), Err(ProviderError::Frontend(_))),
            "{to}"
        );
    }
    let swapped = LIB
        .replace(
            "result.rest.last == q.last;",
            "result.rest.last == q.first;",
        )
        .replace(
            "result.item.node == q.first;",
            "result.item.node == q.last;",
        );
    assert!(matches!(
        sign("splice", &swapped),
        Err(ProviderError::Interface(_))
    ));
    // Even a physically valid implementation of a *different* partition
    // cannot silently change the advertised order by changing its proof.
    let both = swapped.replace("h.next=&raw mut *b; b.prev=&raw mut *h;\n    a.prev=null<Node>(); a.next=null<Node>();", "a.next=null<Node>(); b.prev=null<Node>();")
        .replace("    fold Pair(h,b);\n    fold Detached(a);","    fold Pair(h,a);\n    fold Detached(b);")
        .replace("Short{head:h,last:b}","Short{head:h,last:a}").replace("Item{node:a}","Item{node:b}");
    assert!(matches!(
        sign("splice", &both),
        Err(ProviderError::Interface(_))
    ));
}

#[test]
fn a_single_product_can_prove_a_different_permutation_but_not_by_value() {
    let lib = include_str!("../../spec/cases/modules/intrusive/chain.nera")
        .replace("b.value=30;", "b.value=12;");
    let correct = format!(
        "{lib}\ndelivery rotate {{ result.head == q.head; result.last == q.first; result.first == q.last; }}"
    );
    assert_eq!(provider("chain", &correct).protocol_steps(), 11);
    let wrong = format!(
        "{lib}\ndelivery rotate {{ result.head == q.head; result.last == q.last; result.first == q.first; }}"
    );
    assert!(matches!(
        sign("chain", &wrong),
        Err(ProviderError::Interface(_))
    ));
}
