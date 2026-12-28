//! Source declarations are issuance obligations, not caller assumptions.
use super::*;
use nera::{predicate_logic::LogicBudget, session::ProviderError};

const LIB: &str = include_str!("../../spec/cases/modules/intrusive/splice.nera");
const APP: &str = include_str!("../../spec/cases/modules/intrusive/exchange.nera");

fn sign(name: &str, text: &str) -> Result<VerifiedProvider, ProviderError> {
    CompilerSession::new(db(&[(name, text)]), Default::default())
        .unwrap()
        .verify_provider(name)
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
