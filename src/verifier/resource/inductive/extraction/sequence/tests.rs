use super::*;
use step::{ANSWER as Selected, ITEM as Child, Node::Root, SUFFIX as Rest};

#[test]
fn observed_prefix_word_substitution_needs_real_reads_and_a_matching_child_continuation() {
    let mut p = Prefix::new(Root);
    for next in [None, Some(Child)] {
        assert!(Source::derive(&p, None, None, None).is_none());
        let mut short = p.clone();
        short.record(Root, next).unwrap();
        assert_eq!(
            Source::derive(&short, None, None, None).is_some(),
            next.is_none()
        );
        assert!(Source::derive(&short, None, Some(true), None).is_none());
    }
    p.record(Root, Some(Child)).unwrap();
    p.record(Child, Some(Rest)).unwrap();
    for decision in [None, Some(false), Some(true)] {
        for returned in [None, Some(Root), Some(Child), Some(Rest), Some(Selected)] {
            let source = Source::derive(&p, None, decision, returned);
            assert_eq!(
                source.is_some(),
                matches!(
                    (decision, returned),
                    (Some(true), None) | (Some(false), Some(step::ITEM | step::ANSWER))
                )
            );
            if let Some(source) = source {
                assert_eq!(source.atom(Rest).is_none(), returned == Some(Selected));
                assert_eq!(source.atom(Selected).is_some(), returned == Some(Selected));
            }
        }
    }
    assert!(Source::derive(&p, Some(Child), None, None).is_none());
    assert!(Source::derive(&p, Some(Selected), None, None).is_none());
}

#[test]
fn observed_prefix_equations_and_contexts_do_not_read_report_labels() {
    use Atom::{Head, Item, Next, Suffix};
    // Seven independent observations. Substitute every label into each
    // output; the model must still compare the actual ordered originals.
    let mut rows = vec![];
    for (reads, separate, answer, child, input) in [
        (vec![None], None, None, None, vec![Head]),
        (vec![Some(Child), None], None, None, None, vec![Head, Next]),
        (
            vec![Some(Child), Some(Rest)],
            None,
            Some(true),
            None,
            vec![Head, Item, Suffix],
        ),
        (
            vec![Some(Child), Some(Rest)],
            None,
            Some(false),
            Some(Child),
            vec![Head, Next, Suffix],
        ),
        (
            vec![Some(Child), Some(Rest)],
            None,
            Some(false),
            Some(Selected),
            vec![Head, Next, Atom::Prefix, Item, Suffix],
        ),
        (vec![None], Some(Child), None, None, vec![Head]),
        (
            vec![Some(Rest)],
            Some(Child),
            None,
            None,
            vec![Head, Suffix],
        ),
    ] {
        let mut p = Prefix::new(Root);
        for next in reads {
            p.record(*p.names().last().unwrap(), next).unwrap();
        }
        let source = Source::derive(&p, separate, answer, child).unwrap();
        assert_eq!(source.input, input);
        let spec = if separate.is_some() {
            SequenceSpec::after_root()
        } else {
            SequenceSpec::first_internal(Selector::Address)
        };
        let result = source.expand(&spec).unwrap();
        rows.push((source, result));
    }
    let labels = Case::propose()
        .into_iter()
        .map(Branch::Extract)
        .chain([false, true].map(|suffix| Branch::Insert { suffix }));
    for branch in labels {
        for (source, expected) in &rows {
            for (_, actual) in &rows {
                let mut budget = LogicBudget::default();
                let law = model::lemma(&mut budget).unwrap();
                let mut e = Equation {
                    branch,
                    site: VirLocation::Terminator {
                        function: VirFunctionId::new(0),
                        block: VirBlockId::new(0),
                    },
                    remaining: actual.0.clone(),
                    detached: actual.1,
                };
                let check = |e: &Equation| {
                    model::check(
                        std::slice::from_ref(source),
                        std::slice::from_ref(e),
                        law,
                        &mut LogicBudget::default(),
                    )
                };
                assert_eq!(check(&e).is_ok(), expected == actual);
                e.remaining.reverse();
                assert_eq!(
                    check(&e).is_ok(),
                    expected.0 == e.remaining && expected.1 == e.detached
                );
            }
        }
    }
}
