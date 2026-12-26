use super::super::tests::fixture;
use super::*;
use crate::predicate_logic::MAX_SUBSTITUTION_NODES;
use Place::{Independent, Set};
const TASKS: &str = include_str!("../../../../../tests/support/multi-link.nera");

fn with_fields(run: impl FnOnce(&Layout, Book, [Id; 3], Request)) {
    fixture(
        TASKS,
        |op| matches!(op, I::Store { .. }),
        |partition, m, _, _, site, _, claims| {
            let ids = [0, 1, 2].map(|i| Id::vir_allocation_site(claims[i].binding.pointer));
            let mut b = LogicBudget::default();
            let f = VirFieldId::new;
            let layout = Layout::split(
                m,
                partition.element(ids[0]).unwrap(),
                [(7, [f(0), f(4)]), (9, [f(1), f(3)])].into_iter(),
                &mut b,
            )
            .unwrap();
            let book = layout.book(&ids, &mut b).unwrap();
            run(
                &layout,
                book,
                ids,
                Request {
                    site,
                    member: access::Member {
                        set: 0,
                        claim: Claim {
                            revision: 1,
                            ..claims[0]
                        },
                    },
                    range: ByteRange::new(32, 40).unwrap(),
                    mode: Mode::Write,
                    via: None,
                },
            );
        },
    );
}
fn limited(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}

#[test]
fn checking_the_exact_cell_does_not_give_away_the_holes_between_two_fields() {
    with_fields(|layout, mut book, [a, b, _], r| {
        book.change(7, Independent, Set(1), &[a, b], &mut limited(3))
            .unwrap();
        let allowed = [Set(1); 2];
        let valid = layout.usage(7, allowed, &r, &book).unwrap();
        assert_eq!(valid.stamp.node, a);
        assert_eq!(valid.field, VirFieldId::new(4));
        for (lo, hi) in [
            (0, 40),
            (8, 16),
            (16, 24),
            (24, 32),
            (24, 40),
            (32, 39),
            (33, 40),
        ] {
            let wrong = Request {
                range: ByteRange::new(lo, hi).unwrap(),
                ..r
            };
            assert_eq!(
                layout.usage(7, allowed, &wrong, &book),
                Err(F::Access(r.site, 7))
            );
        }
        assert_eq!(
            layout.usage(9, allowed, &r, &book),
            Err(F::Access(r.site, 9))
        );
        assert_eq!(
            layout.usage(7, [Set(2); 2], &r, &book),
            Err(F::Source(a, 7))
        );
        book.change(7, Set(1), Set(1), &[a, b], &mut limited(3))
            .unwrap();
        book.require(valid.stamp).unwrap();
        book.change(7, Set(1), Set(2), &[a, b], &mut limited(3))
            .unwrap();
        assert!(matches!(book.require(valid.stamp), Err(F::Stale { .. })));
        assert_eq!(book.get(a, 9).unwrap().revision, 0);
    });
}
#[test]
fn the_last_hook_and_commit_budget_are_checked_before_any_field_is_returned() {
    with_fields(|_, mut book, [a, b, c], r| {
        book.change(9, Independent, Set(0), &[c], &mut limited(2))
            .unwrap();
        let saved = book.clone();
        for nodes in [[a, b, c], [a, b, a]] {
            assert!(matches!(
                book.change(9, Independent, Set(1), &nodes, &mut limited(4)),
                Err(F::Source(_, 9))
            ));
            assert_eq!(book, saved);
        }
        let mut short = limited(3);
        assert_eq!(
            book.change(7, Independent, Set(1), &[a, b, c], &mut short),
            Err(F::Budget)
        );
        assert_eq!(short.remaining(), 0);
        assert_eq!(book, saved);
        assert_eq!(
            book.reclaim(r.site, c, &mut limited(3)),
            Err(F::Outstanding(r.site, saved.get(c, 9).unwrap()))
        );
        assert_eq!(book.reclaim(r.site, a, &mut limited(2)), Err(F::Budget));
        assert_eq!(book, saved);
        let mut missing = book.clone();
        missing.live.get_mut(&c).unwrap().remove(&9);
        assert_eq!(missing.reclaim(r.site, c, &mut limited(3)), Err(F::Schema));
        let mut swapped = book.clone();
        swapped
            .live
            .get_mut(&c)
            .unwrap()
            .insert(9, saved.get(a, 9).unwrap());
        assert_eq!(
            swapped.reclaim(r.site, c, &mut limited(3)),
            Err(F::Missing(c, 9))
        );
        assert_eq!(book.reclaim(r.site, a, &mut limited(3)).unwrap().len(), 2);
        assert_eq!(book.reclaim(r.site, a, &mut limited(3)), Err(F::Schema));
    });
}
