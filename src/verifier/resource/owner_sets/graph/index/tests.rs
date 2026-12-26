use super::super::super::tests::fixture;
use super::*;
use crate::predicate_logic::MAX_SUBSTITUTION_NODES;
const SRC: &str = include_str!("../../../../../../tests/support/strong-graph.nera");
fn limited(n: usize) -> LogicBudget {
    let mut b = LogicBudget::default();
    b.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
    b
}

#[test]
fn deletion_rederives_all_incidence_slots_and_commits_only_after_its_last_charge() {
    fixture(
        SRC,
        |op| matches!(op, I::ObjectDrop { .. }),
        |partition, m, state, _, site, _, claims| {
            let nodes = claims
                .iter()
                .map(|c| Id::vir_allocation_site(c.binding.pointer))
                .collect::<BTreeSet<_>>();
            let id = |i: usize| Id::vir_allocation_site(claims[i].binding.pointer);
            let (a, b, c, u, d) = (id(0), id(1), id(2), id(3), id(5));
            let cells = schema(
                m,
                partition.element(c).unwrap(),
                &mut LogicBudget::default(),
            )
            .unwrap();
            let mut good = Index::default();
            let mut short = limited(6 + 12);
            assert_eq!(
                good.publish(state, site, &nodes, &cells, &mut short),
                Err(F::Budget)
            );
            assert_eq!(good, Index::default());
            assert_eq!(
                good.publish(state, site, &nodes, &cells, &mut limited(19)),
                Ok(12)
            );
            assert_eq!(good.incoming[&c].len(), 0);
            // Swapping two same-sized incidence sets preserves both indegrees,
            // the graph-wide union, and the absence of edges into the victim.
            let mut wrong = good.clone();
            let x = Edge {
                source: a,
                field: VirFieldId::new(1),
            };
            let y = Edge {
                source: b,
                field: VirFieldId::new(1),
            };
            wrong.redirect(site, x, Some(b), Some(a)).unwrap();
            wrong.redirect(site, y, Some(a), Some(b)).unwrap();
            for node in &nodes {
                assert_eq!(good.incoming[node].len(), wrong.incoming[node].len());
            }
            let mut missing = good.clone();
            missing.incoming.get_mut(&a).unwrap().remove(&Edge {
                source: d,
                field: VirFieldId::new(1),
            });
            let mut frame = good.clone();
            frame.incoming.remove(&u);
            for (mut index, err) in [
                (wrong, F::Index(site)),
                (missing, F::Index(site)),
                (frame, F::Coverage(site)),
            ] {
                let old = index.clone();
                assert_eq!(
                    index.remove(state, site, c, &cells, &mut LogicBudget::default()),
                    Err(err)
                );
                assert_eq!(index, old);
            }
            let original = good.clone();
            let mut short = limited(6 + 12 + 2);
            assert_eq!(
                good.remove(state, site, c, &cells, &mut short),
                Err(F::Budget)
            );
            assert_eq!(good, original);
            assert!(short.remaining() < 20);
            good.remove(state, site, c, &cells, &mut limited(21))
                .unwrap();
            assert_eq!(good.incoming.len(), 5);
            assert!(!good.incoming.contains_key(&c));
            assert_eq!(good.incoming[&u], original.incoming[&u]);
            assert!(
                good.incoming
                    .values()
                    .flatten()
                    .all(|edge| edge.source != c)
            );
        },
    );
}
