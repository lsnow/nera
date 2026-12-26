use super::*;
use nera::verifier::owner_sets::{
    access::Failure as AccessFailure,
    graph::{self, Checked, Edge, Failure as F, Follow, Observation as O},
};
#[path = "graph/matrix.rs"]
mod matrix;
const STRONG: &str = include_str!("../../support/strong-graph.nera");
fn verify(x: &Example, requirements: &[Follow]) -> Result<Checked, F> {
    graph::check(
        &x.v,
        x.f,
        &x.plan,
        requirements,
        &mut LogicBudget::default(),
    )
}
fn edge(x: &Example, i: usize, field: u32) -> Edge {
    Edge {
        source: x.id(i),
        field: VirFieldId::new(field),
    }
}
fn loads(x: &Example) -> Vec<(VirLocation, VirValueId)> {
    x.instructions()
        .enumerate()
        .filter_map(|(i, op)| match op {
            I::Load { result, .. } => Some((x.sites[i], result.id)),
            _ => None,
        })
        .collect()
}
fn follows(x: &Example) -> Vec<Follow> {
    let reads = loads(x);
    [0, 2, 4, 12, 14]
        .map(|i| Follow {
            site: reads[i + 1].0,
            via: reads[i].1,
        })
        .to_vec()
}
#[test]
fn growing_and_shrinking_a_cyclic_graph_preserves_each_original_vertex() {
    let x = Example::new(STRONG);
    let req = follows(&x);
    let (result, cost) = measure(|| verify(&x, &req));
    let report = result.unwrap();
    assert_eq!(cost.programs, 0);
    let [a, b, c, u, v, d, e] = [0, 1, 2, 3, 4, 5, 6].map(|i| x.id(i));
    let mut batches = vec![];
    let mut removed = vec![];
    let mut changes = vec![];
    for (site, event) in &report.observations {
        match event {
            O::Published { nodes, non_null } => batches.push((nodes.clone(), *non_null)),
            O::Redirected {
                edge,
                old: Some(id),
                new,
            } if *id == c => changes.push((*edge, *new)),
            O::Removed {
                vertex,
                checked_cells,
                outgoing,
            } => {
                let index = x
                    .owners
                    .iter()
                    .position(|binding| Id::vir_allocation_site(binding.pointer) == *vertex)
                    .unwrap();
                assert_eq!(*site, x.drop_site(index));
                assert!(outgoing.iter().all(|(edge, _)| edge.source == *vertex));
                removed.push((*vertex, *checked_cells, outgoing.len()));
            }
            _ => {}
        }
    }
    assert_eq!(
        batches,
        vec![
            ([a, b, c, u, v].into(), 10),
            ([d].into(), 2),
            ([e].into(), 2)
        ]
    );
    assert_eq!(
        changes,
        [
            (edge(&x, 0, 2), Some(b)),
            (edge(&x, 1, 2), Some(a)),
            (edge(&x, 5, 1), Some(a)),
            (edge(&x, 5, 2), Some(d))
        ]
    );
    assert_eq!(
        removed,
        [
            (c, 12, 2),
            (d, 12, 2),
            (e, 10, 1),
            (b, 8, 2),
            (a, 6, 0),
            (v, 4, 2),
            (u, 2, 1)
        ]
    );
    let released = report
        .partition
        .events
        .iter()
        .filter_map(|(_, ev)| match ev {
            Event::Released { id, .. } => Some(*id),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(released, [c, d, e, b, a, v, u]);
    assert_eq!(x.run(), [2, 5, 6, 1, 0, 4, 3]);
    assert!(
        report.partition.events.iter().any(
            |(_, ev)| matches!(ev,Event::Rebound{id,binding} if *id==d && *binding!=x.owners[5])
        )
    );
    let r = report.partition.replay;
    assert_eq!(
        (
            r.instructions,
            r.steps,
            r.logic_steps,
            report.partition.logic_steps,
            report.logic_steps
        ),
        (207, 82, 291, 650, 1028)
    );
    for missing in [0, 1] {
        let mut budget = LogicBudget::default();
        budget
            .charge(MAX_SUBSTITUTION_NODES - report.logic_steps + missing)
            .unwrap();
        let result = graph::check(&x.v, x.f, &x.plan, &req, &mut budget);
        if missing == 0 {
            assert_eq!(result.unwrap(), report)
        } else {
            assert_eq!(result, Err(F::Partition(E::Budget)))
        }
    }
    let mut truncated = x.plan.clone();
    let last = truncated.steps.pop().unwrap();
    assert_eq!(
        graph::check(&x.v, x.f, &truncated, &req, &mut LogicBudget::default()),
        Err(F::Partition(E::Replay(ReplayError::Missing(last.site))))
    );
    assert!(x.v.is_checked());
}

#[test]
fn new_edges_cannot_name_a_retired_vertex_even_just_until_the_next_store() {
    let src = STRONG.replace("b.jump=t;", "b.jump=z; b.jump=t;");
    let x = Example::new(&src);
    let fresh = x
        .instructions()
        .enumerate()
        .filter_map(|(i, op)| matches!(op, I::Allocate { .. }).then_some(i))
        .last()
        .unwrap();
    let stale = x
        .instructions()
        .enumerate()
        .find(|(i, op)| *i > fresh && matches!(op, I::Store { .. }))
        .unwrap()
        .0;
    assert_eq!(
        verify(&x, &[]),
        Err(F::Target {
            site: x.sites[stale],
            edge: edge(&x, 1, 2),
            value: Address::Location(x.id(2), 0)
        })
    );
    assert!(x.v.is_checked());
    let src = STRONG
        .replace("e.arc=w;", "e.arc=z;")
        .replace("b.jump=t;", "e.arc=w; b.jump=t;");
    let x = Example::new(&src);
    assert!(
        matches!(verify(&x,&[]),Err(F::Target{edge:slot,value:Address::Location(id,0),..}) if id==x.id(2) && slot==edge(&x,6,1))
    );
}

#[test]
fn a_link_read_must_still_connect_the_actual_payload_and_cannot_lend_its_token() {
    let x = Example::new(STRONG);
    let req = follows(&x);
    let mut wrong = req.clone();
    wrong[1].via = req[0].via;
    assert_eq!(
        verify(&x, &wrong),
        Err(F::Partition(E::Access(req[1].site, AccessFailure::Link)))
    );
    wrong = req.clone();
    wrong.push(req[0]);
    assert_eq!(verify(&x, &wrong), Err(F::Follow(req[0].site)));
    let changed =
        Example::new(&STRONG.replace("let first=c.value;", "a.jump=z; let first=c.value;"));
    let fresh = follows(&changed);
    assert!(verify(&changed, &[]).is_ok());
    assert_eq!(
        verify(&changed, &fresh),
        Err(F::Partition(E::Access(fresh[0].site, AccessFailure::Link)))
    );
    let unaffected =
        Example::new(&STRONG.replace("let first=c.value;", "a.arc=y; let first=c.value;"));
    verify(&unaffected, &follows(&unaffected)).unwrap();
    // The same payload value in a new vertex is not a match for an old read.
    let stale = [Follow {
        site: loads(&x)[13].0,
        via: loads(&x)[0].1,
    }];
    assert_eq!(
        verify(&x, &stale),
        Err(F::Partition(E::Access(stale[0].site, AccessFailure::Link)))
    );
    let renamed = Example::new(&STRONG.replace(
        "assert d.jump==w;\n    let moved=d;",
        "let moved=d; assert moved.jump==w;",
    ));
    let fresh = follows(&renamed);
    assert!(verify(&renamed, &[]).is_ok());
    assert_eq!(
        verify(&renamed, &fresh),
        Err(F::Partition(E::Access(fresh[4].site, AccessFailure::Link)))
    );
}

#[test]
fn every_omitted_or_late_redirect_is_rejected_at_the_start_of_removal() {
    for (old, new, source, field) in [
        ("a.jump=y;", "", 0, 2),
        ("b.jump=x;", "", 1, 2),
        ("d.arc=x;", "", 5, 1),
        ("d.jump=w;", "", 5, 2),
    ] {
        let src = STRONG
            .replacen(old, new, 1)
            .replacen("free(c);", &format!("free(c); {old}"), 1);
        let x = Example::new(&src);
        assert_eq!(
            verify(&x, &[]),
            Err(F::Incoming {
                site: x.drop_site(2),
                target: x.id(2),
                edge: edge(&x, source, field)
            })
        );
        assert_eq!(x.run(), [2, 5, 6, 1, 0, 4, 3]);
    }
}
