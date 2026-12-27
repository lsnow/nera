use super::super::super::Failure as ChainFailure;
use super::*;
use crate::{SourceFile, verification::verify_source};

fn sample(src: &str, check: impl FnOnce(&Edit<'_>, &[Hole], Lists, Trace<'_>, fields::Book)) {
    let preview = verify_source(
        &SourceFile::from_text("orders.nera", src),
        Default::default(),
    );
    assert!(preview.is_checked());
    let mut b = LogicBudget::default();
    let (mut trace, element) = Trace::prefix(
        &preview,
        preview.validated_unit().unwrap().runtime().entry,
        &mut b,
    )
    .unwrap();
    let ids = trace.pool(POOL).unwrap();
    let prev = VirFieldId::new(0);
    let next = VirFieldId::new(1);
    let pair = trace.pair(element, prev, next).unwrap();
    let layout = Layout::split(
        trace.memory,
        element,
        [(4, [prev, next])].into_iter(),
        &mut b,
    )
    .unwrap();
    let mut book = layout.book(&ids, &mut b).unwrap();
    let mut lists = Lists::default();
    for (set, run) in [(0, &ids[..2]), (1, &ids[2..4]), (2, &ids[4..])] {
        lists.chains.insert(set, run.to_vec());
        book.change(4, Independent, Set(set), run, &mut b).unwrap();
    }
    trace
        .register(pair, &lists, Grouping::Fields(POOL))
        .unwrap();
    let hole = |set, node, fill| {
        let stamp = book.get(node, 4).unwrap();
        assert_eq!(stamp.place, Set(set));
        Hole {
            first: stamp,
            last: stamp,
            fill,
        }
    };
    let holes = [hole(0, ids[1], ids[2]), hole(1, ids[2], ids[1])];
    let spec = Spec {
        hooks: [(
            4,
            Hook {
                prev,
                next,
                initial: lists.clone(),
            },
        )]
        .into(),
        steps: vec![],
    };
    check(
        &Edit {
            index: 0,
            hook: 4,
            pair,
            element,
            layout: &layout,
            spec: &spec,
        },
        &holes,
        lists,
        trace,
        book,
    );
}

// The last assignment either restores the correct incoming edge or is an
// otherwise safe write of the old value. Never execute the broken fixture.
const ORDERS:&str="struct V {p:ptr<V>,q:ptr<V>,} fn main()->u64 {
    let n=null<V>();let a=alloc<V>(1);let b=alloc<V>(1);let c=alloc<V>(1);let d=alloc<V>(1);let e=alloc<V>(1);
    let pa=&raw mut *a;let pb=&raw mut *b;let pc=&raw mut *c;let pd=&raw mut *d;
    a.p=n;a.q=pb;b.p=pa;b.q=n;c.p=n;c.q=pd;d.p=pc;d.q=n;e.p=n;e.q=n;
    a.q=pc;c.p=pa;c.q=n;b.p=n;b.q=pd;d.p=pb;
    free(e);free(a);free(b);free(c);free(d);return 42;}";

#[test]
fn no_publication_on_the_last_wrong_cell_or_missing_commit_charge() {
    for (src, broken) in [
        (ORDERS.to_owned(), false),
        (ORDERS.replace("d.p=pb;", "d.p=pc;"), true),
    ] {
        sample(&src, |edit, holes, mut lists, mut trace, mut book| {
            let mut b = LogicBudget::default();
            if !broken {
                let (proof, uses) = edit
                    .replace(
                        holes,
                        &mut lists.clone(),
                        &mut trace.clone(),
                        &mut book.clone(),
                        &mut b,
                    )
                    .unwrap();
                assert_eq!(uses.len(), 6);
                assert_eq!(
                    proof.delta.frame,
                    lists.chains[&2].iter().copied().collect()
                );
                let mut short = LogicBudget::default();
                short.charge(b.remaining() + 1).unwrap();
                b = short;
            }
            let original = (
                lists.clone(),
                book.clone(),
                trace.site(),
                trace.requests.clone(),
                trace.changes.clone(),
            );
            let result = edit.replace(holes, &mut lists, &mut trace, &mut book, &mut b);
            if broken {
                assert!(matches!(
                    result,
                    Err(Failure::Chain(ChainFailure::Write(_)))
                ))
            } else {
                assert!(matches!(result, Err(Failure::Chain(ChainFailure::Budget))));
                assert_eq!(b.remaining(), 0);
            }
            trace
                .check_fields(&edit.layout.cells(), &mut LogicBudget::default())
                .unwrap();
            assert_eq!(
                (lists, book, trace.site(), trace.requests, trace.changes),
                original
            );
        });
    }
}

#[test]
fn adjacent_constraints_merge_by_cell_but_never_choose_the_last_target() {
    sample(ORDERS, |edit, _, lists, _, _| {
        let mut links = Links::new();
        let nodes = &lists.chains[&0];
        boundary(&mut links, edit.pair, nodes, 0, 1, 0).unwrap();
        boundary(&mut links, edit.pair, nodes, 1, 2, 0).unwrap();
        assert_eq!(links.len(), 4);
        let other = [nodes[0], lists.chains[&1][0]];
        assert_eq!(
            boundary(&mut links, edit.pair, &other, 0, 1, 0),
            Err(Failure::Context(0))
        );
    });
}
