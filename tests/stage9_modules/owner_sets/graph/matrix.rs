use super::*;

#[test]
fn every_subset_of_six_possible_incoming_fields_is_checked_including_a_disconnected_source() {
    // There is no connectedness/root assumption. All three fields (also
    // those after a scalar) count; a self-edge vanishes with its source.
    for mask in 0..64 {
        let mut text = String::from(
            "struct V { east:ptr<V>, tag:u64, west:ptr<V>, up:ptr<V>, }
          fn main()->u64 {
            let a=alloc<V>(1); let b=alloc<V>(1); let s=alloc<V>(1);
            let nil=null<V>(); let target=&raw mut *s;
            a.tag=42; b.tag=42; s.tag=42;
            s.east=target; s.west=target; s.up=target; ",
        );
        let mut slots = vec![];
        for (i, node) in ["a", "b"].iter().enumerate() {
            for (name, field) in [("east", 0), ("west", 2), ("up", 3)] {
                let value = if mask & (1 << slots.len()) != 0 {
                    "target"
                } else {
                    "nil"
                };
                slots.push((i, field));
                text.push_str(&format!("{node}.{name}={value};"));
            }
        }
        text.push_str("free(s); free(a); free(b); return 42; }");
        let x = Example::new(&text);
        let result = verify(&x, &[]);
        if mask == 0 {
            let report = result.unwrap();
            assert!(
                matches!(&report.observations[1].1,O::Removed{vertex,checked_cells:9,outgoing} if *vertex==x.id(2) && outgoing.len()==3)
            );
            assert_eq!(x.run(), [2, 0, 1]);
        } else {
            let F::Incoming {
                site,
                target,
                edge: found,
            } = result.unwrap_err()
            else {
                panic!("unexpected failure for {mask}")
            };
            assert_eq!((site, target), (x.drop_site(2), x.id(2)));
            assert!(
                slots
                    .iter()
                    .enumerate()
                    .any(|(i, &(node, field))| mask & (1 << i) != 0
                        && found == edge(&x, node, field))
            );
        }
    }
}

#[test]
fn reordering_redirects_keeps_the_frame_but_cannot_reuse_another_plan() {
    let original = Example::new(STRONG);
    let permuted = STRONG
        .replace(
            "a.jump=y; b.jump=x;",
            "b.jump=x; let unused=true; a.jump=y;",
        )
        .replace("d.arc=x; d.jump=w;", "d.jump=w; d.arc=x;");
    let x = Example::new(&permuted);
    let req = follows(&x);
    let checked = verify(&x, &req).unwrap();
    assert_eq!(x.run(), original.run());
    let incoming = |r: &Checked| {
        r.observations
            .iter()
            .filter_map(|(_, event)| match event {
                O::Removed {
                    checked_cells,
                    outgoing,
                    ..
                } => Some((*checked_cells, outgoing.len())),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        incoming(&checked),
        incoming(&verify(&original, &follows(&original)).unwrap())
    );
    assert_eq!(
        graph::check(&x.v, x.f, &original.plan, &req, &mut LogicBudget::default()),
        Err(F::Partition(E::Replay(ReplayError::Binding)))
    );
    // An otherwise untouched component can introduce an incoming edge after
    // initial publication. Restoring the component after deletion is too late.
    let changed = Example::new(&permuted.replace("free(c);", "v.jump=z; free(c); v.jump=p;"));
    assert_eq!(
        verify(&changed, &[]),
        Err(F::Incoming {
            site: changed.drop_site(2),
            target: changed.id(2),
            edge: edge(&changed, 4, 2)
        })
    );
}

#[test]
fn a_foreign_pointer_cannot_silently_drop_out_of_the_schema() {
    let x=Example::new("struct Vertex { arc:ptr<Vertex>, other:ptr<u64>, }
        fn main()->u64 {let a=alloc<Vertex>(1); a.arc=null<Vertex>(); a.other=null<u64>();free(a);return 42;}");
    assert_eq!(verify(&x, &[]), Err(F::Schema));
    let x=Example::new("struct V { up:ptr<V>, } struct W { up:ptr<W>, }
        fn main()->u64 {let a=alloc<V>(1); a.up=null<V>();let b=alloc<W>(1);b.up=null<W>();free(b);free(a);return 42;}");
    assert_eq!(verify(&x, &[]), Err(F::Schema));
}
