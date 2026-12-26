//! Independent source generator: compare complete neighbor tables, not the
//! checker's cut or the order in which it selects boundary obligations.
use super::*;
use std::fmt::Write;

fn neighbors(lists: &[Vec<usize>]) -> [[Option<usize>; 2]; 8] {
    let mut pairs = [[None; 2]; 8];
    for list in lists {
        for pair in list.windows(2) {
            pairs[pair[0]][1] = Some(pair[1]);
            pairs[pair[1]][0] = Some(pair[0]);
        }
    }
    pairs
}
fn name(id: usize) -> char {
    (b'a' + id as u8) as char
}
fn addr(id: Option<usize>) -> String {
    id.map_or_else(|| "nil".to_owned(), |i| format!("p{}", name(i)))
}
fn program(history: &[Vec<Vec<usize>>]) -> Example {
    let mut src = RANGE.split_once("// Move").unwrap().0.to_owned();
    let mut old = neighbors(&[vec![0, 1, 2, 3], vec![4, 5], vec![6, 7]]);
    for lists in history {
        let new = neighbors(lists);
        for i in (0..8).rev() {
            for (j, field) in ["prev", "next"].iter().enumerate() {
                if old[i][j] != new[i][j] {
                    writeln!(src, "{}.{field}={};", name(i), addr(new[i][j])).unwrap();
                }
            }
        }
        old = new;
    }
    for list in history.last().unwrap() {
        for &id in list.iter().rev() {
            writeln!(src, "assert {}.prev=={};", name(id), addr(old[id][0])).unwrap();
        }
    }
    for i in 0..8 {
        writeln!(src, "free({});", name(i)).unwrap();
    }
    src.push_str("return 42; }");
    Example::new(&src)
}

fn scans(s: &mut Spec) {
    for &set in &[7, 42, 8] {
        s.actions.push(Scan {
            set,
            direction: Backward,
        });
    }
}

#[test]
fn every_nonempty_interval_and_remaining_gap_including_both_physical_ends() {
    let mut totals = [0; 2];
    for lo in 0..4 {
        for hi in lo..4 {
            let moving = (lo..=hi).collect::<Vec<_>>();
            let rest = (0..4).filter(|i| !moving.contains(i)).collect::<Vec<_>>();
            for (k, to) in [A, B].into_iter().enumerate() {
                let original = [rest.clone(), vec![4, 5], vec![6, 7]];
                for pos in 0..=original[k].len() {
                    if k == 0 && pos == lo {
                        continue;
                    }
                    let before = original[k].get(pos).copied();
                    let mut final_order = original.to_vec();
                    final_order[k].splice(pos..pos, moving.iter().copied());
                    let x = program(std::slice::from_ref(&final_order));
                    let mut s = spec(&x);
                    s.actions = vec![Splice {
                        from: A,
                        first: x.id(lo),
                        last: x.id(hi),
                        to,
                        before: before.map(|i| x.id(i)),
                    }];
                    scans(&mut s);
                    let got = check(&x, &s).unwrap();
                    for (set, list) in [7, 42, 8].into_iter().zip(final_order) {
                        assert_eq!(
                            got.final_lists.chains[&set],
                            list.iter().map(|&id| x.id(id)).collect::<Vec<_>>()
                        );
                    }
                    assert!(got.final_lists.detached.is_empty());
                    let changes = got
                        .partition
                        .events
                        .iter()
                        .filter(|(_, ev)| matches!(ev, Event::Changed { from: A, to: B, .. }))
                        .count();
                    assert_eq!(changes, k);
                    assert_eq!(x.run(), [0, 1, 2, 3, 4, 5, 6, 7]);
                    totals[k] += 1;
                }
            }
        }
    }
    assert_eq!(totals, [20, 30]);
}

#[test]
fn remove_and_reinsert_the_same_allocation_then_reject_the_old_source() {
    for item in 0..4 {
        let rest = (0..4).filter(|&i| i != item).collect::<Vec<_>>();
        let x = program(&[
            vec![rest.clone(), vec![4, 5], vec![6, 7]],
            vec![rest, vec![4, item, 5], vec![6, 7]],
        ]);
        let mut s = spec(&x);
        let id = x.id(item);
        let take = Splice {
            from: A,
            first: id,
            last: id,
            to: Loose,
            before: None,
        };
        let put = Splice {
            from: Loose,
            first: id,
            last: id,
            to: B,
            before: Some(x.id(5)),
        };
        s.actions = vec![take, put];
        scans(&mut s);
        let got = check(&x, &s).unwrap();
        assert_eq!(got.final_lists.chains[&42], [x.id(4), id, x.id(5)]);
        let seq = got
            .partition
            .events
            .iter()
            .filter_map(|(_, e)| match e {
                Event::Changed { revisions, .. } => revisions.get(&id).copied(),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(seq, [1, 2, 3, 4]);
        s.actions.insert(2, take);
        assert_eq!(check(&x, &s), Err(F::Cut(2)));
        s.actions[2] = put;
        assert_eq!(check(&x, &s), Err(F::Cut(2)));
    }
}

#[test]
fn a_later_cut_uses_the_closed_middle_not_the_original_neighbors() {
    let x = program(&[
        vec![vec![0, 3], vec![4, 1, 2, 5], vec![6, 7]],
        vec![vec![2, 5, 0, 3], vec![4, 1], vec![6, 7]],
    ]);
    let mut s = spec(&x);
    s.actions.truncate(1);
    s.actions.push(Splice {
        from: B,
        first: x.id(2),
        last: x.id(5),
        to: A,
        before: Some(x.id(0)),
    });
    scans(&mut s);
    let got = check(&x, &s).unwrap();
    assert_eq!(got.final_lists.chains[&7], [2, 5, 0, 3].map(|i| x.id(i)));
    assert_eq!(got.final_lists.chains[&42], [4, 1].map(|i| x.id(i)));
    assert!(
        matches!(&got.observations[1],Observation::Spliced{nodes,..} if nodes==&[x.id(2),x.id(5)])
    );
    s.actions.swap(0, 1);
    assert_eq!(check(&x, &s), Err(F::Cut(0)));
}

#[test]
fn moving_a_whole_chain_to_an_empty_set_changes_only_the_cleanup_group() {
    let x = program(&[vec![vec![], vec![4, 5], vec![6, 7], vec![0, 1, 2, 3]]]);
    let mut s = spec(&x);
    s.initial.chains.insert(99, vec![]);
    s.actions = vec![Splice {
        from: A,
        first: x.id(0),
        last: x.id(3),
        to: Set(99),
        before: None,
    }];
    scans(&mut s);
    s.actions.push(Scan {
        set: 99,
        direction: Backward,
    });
    let got = check(&x, &s).unwrap();
    assert_eq!(got.final_lists.chains[&99], s.initial.chains[&7]);
    assert!(got.final_lists.chains[&7].is_empty());
    assert!(matches!(&got.observations[0],Observation::Spliced{writes,..} if writes.is_empty()));
    assert!(got.partition.events.iter().any(
        |(_, e)| matches!(e,Event::Changed{from:A,to:Set(99),revisions} if revisions.len()==4)
    ));
}
