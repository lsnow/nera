//! Exact partitions of a finite set of binary observations. A dimension
//! may only be observed under a previously established prerequisite. No
//! observation is a permission, and an inactive test is not a false test.
use super::super::{MAX_LOGIC_PARAMETERS, MAX_SUBSTITUTION_NODES};
use std::collections::{BTreeMap, BTreeSet};

/// Check supplied clauses, not equality with the output of a generator.
/// A clause fixes every enabled dimension, in any order, and no others.
/// Two distinct well-formed clauses disagree on their first differing
/// enabled test. They therefore cover disjoint cubes of the full Boolean
/// space. Count each cube symbolically, including all inactive coordinates.
pub(crate) fn complete<K: Copy + Ord>(
    axes: &[(K, Option<(K, bool)>)],
    clauses: impl IntoIterator<Item = impl IntoIterator<Item = (K, bool)>>,
) -> bool {
    if axes.len() > MAX_LOGIC_PARAMETERS {
        return false;
    }
    let mut keys = BTreeSet::new();
    for &(key, when) in axes {
        if when.is_some_and(|(p, _)| !keys.contains(&p)) || !keys.insert(key) {
            return false;
        }
    }
    let mut remaining = 1u64 << axes.len();
    let mut seen = BTreeSet::new();
    for clause in clauses {
        if seen.len() >= MAX_SUBSTITUTION_NODES {
            return false;
        }
        let mut row = BTreeMap::new();
        for (key, value) in clause {
            if !keys.contains(&key) || row.insert(key, value).is_some() {
                return false;
            }
        }
        let mut bits = 0u64;
        for (index, &(key, when)) in axes.iter().enumerate() {
            let enabled = when.is_none_or(|(p, v)| row.get(&p) == Some(&v));
            if row.contains_key(&key) != enabled {
                return false;
            }
            if row.get(&key) == Some(&true) {
                bits |= 1u64 << index;
            }
        }
        // Enabledness depends only on earlier values, so equal bits imply
        // equal domains too. A duplicate cannot spend the same cube twice.
        if !seen.insert(bits) {
            return false;
        }
        let size = 1u64 << (axes.len() - row.len());
        let Some(left) = remaining.checked_sub(size) else {
            return false;
        };
        remaining = left;
    }
    remaining == 0
}

/// The leaf retains the supplied row ordinal, not an encoding of the
/// answers. Forks can be suspended until a later result is available.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Branch<K> {
    Leaf(usize),
    Fork(K, [usize; 2]),
}

pub(crate) struct Tree<K>(Vec<Branch<K>>);

impl<K: Copy> Tree<K> {
    pub(crate) fn at(&self, index: usize) -> Option<Branch<K>> {
        self.0.get(index).copied()
    }
}

/// Check an adaptive binary partition from *observed* question paths.
/// The next question may differ between branches but not between witnesses
/// with the same prefix. Both answers must be present. A leaf consumes its
/// entire prefix: neither duplicates nor extensions can use it again.
/// Callers must independently bind each question and answer to its source.
pub(crate) fn tree<K: Copy + Eq>(
    paths: impl IntoIterator<Item = impl IntoIterator<Item = (K, bool)>>,
) -> Option<Tree<K>> {
    let mut nodes = vec![None];
    for (ordinal, path) in paths.into_iter().enumerate() {
        let mut at = 0;
        for (depth, (key, answer)) in path.into_iter().enumerate() {
            if depth >= MAX_LOGIC_PARAMETERS {
                return None;
            }
            let arms = match nodes[at] {
                None if nodes.len() < 2 * MAX_SUBSTITUTION_NODES - 1 => {
                    let arms = [nodes.len(), nodes.len() + 1];
                    nodes[at] = Some(Branch::Fork(key, arms));
                    nodes.extend([None, None]);
                    arms
                }
                Some(Branch::Fork(actual, arms)) if actual == key => arms,
                _ => return None,
            };
            at = arms[usize::from(answer)];
        }
        if nodes[at].replace(Branch::Leaf(ordinal)).is_some() {
            return None;
        }
    }
    nodes.into_iter().collect::<Option<Vec<_>>>().map(Tree)
}

pub(crate) fn branches<K: Copy + Eq>(
    paths: impl IntoIterator<Item = impl IntoIterator<Item = (K, bool)>>,
) -> bool {
    tree(paths).is_some()
}

/// Independent positions are keyed by the whole coordinate, not a field
/// alone. The ordering of the input rows does not establish coverage.
pub(crate) fn product<K: Copy + Ord, const N: usize>(
    keys: [K; N],
    rows: impl IntoIterator<Item = [bool; N]>,
) -> bool {
    complete(
        &keys.map(|k| (k, None)),
        rows.into_iter().map(|r| keys.into_iter().zip(r)),
    )
}

/// Enumerate only enabled observations, false before true. An absent
/// prerequisite disables the dependent test even when it asks for false.
/// `complete` checks arbitrary submitted rows without invoking this search.
#[cfg(test)]
pub(crate) fn propose_enabled<K: Copy + Ord>(
    axes: &[(K, Option<(K, bool)>)],
    limit: usize,
) -> Option<Vec<Vec<(K, bool)>>> {
    let limit = limit.min(MAX_SUBSTITUTION_NODES);
    if limit == 0 || axes.len() > MAX_LOGIC_PARAMETERS {
        return None;
    }
    let mut rows = vec![vec![]];
    let mut keys = BTreeSet::new();
    for &(key, when) in axes {
        if when.is_some_and(|(p, _)| !keys.contains(&p)) || !keys.insert(key) {
            return None;
        }
        let mut next = vec![];
        for mut row in rows {
            if when.is_none_or(|p| row.contains(&p)) {
                if next.len() + 2 > limit {
                    return None;
                }
                let mut negative = row.clone();
                negative.push((key, false));
                next.push(negative);
                row.push((key, true));
            }
            if next.len() >= limit {
                return None;
            }
            next.push(row);
        }
        rows = next;
    }
    Some(rows)
}

/// Candidate enumeration, first coordinate varying fastest. Bound the
/// expansion before allocation. Verification never needs this enumeration.
pub(crate) fn propose<const N: usize>(limit: usize) -> Option<Vec<[bool; N]>> {
    if N > MAX_LOGIC_PARAMETERS || 1usize.checked_shl(N as u32)? > limit.min(MAX_SUBSTITUTION_NODES)
    {
        return None;
    }
    let mut rows = vec![[false; N]];
    for i in 0..N {
        for j in 0..rows.len() {
            let mut next = rows[j];
            next[i] = true;
            rows.push(next);
        }
    }
    Some(rows)
}

/// Bind the actual observations to one and only one private witness. Its
/// evidence index is local to this checked list, not a bit encoding.
pub(crate) fn select<T: Eq>(rows: impl IntoIterator<Item = T>, actual: T) -> Option<usize> {
    let mut matches = rows
        .into_iter()
        .enumerate()
        .filter(|(_, row)| *row == actual);
    let index = matches.next()?.0;
    matches.next().is_none().then_some(index)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn consumed_comparison_tree_preserves_leaf_ordinals_in_every_order() {
        let rows = [
            vec![(3, false)],
            vec![(3, true), (7, false)],
            vec![(3, true), (7, true)],
        ];
        for a in 0..3 {
            for b in 0..3 {
                for c in 0..3 {
                    let order = [a, b, c];
                    let t = tree(order.map(|i| rows[i].iter().copied()));
                    if a == b || b == c || a == c {
                        assert!(t.is_none());
                        continue;
                    }
                    let t = t.unwrap();
                    for (i, r) in order.into_iter().enumerate() {
                        let mut cursor = 0;
                        for &(key, value) in &rows[r] {
                            let Some(Branch::Fork(actual, arms)) = t.at(cursor) else {
                                panic!()
                            };
                            assert_eq!(key, actual);
                            cursor = arms[usize::from(value)];
                        }
                        assert_eq!(t.at(cursor), Some(Branch::Leaf(i)));
                    }
                }
            }
        }
    }

    #[test]
    fn demanded_branches_agree_only_until_the_first_different_answer() {
        let rows = [
            [(0, false), (1, false)],
            [(0, false), (1, true)],
            [(0, true), (2, false)],
            [(0, true), (2, true)],
        ];
        assert!(branches(rows.into_iter().rev()));
        for i in 0..4 {
            let mut mismatch = rows;
            mismatch[i][1].0 = 3;
            assert!(!branches(mismatch));
            let mut missing = rows.to_vec();
            missing.remove(i);
            assert!(!branches(missing));
        }
        let leaf = [(0, true)];
        let a = &rows[0][..];
        let b = &rows[1][..];
        let check = |paths: &[&[(_, bool)]]| branches(paths.iter().map(|p| p.iter().copied()));
        assert!(check(&[a, b, &leaf]));
        assert!(!check(&[a, b, &leaf, &leaf]));
        assert!(!check(&[a, b, &leaf, &rows[3]]));
        assert!(!check(&[a, b, &rows[3], &leaf]));
        assert!(branches([[] as [(u8, bool); 0]]));
        assert!(!branches(Vec::<Vec<(u8, bool)>>::new()));
    }

    #[test]
    fn proposing_conditional_rows_never_expands_an_inactive_false_test() {
        let axes = [
            (0, None),
            (1, Some((0, true))),
            (2, Some((1, false))),
            (3, None),
        ];
        let mut rows = propose_enabled(&axes, 8).unwrap();
        assert_eq!(rows.len(), 8);
        assert_eq!(rows[0], [(0, false), (3, false)]);
        assert!(propose_enabled(&axes, 7).is_none());
        assert!(propose_enabled(&[(0, Some((1, false)))], 2).is_none());
        assert!(propose_enabled(&[(0, None), (0, None)], 4).is_none());
        rows.reverse();
        assert!(complete(&axes, rows));
    }

    #[test]
    fn guarded_cubes_require_exact_domains_not_counts_or_partial_truth_tables() {
        let axes = [
            ('a', None),
            ('b', Some(('a', false))),
            ('c', Some(('b', true))),
        ];
        let rows = [
            vec![('a', true)],
            vec![('b', false), ('a', false)],
            vec![('a', false), ('b', true), ('c', false)],
            vec![('a', false), ('b', true), ('c', true)],
        ];
        assert!(complete(&axes, rows.clone().into_iter().rev()));
        for i in 0..rows.len() {
            let mut bad = rows.to_vec();
            bad.remove(i);
            assert!(!complete(&axes, bad));
            let mut bad = rows.clone();
            bad[i] = bad[(i + 1) % rows.len()].clone();
            assert!(!complete(&axes, bad));
        }
        for extra in ['b', 'c', 'a', 'x'] {
            let mut bad = rows.clone();
            bad[0].push((extra, false));
            assert!(!complete(&axes, bad));
        }
        let mut bad = rows.clone();
        bad[3].pop();
        assert!(!complete(&axes, bad));
        let mut cyclic = axes;
        cyclic[0].1 = Some(('c', true));
        assert!(!complete(&cyclic, rows));
        // A strict chain needs n+1 clauses, not 2^n enumerated assignments.
        let n = MAX_LOGIC_PARAMETERS;
        let chain: Vec<_> = (0..n)
            .map(|i| (i, i.checked_sub(1).map(|p| (p, true))))
            .collect();
        assert!(complete(
            &chain,
            (0..=n).map(|i| (0..=(i.min(n - 1))).map(move |j| (j, j < i)))
        ));
    }

    #[test]
    fn coordinates_are_nominal_and_evidence_order_is_not_a_mask() {
        let keys = [(3, 1), (4, 1), (3, 7)];
        let mut rows = propose::<3>(8).unwrap();
        assert!(propose::<3>(7).is_none());
        assert!(propose::<32>(usize::MAX).is_none());
        rows.rotate_left(3);
        assert!(product(keys, rows.iter().copied()));
        assert_eq!(select(rows.iter().copied(), [true, true, false]), Some(0));
        assert!(!product([keys[0], keys[0], keys[2]], rows.iter().copied()));
        rows[1] = rows[0];
        assert_eq!(select(rows.iter().copied(), rows[0]), None);
        assert_eq!(select(rows.iter().copied(), [false, false, true]), None);
        assert!(!product(keys, rows));
    }
}
