//! A partial injection on an exposed frontier. A vacant coordinate must be
//! proved by the representation; absence of a raw address is not evidence.
//! Neither the coordinates nor the substitution contain any permission.
mod branch;
pub(crate) use branch::Branch;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Move<K> {
    pub from: K,
    pub to: K,
}

impl<K: Copy + Ord> Move<K> {
    /// Apply a simultaneous renaming to a separating product. Sources are
    /// removed together, so cycles need no intermediate available product.
    pub(crate) fn substitute<T: Copy + Ord>(
        changes: &[Self],
        mut input: BTreeMap<K, T>,
    ) -> Option<BTreeMap<K, T>> {
        if input.values().collect::<BTreeSet<_>>().len() != input.len() {
            return None;
        }
        let mut pending = Vec::new();
        for m in changes {
            pending.push((m.to, input.remove(&m.from)?));
        }
        for (to, original) in pending {
            if input.insert(to, original).is_some() {
                return None;
            }
        }
        Some(input)
    }
}

/// A total observation of a finite domain. Each output position names its
/// input original, or is witnessed empty. The outer Option on recovery is
/// essential: neither missing evidence nor a lost original denotes vacancy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Delivery<const N: usize> {
    sources: [Option<usize>; N],
}

impl<const N: usize> Delivery<N> {
    pub(crate) fn recover<T: Copy + Eq>(
        before: [Option<T>; N],
        after: [Option<T>; N],
    ) -> Option<Self> {
        let mut unspent = before;
        let mut sources = [None; N];
        for (slot, item) in sources.iter_mut().zip(after) {
            if let Some(item) = item {
                let mut candidates = unspent
                    .iter()
                    .enumerate()
                    .filter(|(_, v)| **v == Some(item));
                let (i, _) = candidates.next()?;
                if candidates.next().is_some() {
                    return None;
                }
                unspent[i] = None;
                *slot = Some(i);
            }
        }
        unspent
            .iter()
            .all(Option::is_none)
            .then_some(Self { sources })
    }

    pub(crate) fn substitute(occupied: [bool; N], changes: &[Move<usize>]) -> Option<Self> {
        let before = std::array::from_fn(|i| occupied[i].then_some(i));
        let input = before.iter().flatten().map(|&i| (i, i)).collect();
        let output = Move::substitute(changes, input)?;
        Self::recover(before, std::array::from_fn(|i| output.get(&i).copied()))
    }

    pub(crate) fn destination(self, original: usize) -> Option<usize> {
        self.sources.iter().position(|&s| s == Some(original))
    }

    pub(crate) fn changes(self) -> impl Iterator<Item = Move<usize>> {
        self.sources
            .into_iter()
            .enumerate()
            .filter_map(|(to, source)| {
                let from = source?;
                (from != to).then_some(Move { from, to })
            })
    }
}

/// The support of a change in the directed incidences of a forest. Keys
/// identify whole originals, never their generation or their address bits.
/// Merely refreshing an attachment to the same parent is not a new edge.
pub(crate) fn changed<T: Copy + Ord, F: Ord>(
    before: &BTreeMap<(T, F), T>,
    after: &BTreeMap<(T, F), T>,
) -> BTreeSet<T> {
    let mut out = BTreeSet::new();
    for (a, b) in [(before, after), (after, before)] {
        for (key, &child) in a {
            if b.get(key) != Some(&child) {
                out.extend([key.0, child]);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recovered_slots_preserve_every_original_and_only_proved_vacancies() {
        let a = [Some('x'), None, Some('y'), Some('z')];
        let b = [Some('y'), Some('x'), Some('z'), None];
        let d = Delivery::recover(a, b).unwrap();
        assert_eq!(d.destination(1), None);
        assert_eq!(d.destination(2), Some(0));
        let moves = d.changes().collect::<Vec<_>>();
        assert_eq!(
            Delivery::substitute(a.map(|v| v.is_some()), &moves),
            Some(d)
        );
        for i in 0..4 {
            for j in 0..4 {
                let mut wrong = b;
                wrong[i] = b[j];
                assert_eq!(Delivery::recover(a, wrong).is_some(), i == j);
                assert_eq!(Delivery::recover(wrong, a).is_some(), i == j);
            }
        }
        assert!(Delivery::recover([Some(1); 2], [Some(1); 2]).is_none());
        assert!(Delivery::substitute([true], &[Move { from: 0, to: 1 }]).is_none());
    }

    #[test]
    fn changed_incidences_exclude_unmoved_siblings_and_deep_descendants() {
        let a = BTreeMap::from([
            ((0, 1), 2),
            ((0, 3), 4),
            ((2, 1), 5),
            ((1, 1), 6),
            ((7, 2), 8),
        ]);
        assert!(changed(&a, &a).is_empty());
        let b = Move::substitute(
            &[Move {
                from: (0, 1),
                to: (1, 2),
            }],
            a.clone(),
        )
        .unwrap();
        assert_eq!(changed(&a, &b), [0, 1, 2].into());
        assert_eq!(changed(&b, &a), [0, 1, 2].into());
        let c = Move::substitute(
            &[
                Move {
                    from: (0, 1),
                    to: (0, 3),
                },
                Move {
                    from: (0, 3),
                    to: (0, 1),
                },
            ],
            a.clone(),
        )
        .unwrap();
        assert_eq!(changed(&a, &c), [0, 2, 4].into());
    }

    #[test]
    fn simultaneous_slots_require_unique_originals_and_proved_vacancies() {
        let input = BTreeMap::from([(0, 'a'), (1, 'b'), (3, 'x')]);
        let rename = |from, to| Move { from, to };
        let check = |changes: &[Move<u8>]| Move::substitute(changes, input.clone());
        assert_eq!(
            check(&[rename(0, 1), rename(1, 0)]),
            Some(BTreeMap::from([(0, 'b'), (1, 'a'), (3, 'x')]))
        );
        assert_eq!(
            check(&[rename(1, 2)]),
            Some(BTreeMap::from([(0, 'a'), (2, 'b'), (3, 'x')]))
        );
        for changes in [
            vec![rename(0, 1)],
            vec![rename(2, 4)],
            vec![rename(0, 2), rename(0, 4)],
            vec![rename(0, 2), rename(1, 2)],
        ] {
            assert!(check(&changes).is_none());
        }
        assert!(Move::substitute(&[], BTreeMap::from([(0, 'a'), (1, 'a')])).is_none());
    }
}
