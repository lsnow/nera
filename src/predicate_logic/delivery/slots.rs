//! A partial injection on an exposed frontier. A vacant coordinate must be
//! proved by the representation; absence of a raw address is not evidence.
//! Neither the coordinates nor the substitution contain any permission.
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

/// For a conditional fill the vacant slot and the original are both
/// premises. Otherwise the complete product, including Base, is framed.
#[cfg(test)]
pub(crate) fn fill<T: Copy>([source, target]: [Option<T>; 2]) -> Option<T> {
    if target.is_none() { source } else { None }
}

#[cfg(test)]
mod tests {
    use super::*;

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
