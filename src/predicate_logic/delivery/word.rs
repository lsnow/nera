//! A cut of a separated word A · B · C. A and C are whole, ordered
//! contexts, not a sample of their contents. The two orientations use the
//! same substitution: (A · C) * B <-> A · B · C. No allocation or SSA here.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Cut {
    pub left: usize,
    pub middle: usize,
    pub right: usize,
}

impl Cut {
    /// Recover the unique gap of a nonempty separated middle. Compare both
    /// contexts in order. This neither proves separation nor supplies owners.
    pub(crate) fn recover<T: Eq>(spine: &[T], middle: &[T], joined: &[T]) -> Option<Self> {
        let anchor = middle.first()?;
        if spine.len().checked_add(middle.len())? != joined.len() || spine.contains(anchor) {
            return None;
        }
        let left = joined.iter().position(|x| x == anchor)?;
        let right = spine.len().checked_sub(left)?;
        let (prefix, tail) = joined.split_at(left);
        let rest = tail.strip_prefix(middle)?;
        (prefix == &spine[..left] && rest == &spine[left..]).then_some(Self {
            left,
            middle: middle.len(),
            right,
        })
    }

    /// Positions of the old leaves in the joint product (A · C) * B.
    pub(crate) fn split(self) -> Equation {
        let Self {
            left,
            middle,
            right,
        } = self;
        let sources = (0..left)
            .chain(left + middle..left + middle + right)
            .chain(left..left + middle)
            .map(|i| (0, i))
            .collect();
        Equation { sources }
    }

    pub(crate) fn join(self) -> Equation {
        let Self {
            left,
            middle,
            right,
        } = self;
        let sources = (0..left)
            .map(|i| (0, i))
            .chain((0..middle).map(|i| (1, i)))
            .chain((left..left + right).map(|i| (0, i)))
            .collect();
        Equation { sources }
    }
}

/// Number of dependent constructors to renew, counting the trailing Base
/// as a constructor but not an original. A common last owner preserves Base.
/// Each additional equal predecessor preserves one more Step. The outermost
/// common Step also survives iff its incoming boundary is unchanged (the
/// whole word matches). Inputs are separated words with the same outer ends.
pub(crate) fn renewed_prefix<T: Eq>(before: &[T], after: &[T]) -> usize {
    let common = before
        .iter()
        .rev()
        .zip(after.iter().rev())
        .take_while(|(a, b)| a == b)
        .count();
    if common == before.len() && common == after.len() {
        0
    } else {
        after.len() - common + 1
    }
}

/// Exposed cells of a word of whole components, in the representation's
/// own coordinates. Unknown predecessor and unopened successor are omitted,
/// not equated to null. A detached component has two *known* empty ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Side {
    Previous,
    Next,
}

pub(crate) type Cells<T> = std::collections::BTreeMap<(T, Side), Option<T>>;

pub(crate) fn expose<T: Copy + Ord>(
    cells: &mut Cells<T>,
    word: &[T],
    open_left: bool,
    open_right: bool,
) -> Option<()> {
    let (&first, &last) = (word.first()?, word.last()?);
    let mut put = |key, value| cells.insert(key, value).is_none().then_some(());
    if !open_left {
        put((first, Side::Previous), None)?;
    }
    for pair in word.windows(2) {
        put((pair[0], Side::Next), Some(pair[1]))?;
        put((pair[1], Side::Previous), Some(pair[0]))?;
    }
    if !open_right {
        put((last, Side::Next), None)?;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn renewal_follows_tail_and_predecessor_not_the_number_of_edited_leaves() {
        // Compare with a local dependency recurrence on every pair of
        // separated words over four distinct labels, including empty words.
        fn words(prefix: &mut Vec<u8>, all: &mut Vec<Vec<u8>>) {
            all.push(prefix.clone());
            for i in 0..4 {
                if !prefix.contains(&i) {
                    prefix.push(i);
                    words(prefix, all);
                    prefix.pop();
                }
            }
        }
        let mut all = vec![];
        words(&mut vec![], &mut all);
        assert_eq!(all.len(), 65);
        for a in &all {
            for b in &all {
                let n = renewed_prefix(a, b);
                let mut changed = a.last() != b.last();
                assert_eq!(n > b.len(), changed);
                for (i, x) in b.iter().enumerate().rev() {
                    changed |= a.iter().position(|y| x == y).is_none_or(|j| {
                        a.get(j + 1) != b.get(i + 1)
                            || j.checked_sub(1).map(|p| a[p]) != i.checked_sub(1).map(|p| b[p])
                    });
                    assert_eq!(i < n, changed, "{a:?} -> {b:?} at {i}");
                }
            }
        }
    }

    #[test]
    fn recovered_cuts_require_the_entire_middle_and_both_ordered_contexts() {
        for n in 0..=32 {
            let spine: Vec<_> = (0..n).collect();
            for left in 0..=n {
                for middle in 1..=3 {
                    let extra: Vec<_> = (n..n + middle).collect();
                    let mut joined = spine.clone();
                    joined.splice(left..left, extra.iter().copied());
                    let cut = Cut {
                        left,
                        middle,
                        right: n - left,
                    };
                    assert_eq!(Cut::recover(&spine, &extra, &joined), Some(cut));
                    for i in 1..joined.len() {
                        joined.swap(i - 1, i);
                        let recovered = Cut::recover(&spine, &extra, &joined);
                        if middle == 1 && (i == left || i - 1 == left) {
                            assert_ne!(recovered.unwrap(), cut);
                        } else {
                            assert_eq!(recovered, None);
                        }
                        joined.swap(i - 1, i);
                    }
                }
            }
        }
        assert_eq!(Cut::recover(&[0], &[], &[0]), None);
        assert_eq!(Cut::recover(&[0], &[0], &[0, 0]), None);
    }

    #[test]
    fn cuts_preserve_both_contexts_and_spend_each_original_once() {
        let cut = Cut {
            left: 2,
            middle: 2,
            right: 2,
        };
        let b = &mut LogicBudget::default();
        let input = [1, 2, 3, 4, 5, 6];
        cut.split()
            .check(&[&input], &[1, 2, 5, 6, 3, 4], b)
            .unwrap();
        cut.join()
            .check(&[&[1, 2, 5, 6], &[3, 4]], &input, b)
            .unwrap();
        for bad in [[1, 2, 6, 5, 3, 4], [1, 2, 5, 6, 4, 3], [1, 2, 5, 6, 3, 3]] {
            assert!(cut.split().check(&[&input], &bad, b).is_none());
        }
        assert!(
            cut.join()
                .check(&[&[1, 2, 5, 6], &[3, 5]], &input, b)
                .is_none()
        );
        let mut cells = Cells::new();
        expose(&mut cells, &input, true, true).unwrap();
        assert!(!cells.contains_key(&(1, Side::Previous)));
        assert!(!cells.contains_key(&(6, Side::Next)));
        assert_eq!(cells[&(6, Side::Previous)], Some(5));
        assert!(expose(&mut cells, &[6], false, false).is_none());
    }
}
