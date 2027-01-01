//! A cut of a separated word A · B · C. A and C are whole, ordered
//! contexts, not a sample of their contents. The two orientations use the
//! same substitution: (A · C) * B <-> A · B · C. No allocation or SSA here.
use super::*;
mod delivery;
pub(crate) use delivery::Delivery;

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

    /// A single original between two nonempty contexts. Check the entire
    /// submitted domain before using its coordinates to build an equation.
    pub(crate) fn interior<T>(self, input: &[T]) -> Option<&T> {
        if self.left == 0
            || self.right == 0
            || self.middle != 1
            || self
                .left
                .checked_add(self.middle)?
                .checked_add(self.right)?
                != input.len()
        {
            return None;
        }
        input.get(self.left)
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

/// First reads of a separated spine. The last exposed operand is opaque
/// until its own successor has actually been observed, even if it is the
/// only operand. This is an order witness, never authority to dereference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Prefix<T> {
    names: Vec<T>,
    closed: bool,
}

impl<T: Copy + Eq> Prefix<T> {
    pub(crate) fn new(root: T) -> Self {
        Self {
            names: vec![root],
            closed: false,
        }
    }

    pub(crate) fn names(&self) -> &[T] {
        &self.names
    }
    pub(crate) fn closed(&self) -> bool {
        self.closed
    }

    // Outer None: unread. Inner None: observed the end.
    pub(crate) fn read(&self, owner: T) -> Option<Option<T>> {
        let i = self.names.iter().position(|&x| x == owner)?;
        let next = self.names.get(i + 1).copied();
        (next.is_some() || self.closed).then_some(next)
    }

    pub(crate) fn record(&mut self, owner: T, next: Option<T>) -> Option<()> {
        if let Some(old) = self.read(owner) {
            return (old == next).then_some(());
        }
        if self.names.last()? != &owner {
            return None;
        }
        match next {
            Some(n) if self.names.contains(&n) => return None,
            Some(n) => self.names.push(n),
            None => self.closed = true,
        }
        Some(())
    }
}

/// Substitution for two successive, nonempty Step applications. The first
/// head stays in the frame; the second owns its entire continuation. This
/// describes the binding only, not a permission to call or to unfold it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Strict<T> {
    pub parent: T,
    pub child: T,
    pub tail: T,
}

/// Exposed coordinates of a strict return, before the caller reattaches
/// its frame. The reservation is a permission edge, not a memory link.
/// Hiding an input name does not identify it with the returned member.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Handoff<T> {
    pub carrier: T,
    pub reserved: T,
    pub hidden: Option<T>,
}

impl<T: Copy + Eq> Strict<T> {
    pub(crate) fn bind(parent: T, next: impl Fn(T) -> Option<T>) -> Option<Self> {
        let child = next(parent)?;
        let tail = next(child)?;
        (parent != child && parent != tail && child != tail).then_some(Self {
            parent,
            child,
            tail,
        })
    }

    /// Re-close a strict application under its untouched prefix. On a
    /// changed result the old tail is existentially hidden, not dropped:
    /// it may contain the returned member. Keep the direct head opaque.
    /// The result name must be fresh *in this view*, not a new allocation.
    pub(crate) fn reclose(self, input: &[T], returned: T) -> Option<&[T]> {
        let (tail, prefix) = input.split_last()?;
        let frame = prefix.strip_suffix(&[self.parent, self.child])?;
        if *tail != self.tail
            || self.parent == self.child
            || prefix.contains(tail)
            || frame.iter().any(|&x| x == self.parent || x == self.child)
        {
            return None;
        }
        if returned == self.child {
            Some(input)
        } else {
            (!input.contains(&returned)).then_some(prefix)
        }
    }

    /// Remove the untouched frame from the reclosed spine. A separate
    /// result wraps that spine; otherwise it is the spine itself. Account
    /// for both input operands, including any name that went out of scope.
    pub(crate) fn handoff(self, returned: T) -> Option<Handoff<T>> {
        let input = [self.parent, self.child, self.tail];
        let kept = self.reclose(&input, returned)?;
        let residual = kept.strip_prefix(&[self.parent])?;
        let separate = (!residual.contains(&returned)).then_some(returned);
        let mut chain = separate.into_iter().chain(residual.iter().copied());
        let carrier = chain.next()?;
        let reserved = chain.next()?;
        if carrier != returned || chain.next().is_some() {
            return None;
        }
        let hidden = match input.strip_prefix(kept)? {
            [] => None,
            [name] => Some(*name),
            _ => return None,
        };
        Some(Handoff {
            carrier,
            reserved,
            hidden,
        })
    }

    pub(crate) fn try_map<U: Copy + Eq>(self, f: impl Fn(T) -> Option<U>) -> Option<Strict<U>> {
        let parent = f(self.parent)?;
        let child = f(self.child)?;
        let tail = f(self.tail)?;
        (parent != child && parent != tail && child != tail).then_some(Strict {
            parent,
            child,
            tail,
        })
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
    fn strict_handoff_excludes_the_frame_and_never_reuses_a_hidden_name() {
        for parent in 0..6 {
            for child in 0..6 {
                for tail in 0..6 {
                    let strict = Strict {
                        parent,
                        child,
                        tail,
                    };
                    for carrier in 0..6 {
                        let expected = if parent == child
                            || child == tail
                            || parent == tail
                            || carrier == parent
                            || carrier == tail
                        {
                            None
                        } else if carrier == child {
                            Some(Handoff {
                                carrier,
                                reserved: tail,
                                hidden: None,
                            })
                        } else {
                            Some(Handoff {
                                carrier,
                                reserved: child,
                                hidden: Some(tail),
                            })
                        };
                        assert_eq!(strict.handoff(carrier), expected);
                    }
                }
            }
        }
    }

    #[test]
    fn observed_prefix_never_conflates_an_unread_successor_with_a_closed_end() {
        let mut p = Prefix::new(0);
        for i in 0..32 {
            assert_eq!(p.read(i), None);
            let old = p.clone();
            for n in 0..=i {
                assert!(p.record(i, Some(n)).is_none());
            }
            assert!(p.record(i + 1, None).is_none());
            assert_eq!(p, old);
            p.record(i, Some(i + 1)).unwrap();
            assert!(p.record(i, None).is_none());
            assert_eq!(p.read(i), Some(Some(i + 1)));
        }
        p.record(32, None).unwrap();
        let closed = p.clone();
        for i in (0..=32).rev() {
            p.record(i, (i < 32).then_some(i + 1)).unwrap();
            assert!(p.record(i, Some(33)).is_none());
        }
        assert_eq!(p, closed);
        assert_eq!(p.names(), (0..=32).collect::<Vec<_>>());
        assert!(p.closed());
    }

    #[test]
    fn returned_edge_recloses_only_the_bound_tail_and_preserves_an_arbitrary_prefix() {
        for len in 3..=32 {
            let input: Vec<usize> = (0..len).collect();
            for head in 0..len {
                let binding = Strict::bind(head, |n| Some(n + 1)).unwrap();
                for result in 0..=len {
                    let expected = match (head == len - 3, result) {
                        (true, i) if i == len - 2 => Some(input.as_slice()),
                        (true, i) if i == len => Some(&input[..len - 1]),
                        _ => None,
                    };
                    assert_eq!(binding.reclose(&input, result), expected);
                }
                let cut = Cut {
                    left: head,
                    middle: 1,
                    right: len - head - 1,
                };
                assert_eq!(
                    cut.interior(&input).copied(),
                    (head != 0 && head < len - 1).then_some(head)
                );
                for bad in [
                    Cut {
                        left: usize::MAX,
                        ..cut
                    },
                    Cut { middle: 2, ..cut },
                    Cut {
                        right: usize::MAX,
                        ..cut
                    },
                ] {
                    assert_eq!(bad.interior(&input), None);
                }
            }
            let bound = Strict::bind(len - 3, |n| Some(n + 1)).unwrap();
            for i in 0..len - 1 {
                let mut wrong = input.clone();
                wrong.swap(i, len - 1);
                assert!(bound.reclose(&wrong, len).is_none());
            }
        }
    }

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
