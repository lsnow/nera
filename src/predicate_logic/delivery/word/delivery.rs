//! A rooted word and an optional separated factor, on both sides of a
//! substitution. A flat permutation alone loses the product boundary: moving
//! the last factor out of the word can even leave that permutation unchanged.
//! Widths count originals, not constructors, SSA positions or permissions.
use super::{Cut, Equation};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Delivery {
    input: usize,
    output: usize,
    gap: Option<Cut>,
}

impl Delivery {
    pub(crate) fn identity(width: usize) -> Option<Self> {
        (width != 0).then_some(Self {
            input: width,
            output: width,
            gap: None,
        })
    }

    pub(crate) fn join(width: usize, gap: Cut) -> Option<Self> {
        if gap.left == 0 || gap.middle == 0 || gap.left.checked_add(gap.right)? != width {
            return None;
        }
        Some(Self {
            input: width,
            output: width.checked_add(gap.middle)?,
            gap: Some(gap),
        })
    }

    pub(crate) fn inverse(self) -> Self {
        Self {
            input: self.output,
            output: self.input,
            ..self
        }
    }

    /// Extend the terminal separation under the caller's untouched prefix.
    /// An opaque last operand stands for a nonempty suffix, never for Base.
    pub(crate) fn under(width: usize, prefix: usize, local: Cut) -> Option<Self> {
        let left = prefix.checked_add(local.left)?;
        let residual = width.checked_sub(local.middle)?;
        let right = residual.checked_sub(left)?;
        if local.left == 0 || right < local.right || (local.right == 0) != (right == 0) {
            return None;
        }
        Some(
            Self::join(
                residual,
                Cut {
                    left,
                    right,
                    ..local
                },
            )?
            .inverse(),
        )
    }

    /// Reconstruct both grouping and order, independently of the submitted
    /// equation. Separation of the physical originals is checked separately.
    pub(crate) fn recover<T: Eq>(
        before: &[T],
        extra: &[T],
        after: &[T],
        apart: &[T],
    ) -> Option<Self> {
        match (extra.is_empty(), apart.is_empty()) {
            (true, true) if before == after => Self::identity(before.len()),
            (true, false) => {
                Some(Self::join(after.len(), Cut::recover(after, apart, before)?)?.inverse())
            }
            (false, true) => Self::join(before.len(), Cut::recover(before, extra, after)?),
            _ => None,
        }
    }

    pub(crate) fn edited(self) -> bool {
        self.gap.is_some()
    }

    pub(crate) fn equation(self, width: usize, extra: usize) -> Option<Equation> {
        if self.input != width || self.output.saturating_sub(self.input) != extra {
            return None;
        }
        match self.gap {
            Some(cut) if self.input > self.output => Some(cut.split()),
            Some(cut) => Some(cut.join()),
            None => Some(Equation {
                sources: (0..width).map(|j| (0, j)).collect(),
            }),
        }
    }

    /// Adapter for an envelope with at most one independent original. The
    /// carrier is the head of that factor if present, otherwise the root.
    /// Return its source position, not an allocation or an authority.
    pub(crate) fn envelope(self, width: usize) -> Option<Option<usize>> {
        if width != self.input || self.output > width {
            return None;
        }
        match self.gap {
            None => Some(None),
            Some(cut) if cut.middle == 1 && cut.right != 0 => Some(Some(cut.left)),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rooted_delivery_preserves_both_contexts_and_the_product_boundary() {
        for n in 1..=12 {
            let whole: Vec<_> = (0..n).collect();
            let identity = Delivery::identity(n).unwrap();
            assert_eq!(Delivery::recover(&whole, &[], &whole, &[]), Some(identity));
            assert_eq!(identity.envelope(n), Some(None));
            for left in 1..n {
                for end in left + 1..=n {
                    let mid = &whole[left..end];
                    let spine = [&whole[..left], &whole[end..]].concat();
                    let split = Delivery::recover(&whole, &[], &spine, mid).unwrap();
                    let join = split.inverse();
                    assert_eq!(Delivery::recover(&spine, mid, &whole, &[]), Some(join));
                    assert_eq!(join.inverse(), split);
                    assert_ne!(identity, split);
                    assert_eq!(
                        split.envelope(n),
                        (mid.len() == 1 && end < n).then_some(Some(left))
                    );
                    assert_eq!(join.envelope(spine.len()), None);
                    assert!(join.equation(spine.len(), 0).is_none());
                    let eq = split.equation(n, 0).unwrap();
                    assert_eq!(
                        eq.instantiate(&[&whole]).unwrap(),
                        [spine.as_slice(), mid].concat()
                    );
                    assert_eq!(
                        join.equation(spine.len(), mid.len())
                            .unwrap()
                            .instantiate(&[&spine, mid])
                            .unwrap(),
                        whole
                    );
                    for prefix in 0..left {
                        let local = Cut {
                            left: left - prefix,
                            middle: mid.len(),
                            right: usize::from(end < n),
                        };
                        assert_eq!(Delivery::under(n, prefix, local), Some(split));
                        assert!(
                            Delivery::under(
                                n,
                                prefix,
                                Cut {
                                    right: 1 - local.right,
                                    ..local
                                }
                            )
                            .is_none()
                        );
                        assert!(Delivery::under(n, usize::MAX, local).is_none());
                    }
                    for i in 1..n {
                        let mut wrong = whole.clone();
                        wrong.swap(0, i);
                        assert!(Delivery::recover(&wrong, &[], &spine, mid).is_none());
                        assert!(Delivery::recover(&spine, mid, &wrong, &[]).is_none());
                    }
                }
            }
        }
    }
}
