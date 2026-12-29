//! Guard dependencies for one exposed segment step. The selector is only
//! defined for an interior member. Skip denotes a descent, not a numeric
//! inequality. The checked comparison supplies the decision at each step.
use super::Case;
use crate::predicate_logic::delivery::cover;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Test {
    Child,
    Suffix,
    Skip,
    ReturnedMember,
}
use Test::*;

type Facts = &'static [(Test, bool)];

impl Case {
    // Diagnostic names are not coverage. Each one must supply a legal
    // clause, and the complete family has to prove disjoint totality.
    fn facts(self) -> Facts {
        match self {
            Self::Singleton => &[(Child, false)],
            Self::LastChild => &[(Child, true), (Suffix, false)],
            Self::Here => &[(Child, true), (Suffix, true), (Skip, false)],
            Self::ThereMiss => &[
                (Child, true),
                (Suffix, true),
                (Skip, true),
                (ReturnedMember, false),
            ],
            Self::ThereHit => &[
                (Child, true),
                (Suffix, true),
                (Skip, true),
                (ReturnedMember, true),
            ],
        }
    }

    const AXES: [(Test, Option<(Test, bool)>); 4] = [
        (Child, None),
        (Suffix, Some((Child, true))),
        (Skip, Some((Suffix, true))),
        (ReturnedMember, Some((Skip, true))),
    ];

    pub(in crate::verifier::resource::inductive::extraction) fn propose() -> Option<Vec<Self>> {
        cover::propose_enabled(&Self::AXES, crate::predicate_logic::MAX_SUBSTITUTION_NODES)?
            .into_iter()
            .map(|row| Self::decode(&row))
            .collect()
    }

    fn decode(facts: &[(Test, bool)]) -> Option<Self> {
        let i = cover::select(Self::LABELS.map(Self::facts), facts)?;
        Some(Self::LABELS[i])
    }

    pub(in crate::verifier) fn covers(cases: impl IntoIterator<Item = Self>) -> bool {
        cover::complete(
            &Self::AXES,
            cases.into_iter().map(|c| c.facts().iter().copied()),
        )
    }

    // A dictionary for the public diagnostic names, not route order.
    const LABELS: [Self; 5] = [
        Self::Singleton,
        Self::LastChild,
        Self::Here,
        Self::ThereMiss,
        Self::ThereHit,
    ];

    fn fact(self, key: Test) -> Option<bool> {
        self.facts()
            .iter()
            .find_map(|&(k, v)| (k == key).then_some(v))
    }

    pub(in crate::verifier) fn has_child(self) -> bool {
        self.fact(Child) == Some(true)
    }
    pub(super) fn has_suffix(self) -> bool {
        self.fact(Suffix) == Some(true)
    }
    pub(in crate::verifier::resource::inductive::extraction) fn enabled(
        self,
        child: bool,
        suffix: bool,
    ) -> bool {
        self.fact(Child) == Some(child) && self.fact(Suffix) == child.then_some(suffix)
    }
    pub(in crate::verifier::resource::inductive::extraction) fn take_here(self) -> Option<bool> {
        self.fact(Skip).map(|skip| !skip)
    }
    pub(in crate::verifier) fn child_result(self) -> Option<bool> {
        self.fact(ReturnedMember)
    }
    #[cfg(test)]
    fn detached(self) -> bool {
        self.take_here() == Some(true) || self.child_result() == Some(true)
    }

    // The recursive argument has a proved nonempty successor. Keep every
    // eligible child witness, even if several return the same owner.
    #[cfg(test)]
    fn child_evidence(self, exits: &[(Self, crate::VirBlockId)]) -> Option<Vec<usize>> {
        let hit = self.child_result()?;
        let evidence: Vec<_> = exits
            .iter()
            .enumerate()
            .filter_map(|(i, (c, _))| (c.has_child() && c.detached() == hit).then_some(i))
            .collect();
        (!evidence.is_empty()).then_some(evidence)
    }

    pub(in crate::verifier) fn at(length: usize, selected: Option<usize>) -> Option<Self> {
        if length == 0 || selected.is_some_and(|i| i == 0 || i >= length - 1) {
            return None;
        }
        let mut facts = vec![(Child, length > 1)];
        if length > 1 {
            facts.push((Suffix, length > 2));
        }
        if length > 2 {
            let skip = selected != Some(1);
            facts.push((Skip, skip));
            if skip {
                facts.push((ReturnedMember, selected.is_some()));
            }
        }
        Self::decode(&facts)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn strict_child_cases_pay_for_each_parent_outcome_once() {
        use Case::*;
        let cases = Case::propose().unwrap();
        assert_eq!(cases, [Singleton, LastChild, Here, ThereMiss, ThereHit]);
        let mut cases: [Case; 5] = cases.try_into().unwrap();
        cases.rotate_right(1);
        assert!(Case::covers(cases));
        for i in 0..cases.len() {
            let mut wrong = cases;
            wrong[i] = wrong[(i + 1) % wrong.len()];
            assert!(!Case::covers(wrong));
        }
        let exits = cases.map(|c| (c, crate::VirBlockId::new(3)));
        assert_eq!(ThereHit.child_evidence(&exits), Some(vec![0, 3]));
        assert_eq!(ThereMiss.child_evidence(&exits), Some(vec![2, 4]));
        assert_eq!(Here.child_evidence(&exits), None);
        for n in 1..64 {
            assert_eq!(
                Case::at(n, None),
                Some(match n {
                    1 => Singleton,
                    2 => LastChild,
                    _ => ThereMiss,
                })
            );
            for i in 0..=n {
                assert_eq!(
                    Case::at(n, Some(i)),
                    if i == 0 || i >= n - 1 {
                        None
                    } else if i == 1 {
                        Some(Here)
                    } else {
                        Some(ThereHit)
                    }
                );
            }
        }
        assert!(Case::at(0, None).is_none());
    }
}
