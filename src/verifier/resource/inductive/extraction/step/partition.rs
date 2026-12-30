//! Record a question when it is used. The body, not a table indexed by
//! exit names, fixes the producer, consumer and order of observations.
use super::{Case, Node, VirBlockId, VirValueId};
use crate::predicate_logic::delivery::cover;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Question {
    Link(Node, VirValueId),
    Decision {
        source: VirValueId,
        block: VirBlockId,
        condition: VirValueId,
    },
    Descent(VirValueId),
}
use Question::*;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) struct Questions(Vec<(Question, bool)>);

impl Questions {
    pub fn link(&mut self, node: Node, source: VirValueId, present: bool) -> Option<()> {
        if let Some(old) = self.present(node) {
            return (present == old).then_some(());
        }
        if node != Node::Root && !(node == Node::Child && self.present(Node::Root) == Some(true)) {
            return None;
        }
        self.0.push((Link(node, source), present));
        Some(())
    }
    pub fn decide(
        &mut self,
        source: VirValueId,
        block: VirBlockId,
        condition: VirValueId,
        answer: bool,
    ) -> Option<()> {
        if let Some(old) = self.selected() {
            return (answer == old).then_some(());
        }
        if self.present(Node::Child) != Some(true) {
            return None;
        }
        self.0.push((
            Decision {
                source,
                block,
                condition,
            },
            answer,
        ));
        Some(())
    }
    pub fn descend(&mut self, source: VirValueId, detached: bool) -> Option<()> {
        if self.selected() != Some(false) || self.child_result().is_some() {
            return None;
        }
        self.0.push((Descent(source), detached));
        Some(())
    }
    pub fn present(&self, owner: Node) -> Option<bool> {
        self.0
            .iter()
            .find_map(|&(q, v)| matches!(q, Link(n,_) if n==owner).then_some(v))
    }
    pub fn selected(&self) -> Option<bool> {
        self.0
            .iter()
            .find_map(|&(q, v)| matches!(q, Decision { .. }).then_some(v))
    }
    pub fn child_result(&self) -> Option<bool> {
        self.0
            .iter()
            .find_map(|&(q, v)| matches!(q, Descent(_)).then_some(v))
    }
    pub fn case(&self) -> Option<Case> {
        let choice = self.selected();
        let child = self.child_result();
        if (choice == Some(false)) != child.is_some() {
            return None;
        }
        Case::observed(
            self.present(Node::Root)?,
            self.present(Node::Child),
            choice == Some(true),
            child,
        )
    }
    #[cfg(test)]
    pub fn corrupt(&mut self, fault: usize) {
        for (q, _) in &mut self.0 {
            let bad = VirValueId::new(u32::MAX);
            match (q, fault) {
                (Link(Node::Root, id), 0)
                | (Link(Node::Child, id), 1)
                | (Decision { source: id, .. }, 2)
                | (Decision { condition: id, .. }, 3)
                | (Descent(id), 5) => *id = bad,
                (Decision { block, .. }, 4) => *block = VirBlockId::new(u32::MAX),
                _ => (),
            }
        }
    }

    pub fn covers<'a>(rows: impl IntoIterator<Item = &'a Self>) -> bool {
        cover::branches(rows.into_iter().map(|r| r.0.iter().copied()))
    }
}

impl Case {
    pub(in crate::verifier::resource::inductive::extraction) fn propose() -> Vec<Self> {
        Self::LABELS.to_vec()
    }

    // Only label integrity. The executed questions must separately prove
    // coverage, both in the symbolic walk and in the physical replay.
    pub(in crate::verifier) fn covers(cases: impl IntoIterator<Item = Self>) -> bool {
        let mut unused = Self::LABELS.to_vec();
        for c in cases {
            let Some(i) = unused.iter().position(|&k| k == c) else {
                return false;
            };
            unused.swap_remove(i);
        }
        unused.is_empty()
    }

    // A dictionary for the public diagnostic names, not route order.
    const LABELS: [Self; 5] = [
        Self::Singleton,
        Self::LastChild,
        Self::Here,
        Self::ThereMiss,
        Self::ThereHit,
    ];

    // Candidate inputs to symbolic execution, not evidence for the plan.
    pub(in crate::verifier) fn has_child(self) -> bool {
        self != Self::Singleton
    }
    pub(super) fn has_suffix(self) -> bool {
        self.has_child() && self != Self::LastChild
    }
    pub(in crate::verifier::resource::inductive::extraction) fn take_here(self) -> Option<bool> {
        self.has_suffix().then_some(self == Self::Here)
    }
    pub(super) fn child_result(self) -> Option<bool> {
        (self.take_here() == Some(false)).then_some(self == Self::ThereHit)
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

    // Encode independently recovered facts. Missing is not false.
    pub(in crate::verifier::resource::inductive::extraction) fn observed(
        child: bool,
        suffix: Option<bool>,
        local: bool,
        descent: Option<bool>,
    ) -> Option<Self> {
        match (child, suffix, local, descent) {
            (false, None, false, None) => Some(Self::Singleton),
            (true, Some(false), false, None) => Some(Self::LastChild),
            (true, Some(true), true, None) => Some(Self::Here),
            (true, Some(true), false, Some(hit)) => {
                Some(if hit { Self::ThereHit } else { Self::ThereMiss })
            }
            _ => None,
        }
    }

    pub(in crate::verifier) fn at(length: usize, selected: Option<usize>) -> Option<Self> {
        if length == 0 || selected.is_some_and(|i| i == 0 || i >= length - 1) {
            return None;
        }
        let local = selected == Some(1);
        Self::observed(
            length > 1,
            (length > 1).then_some(length > 2),
            local,
            (length > 2 && !local).then_some(selected.is_some()),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn strict_child_cases_pay_for_each_parent_outcome_once() {
        use Case::*;
        let cases = Case::propose();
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
