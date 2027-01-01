//! Record a question when it is used. The body, not a table indexed by
//! exit names, fixes the producer, consumer and order of observations.
use super::{Boundary, Case, Node, VirBlockId, VirValueId};
use crate::predicate_logic::delivery::{cover, word::Prefix};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive::extraction) enum Question {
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
        let prefix = self.prefix(false)?;
        if self.selected().is_some() || prefix.closed() || prefix.names().last()? != &node {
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
        // The question is enabled by an exposed interior, not by the
        // mere presence of a computed boolean or a prospective exit tag.
        Boundary::observed_prefix(self)?.application()?;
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
    pub fn links(&self) -> impl Iterator<Item = (Node, bool)> + '_ {
        self.0.iter().filter_map(|&(q, present)| match q {
            Link(n, _) => Some((n, present)),
            _ => None,
        })
    }
    pub fn answers(&self) -> Vec<bool> {
        self.0.iter().map(|&(_, answer)| answer).collect()
    }
    pub fn present(&self, owner: Node) -> Option<bool> {
        self.links().find_map(|(n, v)| (n == owner).then_some(v))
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
    // Only the initial reads instantiate constructors. Advancing always
    // consumes the exposed end, never a particular role or exit number.
    pub fn prefix(&self, inverse: bool) -> Option<Prefix<Node>> {
        let mut prefix = Prefix::new(Node::Root);
        for (owner, present) in self.links() {
            if prefix.closed() || prefix.names().last()? != &owner {
                return None;
            }
            let next = if present {
                Some(Node::fresh(|n| {
                    prefix.names().contains(&n) || (inverse && n == super::ITEM)
                })?)
            } else {
                None
            };
            prefix.record(owner, next)?;
        }
        Some(prefix)
    }

    // Selection policy is separate from declaration instantiation: the
    // inverse reads only the root; selection stops at Base or the first
    // interior. Only a failed comparison enables one strict call.
    pub(super) fn premise(&self, inverse: bool) -> Option<Boundary> {
        let mut input = Boundary::start(inverse);
        let mut events = self.0.iter();
        loop {
            let &(Link(owner, _), present) = events.next()? else {
                return None;
            };
            input.reveal(owner, present)?;
            if inverse || !present {
                break;
            }
            if input.application().is_some() {
                let &(Decision { .. }, selected) = events.next()? else {
                    return None;
                };
                if !selected && !matches!(events.next()?, (Descent(_), _)) {
                    return None;
                }
                break;
            }
        }
        events.next().is_none().then_some(input)
    }

    pub fn case(&self) -> Option<Case> {
        self.premise(false)?;
        Some(Case::classify(
            self.present(Node::Root)?,
            self.selected() == Some(true),
            self.child_result(),
        ))
    }

    pub fn suffix(&self) -> Option<bool> {
        self.premise(true)?;
        self.present(Node::Root)
    }
    #[cfg(test)]
    pub fn corrupt(&mut self, fault: usize) {
        for (q, _) in &mut self.0 {
            let bad = VirValueId::new(u32::MAX);
            match (q, fault) {
                (Link(Node::Root, id), 0)
                | (Link(super::ITEM, id), 1)
                | (Decision { source: id, .. }, 2)
                | (Decision { condition: id, .. }, 3)
                | (Descent(id), 5) => *id = bad,
                (Decision { block, .. }, 4) => *block = VirBlockId::new(u32::MAX),
                _ => (),
            }
        }
    }

    pub fn tree<'a>(rows: impl IntoIterator<Item = &'a Self>) -> Option<cover::Tree<Question>> {
        cover::tree(rows.into_iter().map(|r| r.0.iter().copied()))
    }

    pub fn covers<'a>(rows: impl IntoIterator<Item = &'a Self>) -> bool {
        cover::branches(rows.into_iter().map(|r| r.0.iter().copied()))
    }
}

impl Case {
    #[cfg(test)]
    pub(in crate::verifier::resource::inductive::extraction) fn propose() -> Vec<Self> {
        Self::LABELS.to_vec()
    }

    // Historical label inventory, only a differential oracle.
    #[cfg(test)]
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

    #[cfg(test)]
    const LABELS: [Self; 5] = [
        Self::Singleton,
        Self::LastChild,
        Self::Here,
        Self::ThereMiss,
        Self::ThereHit,
    ];

    // Historical projection for differential tests only. No production
    // constructor or comparison answer can be obtained from a label.
    #[cfg(test)]
    pub(in crate::verifier) fn has_child(self) -> bool {
        self != Self::Singleton
    }
    #[cfg(test)]
    pub(super) fn has_suffix(self) -> bool {
        self.has_child() && self != Self::LastChild
    }
    #[cfg(test)]
    pub(in crate::verifier::resource::inductive::extraction) fn take_here(self) -> Option<bool> {
        self.has_suffix().then_some(self == Self::Here)
    }
    #[cfg(test)]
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

    // Encode independently recovered facts. This projection is total: it
    // cannot establish enabledness, a completed route, or coverage.
    pub(in crate::verifier::resource::inductive::extraction) fn classify(
        child: bool,
        local: bool,
        descent: Option<bool>,
    ) -> Self {
        if let Some(hit) = descent {
            if hit { Self::ThereHit } else { Self::ThereMiss }
        } else if local {
            Self::Here
        } else if child {
            Self::LastChild
        } else {
            Self::Singleton
        }
    }

    #[cfg(test)]
    pub(in crate::verifier) fn at(length: usize, selected: Option<usize>) -> Option<Self> {
        if length == 0 || selected.is_some_and(|i| i == 0 || i >= length - 1) {
            return None;
        }
        let local = selected == Some(1);
        Some(Self::classify(
            length > 1,
            local,
            (length > 2 && !local).then_some(selected.is_some()),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn constructor_domain_requires_each_enabled_fork_exactly_once_and_in_order() {
        use super::super::{ANSWER as Selected, ITEM as Child, Node::Root, SUFFIX as Rest};
        let id = VirValueId::new(0);
        let alphabet = [
            Link(Root, id),
            Link(Child, id),
            Link(Rest, id),
            Link(Selected, id),
            Decision {
                source: id,
                block: VirBlockId::new(0),
                condition: id,
            },
            Descent(id),
        ];
        let mut accepted = [0, 0];
        // Independent syntax oracle: every word over six kinds of question
        // and both answers, through the longest admitted constructor path.
        for len in 0..=4 {
            for mut value in 0..12usize.pow(len) {
                let symbols: Vec<_> = (0..len)
                    .map(|_| {
                        let n = value % 12;
                        value /= 12;
                        n
                    })
                    .collect();
                let row = Questions(
                    symbols
                        .iter()
                        .map(|&n| (alphabet[n / 2], n % 2 == 1))
                        .collect(),
                );
                let take = match symbols.as_slice() {
                    [0] => Some(Case::Singleton),
                    [1, 2] => Some(Case::LastChild),
                    [1, 3, 9] => Some(Case::Here),
                    [1, 3, 8, 10] => Some(Case::ThereMiss),
                    [1, 3, 8, 11] => Some(Case::ThereHit),
                    _ => None,
                };
                let insert = match symbols.as_slice() {
                    [0] => Some(false),
                    [1] => Some(true),
                    _ => None,
                };
                assert_eq!(row.case(), take, "{row:?}");
                assert_eq!(row.suffix(), insert, "{row:?}");
                accepted[0] += usize::from(take.is_some());
                accepted[1] += usize::from(insert.is_some());
            }
        }
        assert_eq!(accepted, [5, 2]);
    }

    #[test]
    fn constructor_domain_rejects_an_extra_full_fork_even_when_the_tree_is_complete() {
        let id = VirValueId::new(1);
        let root = Link(Node::Root, id);
        let child = Link(super::super::ITEM, id);
        let choose = Decision {
            source: id,
            block: VirBlockId::new(2),
            condition: id,
        };
        let descend = Descent(id);
        let mut rows = vec![
            Questions(vec![(root, false)]),
            Questions(vec![(root, true), (child, false)]),
            Questions(vec![(root, true), (child, true), (choose, true)]),
        ];
        for answer in [false, true] {
            rows.push(Questions(vec![
                (root, true),
                (child, true),
                (choose, false),
                (descend, answer),
            ]));
        }
        assert!(Questions::covers(&rows));
        assert!(rows.iter().all(|row| row.premise(false).is_some()));
        for i in 0..rows.len() {
            for extra in [root, child, choose, descend] {
                let mut extended = rows.clone();
                let mut sibling = extended[i].clone();
                extended[i].0.push((extra, false));
                sibling.0.push((extra, true));
                assert!(sibling.premise(false).is_none() && extended[i].premise(false).is_none());
                extended.push(sibling);
                assert!(Questions::covers(&extended));
            }
        }
    }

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
