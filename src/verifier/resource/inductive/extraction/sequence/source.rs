//! Input substitution for the optional word theorem. No route index, exit
//! label, post-state link, or parent result is an input to this derivation.
use super::*;
use crate::predicate_logic::delivery::word::{Prefix, Strict};

#[derive(Debug, PartialEq, Eq)]
pub(super) struct Source {
    pub input: Vec<Atom>,
    pub separate: Option<Atom>,
    pub detached: Option<Atom>,
    names: BTreeMap<Node, Atom>,
}

impl Source {
    pub fn derive(
        prefix: &Prefix<Node>,
        separate: Option<Node>,
        decision: Option<bool>,
        child_result: Option<Node>,
    ) -> Option<Self> {
        let nodes = prefix.names();
        let root = *nodes.first()?;
        let successor = prefix.read(root)?;
        let mut names = BTreeMap::from([(root, Atom::Head)]);
        let mut input = vec![Atom::Head];
        let mut detached = None;
        if let Some(item) = separate {
            if decision.is_some()
                || child_result.is_some()
                || nodes.contains(&item)
                || successor.is_some_and(|n| prefix.read(n).is_some())
            {
                return None;
            }
            names.insert(item, Atom::Item);
        } else if prefix.closed() {
            // No eligible internal operand: a terminal may have been
            // compared, but the branch must not have consumed the result.
            if decision.is_some()
                || child_result.is_some()
                || successor.is_some_and(|n| prefix.read(n) != Some(None))
            {
                return None;
            }
        } else {
            let binding = Strict::bind(root, |n| prefix.read(n)?)?;
            if prefix.read(binding.tail).is_some() {
                return None;
            }
            let member = if decision? {
                if child_result.is_some() {
                    return None;
                }
                Some(binding.child)
            } else {
                let result = child_result?;
                binding.reclose(nodes, result)?;
                (result != binding.child).then_some(result)
            };
            if let Some(item) = member {
                names.insert(item, Atom::Item);
                detached = Some(Atom::Item);
            }
        }
        for &node in nodes.iter().skip(1) {
            if prefix.read(node).is_none() {
                // A successful strict IH refines the old opaque suffix as
                // skipped context ++ returned original ++ nonempty rest.
                // The old tail name cannot denote the new rest.
                if child_result.is_some() && detached.is_some() {
                    input.extend([Atom::Prefix, Atom::Item, Atom::Suffix]);
                    continue;
                }
                names.insert(node, Atom::Suffix);
            }
            input.push(*names.entry(node).or_insert(Atom::Next));
        }
        Some(Self {
            input,
            separate: separate.map(|_| Atom::Item),
            detached,
            names,
        })
    }

    pub fn atom(&self, node: Node) -> Option<Atom> {
        self.names.get(&node).copied()
    }

    // Substitute directly into the original word. The independent Seq
    // model below checks the same claim by replacing a context's hole.
    pub fn expand(&self, spec: &SequenceSpec) -> Result<(Vec<Atom>, Option<Atom>), SequenceError> {
        use SequenceError::Unsupported;
        let (parts, detached) = match spec {
            SequenceSpec::Insert { output } if self.separate.is_some() => (output, None),
            SequenceSpec::Extract { hit, detached, .. } if self.detached.is_some() => {
                let item = match detached {
                    Part::Member => Atom::Item,
                    Part::Root => Atom::Head,
                    _ => return Err(Unsupported),
                };
                (hit, Some(item))
            }
            SequenceSpec::Extract { miss, .. } if self.separate.is_none() => (miss, None),
            _ => return Err(Unsupported),
        };
        let (head, tail) = self.input.split_first().ok_or(SequenceError::Unchecked)?;
        let (skipped, rest) = if let Some(item) = self.detached {
            let at = tail
                .iter()
                .position(|&x| x == item)
                .ok_or(SequenceError::Unchecked)?;
            (&tail[..at], &tail[at + 1..])
        } else {
            (&[][..], tail)
        };
        let mut remaining = vec![];
        for part in parts {
            match part {
                Part::Root => remaining.push(*head),
                Part::Member => remaining.push(self.separate.or(self.detached).ok_or(Unsupported)?),
                Part::Skipped if self.detached.is_some() => remaining.extend_from_slice(skipped),
                Part::Tail => remaining.extend_from_slice(rest),
                _ => return Err(Unsupported),
            }
        }
        Ok((remaining, detached))
    }
}
