//! Interpret an already audited word. Positions here index its originals;
//! neither a successful comparison nor a leaf number supplies an owner.
use super::*;

// Top down: bind each formal link when that question is reached. In
// particular the name used by a Decision must still denote an interior.
pub(super) struct Input {
    pub(super) boundary: step::Boundary,
    next: Option<Node>,
    start: usize,
    position: usize,
    length: usize,
}

impl Input {
    pub(super) fn new(start: usize, length: usize) -> Self {
        Self {
            boundary: step::Boundary::start(false),
            next: Some(Node::Root),
            start,
            position: start,
            length,
        }
    }

    pub(super) fn advance(&mut self, owner: Node) -> Option<bool> {
        if self.next != Some(owner) {
            return None;
        }
        let index = self.position.checked_add(1)?;
        if index > self.length {
            return None;
        }
        self.next = match self.boundary.reveal(owner, index < self.length)? {
            step::Slot::Empty => None,
            step::Slot::Attached(child) => Some(child),
            _ => return None,
        };
        self.position = index;
        Some(self.next.is_some())
    }

    pub(super) fn interior(&self) -> Option<usize> {
        let binding = self.boundary.application()?;
        let positions = self.boundary.operands(self.start..self.length, None)?;
        let index = |name| positions.get(&name).copied();
        let child = index(binding.child)?;
        (index(binding.parent)?.checked_add(1)? == child
            && child.checked_add(1)? == index(binding.tail)?
            && self.next == Some(binding.tail))
        .then_some(child)
    }
}

impl Plan<Case> {
    // Bottom up, independently of select and its tree traversal. The caller
    // has checked every comparison up to the given first match (or end).
    // Discharge the terminal cut or closed suffix, then every enclosing
    // strict call. Even a repeated outer leaf must explain THIS original.
    pub(in crate::verifier::resource::inductive::extraction) fn result_row(
        &self,
        length: usize,
        hit: Option<usize>,
        skipped: usize,
    ) -> Option<usize> {
        let last = length.checked_sub(1)?;
        if skipped > last || hit.is_some_and(|i| i == 0 || i >= last) {
            return None;
        }
        let mut child = None;
        // Each *proved failed comparison* needs a parent continuation.
        // Do not infer the number of calls from an outer exit name.
        for root in (0..=skipped).rev() {
            let mut found = None;
            for (i, row) in self.routes.iter().enumerate() {
                // Supply the links from the concrete suffix, not from the
                // declared label or the ordinal of the claimed evidence.
                let links = row.questions.links();
                if !links.enumerate().all(|(offset, (_, present))| {
                    offset < length - root && present == (offset < last - root)
                }) || row.questions.child_result() != child
                {
                    continue;
                }
                if let Some(cut) = row.cut {
                    if root.checked_add(cut.left) != hit {
                        continue;
                    }
                } else if child.is_none() && hit.is_some() {
                    continue;
                }
                if (row.returned != Node::Root) != hit.is_some() || found.replace(i).is_some() {
                    return None;
                }
            }
            let index = found?;
            if root == 0 {
                return Some(index);
            }
            let inner = &self.routes[index];
            if inner.questions.present(Node::Root) != Some(true) {
                return None;
            }
            child = Some(inner.returned != Node::Root);
        }
        None
    }
}
