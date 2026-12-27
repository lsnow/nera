//! Optional ordered-tree properties of actual, closed composition moves.
//! Structural authorization always comes from the ordinary production replay.
//! A history is an observation, never a mutable or exportable tree package.
use super::*;
use crate::predicate_logic::models::{
    Nat, Operation,
    tree::{Case, Concrete, Side, Theorem, Tree::*},
};
use crate::verification::{VerificationPreview, arithmetic};
use crate::verifier::resource_steps::{self, Plan, ReplayError, ReplayReport};
use crate::{VirFieldId, VirFunctionId, VirLocation};
mod capture;
pub use capture::observe;
type Id = AbstractAllocationId;
type Result<T> = std::result::Result<T, Failure>;

/// Child order is the order of the two positive recursive calls. Back links
/// come from the declaration; key and cached height are caller-selected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Columns {
    pub key: VirFieldId,
    pub height: VirFieldId,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Replay(ReplayError),
    Unsupported,
    Budget,
    Schema,
    Boundary,
    Authority,
    Identity,
    Parent(Id),
    Frame(Id),
    Write(usize),
    Transport(usize),
    Arithmetic(usize),
    Order,
    KeyOrder,
    Height(Id),
    Balance(Id),
    Gap,
    Replacement,
}
use Failure as F;
impl From<LogicError> for Failure {
    fn from(e: LogicError) -> Self {
        if e == LogicError::Budget {
            F::Budget
        } else {
            F::Replacement
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Row {
    generation: InductiveInstanceId,
    children: [Option<Id>; 2],
    parent: Option<Id>,
    height: u64,
    key: u64,
}
#[derive(Debug, Clone, PartialEq, Eq)]
struct Cut {
    root: Id,
    tree: Concrete<Id>,
    independent: Option<Id>,
    rows: BTreeMap<Id, Row>,
    order: Vec<Id>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct History {
    cuts: Vec<Cut>,
    writes: Vec<usize>,
    transports: Vec<[usize; 2]>,
    replay: ReplayReport,
    cost: usize,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Insertion {
    pub original: Id,
    pub member: Id,
    pub result: Id,
    /// Innermost frame first, including every ancestor above the edit.
    pub frames: Vec<Case>,
    pub logic_steps: usize,
}
impl Cut {
    fn measure(&self, tree: &Concrete<Id>, cached: bool, b: &mut LogicBudget) -> Result<Nat> {
        b.charge(1)?;
        let Fork(x, c) = tree else { return Ok(Nat(0)) };
        let l = self.measure(&c[0], cached, b)?;
        let r = self.measure(&c[1], cached, b)?;
        let h = l
            .apply(Operation::Max, r, b)?
            .apply(Operation::Add, Nat(1), b)?;
        if cached && h.word()? != self.rows[x].height {
            return Err(F::Height(*x));
        }
        if !cached && l.0.abs_diff(r.0) > 1 {
            return Err(F::Balance(*x));
        }
        Ok(h)
    }
}
impl History {
    pub fn replay(&self) -> ReplayReport {
        self.replay
    }
    pub fn logic_steps(&self) -> usize {
        self.cost
    }
    pub fn writes(&self) -> &[usize] {
        &self.writes
    }
    /// Actual [detach, attach] counts for each interval, including
    /// retained siblings whose parent generation changed.
    pub fn transports(&self) -> &[[usize; 2]] {
        &self.transports
    }
    pub fn order(&self, index: usize) -> Option<&[Id]> {
        Some(&self.cuts.get(index)?.order)
    }
    pub fn root(&self, index: usize) -> Option<Id> {
        Some(self.cuts.get(index)?.root)
    }
    pub fn independent(&self) -> Option<Id> {
        self.cuts[0].independent
    }
    /// This conclusion alone says nothing about key order or balance.
    pub fn preserves_order(&self, first: usize, second: usize, b: &mut LogicBudget) -> Result<()> {
        let left = self.order(first).ok_or(F::Boundary)?;
        let right = self.order(second).ok_or(F::Boundary)?;
        b.charge(1 + left.len() + right.len())?;
        if left != right {
            return Err(F::Order);
        }
        Ok(())
    }
    /// Optional nondecreasing-key policy. Equal keys are not equal owners.
    pub fn sorted(&self, b: &mut LogicBudget) -> Result<()> {
        for cut in &self.cuts {
            b.charge(cut.order.len())?;
            if !cut
                .order
                .windows(2)
                .all(|p| cut.rows[&p[0]].key <= cut.rows[&p[1]].key)
            {
                return Err(F::KeyOrder);
            }
        }
        Ok(())
    }
    pub fn heights(&self, b: &mut LogicBudget) -> Result<()> {
        for cut in &self.cuts {
            cut.measure(&cut.tree, true, b)?;
            if let Some(id) = cut.independent
                && cut.rows[&id].height != 1
            {
                return Err(F::Height(id));
            }
        }
        Ok(())
    }
    pub fn balanced(&self, index: usize, b: &mut LogicBudget) -> Result<()> {
        let cut = self.cuts.get(index).ok_or(F::Boundary)?;
        cut.measure(&cut.tree, false, b)?;
        Ok(())
    }
    /// The first move presents the original tree and a separate closed
    /// singleton. The next presents the exact fill, BEFORE repair. Any
    /// subsequent intermediate cuts must retain order and cached heights;
    /// only the final cut is required to realize the balanced substitution.
    pub fn insertion(
        &self,
        theorem: &Theorem,
        path: &[Side],
        member: Id,
        b: &mut LogicBudget,
    ) -> Result<Insertion> {
        let start = b.remaining();
        let old = &self.cuts[0];
        let filled = &self.cuts[1];
        let result = self.cuts.last().ok_or(F::Boundary)?;
        if old.independent != Some(member) || self.cuts[1..].iter().any(|c| c.independent.is_some())
        {
            return Err(F::Identity);
        }
        b.charge(old.rows.len() + path.len())?;
        let mut expected = old.tree.clone();
        let mut gap = &mut expected;
        for side in path {
            let Fork(_, c) = gap else { return Err(F::Gap) };
            gap = &mut c[side.index()];
        }
        if !matches!(gap, Tip(())) {
            return Err(F::Gap);
        }
        *gap = Concrete::fork(member, Tip(()), Tip(()));
        if expected != filled.tree {
            return Err(F::Gap);
        }
        self.heights(b)?;
        self.balanced(0, b)?;
        for i in 2..self.cuts.len() {
            self.preserves_order(i - 1, i, b)?;
        }
        let mut frames = vec![];
        let derived = theorem.fill(old.tree.clone(), path, member, &mut frames, b)?;
        if derived != result.tree || (derived == expected) != (self.cuts.len() == 2) {
            return Err(F::Replacement);
        }
        self.balanced(self.cuts.len() - 1, b)?;
        Ok(Insertion {
            original: old.root,
            member,
            result: result.root,
            frames,
            logic_steps: start - b.remaining(),
        })
    }
}
