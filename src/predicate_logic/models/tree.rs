//! Check a structural induction over ordered binary contexts. This module
//! knows nothing about addresses, field names, permissions, or VIR. The
//! supplied rewrites are just bracketings of ordered nodes and opaque trees.
use super::sequence::{Associative, Piece, Proof as Append, Seq};
#[cfg(test)]
mod tests;
use super::*;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Side {
    Left,
    Right,
}
impl Side {
    pub(crate) fn index(self) -> usize {
        usize::from(self == Self::Right)
    }
}

/// Only expose grandchildren when a whole-child substitution is insufficient.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Split {
    Whole,
    Outer,
    /// left height minus right height of the inner grandchild.
    Inner(i8),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Case {
    pub side: Side,
    /// Height of the old child minus the sibling height.
    pub difference: i8,
    pub grows: bool,
    pub split: Split,
}

/// Preorder: One(i) consumes the i-th in-order pivot; Many(j) plugs
/// the j-th whole fringe subtree. Neither is a user-supplied equation.
pub type Pattern = Vec<Piece<u8>>;
/// Outside denotes the *same* incoming slot before and after the edit:
/// either the result root or a child position of an arbitrary ancestor.
/// A fringe variable has a back link to its slot's parent iff nonempty.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Slot {
    Outside,
    Child(u8, Side),
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proof {
    pub base: Pattern,
    pub steps: BTreeMap<Case, Pattern>,
    /// Changed incoming positions only. Witnesses move whole subtrees,
    /// not permissions. Physical slots have a separate generation check.
    pub rebindings: BTreeMap<Case, Vec<(Slot, Slot)>>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Theorem {
    rows: BTreeMap<Case, (Shape, Shape)>,
    cost: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Tree<N, T> {
    Tip(T),
    Fork(N, Box<[Self; 2]>),
}
use Tree::*;
impl<N, T> Tree<N, T> {
    pub(crate) fn fork(n: N, l: Self, r: Self) -> Self {
        Fork(n, Box::new([l, r]))
    }
    pub(crate) fn oriented(n: N, side: Side, mut child: Self, mut sibling: Self) -> Self {
        if side == Side::Right {
            std::mem::swap(&mut child, &mut sibling);
        }
        Self::fork(n, child, sibling)
    }
}
type Shape = Tree<u8, u8>;

fn leaf() -> Shape {
    Tree::fork(0, Tip(0), Tip(1))
}
fn cases() -> impl Iterator<Item = Case> {
    [Side::Left, Side::Right].into_iter().flat_map(|side| {
        (-1..=1).flat_map(move |difference| {
            [false, true].into_iter().flat_map(move |grows| {
                // The child IH gives 0/1 growth. Only the +2 difference
                // needs inspection. Its old child height is h+1 >= 1, so a
                // growing child is internal and (by IH) strictly tilted.
                let choices: &[Split] = if difference == 1 && grows {
                    &[
                        Split::Outer,
                        Split::Inner(-1),
                        Split::Inner(0),
                        Split::Inner(1),
                    ]
                } else {
                    &[Split::Whole]
                };
                choices.iter().map(move |&split| Case {
                    side,
                    difference,
                    grows,
                    split,
                })
            })
        })
    })
}

impl Case {
    /// All heights below are affine h+k for ONE arbitrary sibling height h.
    /// max, successor, differences and comparisons commute with translation.
    /// A negative offset restricts applicability (h+k must be nonnegative),
    /// never truncates a height. No upper bound on h or on context depth.
    fn premise(self) -> (Shape, Vec<i16>) {
        let side = self.side;
        let child = match self.split {
            Split::Whole => Tip(i16::from(self.difference) + i16::from(self.grows)),
            Split::Outer => Tree::oriented((), side, Tip(1), Tip(0)),
            Split::Inner(d) => {
                // Inner height h+1; both child heights are <= h and at
                // least one is h. Include the symmetric and equal cases.
                let inner = Tree::fork((), Tip(i16::from(d.min(0))), Tip(i16::from(-d.max(0))));
                Tree::oriented((), side, Tip(0), inner)
            }
        };
        fn number(t: &Tree<(), i16>, fringe: &mut Vec<i16>) -> Shape {
            match t {
                Tip(h) => {
                    fringe.push(*h);
                    Tip(fringe.len() as u8 - 1)
                }
                Fork(_, c) => {
                    let l = number(&c[0], fringe);
                    let i = fringe.len() as u8 - 1;
                    Tree::fork(i, l, number(&c[1], fringe))
                }
            }
        }
        let mut heights = vec![];
        let shape = number(&Tree::oriented((), side, child, Tip(0)), &mut heights);
        (shape, heights)
    }
}

impl Shape {
    fn positions(&self) -> Result<BTreeMap<Slot, Piece<u8>>, E> {
        fn visit(t: &Shape, at: Slot, map: &mut BTreeMap<Slot, Piece<u8>>) -> Result<(), E> {
            let label = match t {
                Tip(i) => Piece::Many(*i),
                Fork(i, c) => {
                    visit(&c[0], Slot::Child(*i, Side::Left), map)?;
                    visit(&c[1], Slot::Child(*i, Side::Right), map)?;
                    Piece::One(*i)
                }
            };
            if map.insert(at, label).is_some() {
                return Err(E::DuplicateName);
            }
            Ok(())
        }
        let mut map = BTreeMap::new();
        visit(self, Slot::Outside, &mut map)?;
        Ok(map)
    }
    fn rebind(&self, after: &Self, changes: &[(Slot, Slot)], b: &mut LogicBudget) -> Result<(), E> {
        let mut sources = self.positions()?;
        let mut destinations = after.positions()?;
        b.charge(sources.len() + destinations.len() + changes.len())?;
        for &(from, to) in changes {
            if from == to
                || sources.remove(&from).ok_or(E::MissingWitness)?
                    != destinations.remove(&to).ok_or(E::MissingWitness)?
            {
                return Err(E::Unproved);
            }
        }
        if sources != destinations {
            return Err(E::Unproved);
        }
        Ok(())
    }
    fn encode(&self, into: &mut Pattern) {
        match self {
            Tip(i) => into.push(Piece::Many(*i)),
            Fork(i, c) => {
                into.push(Piece::One(*i));
                c[0].encode(into);
                c[1].encode(into);
            }
        }
    }
    fn decode(code: &mut &[Piece<u8>]) -> Result<Self, E> {
        let (part, rest) = code.split_first().ok_or(E::MissingWitness)?;
        *code = rest;
        Ok(match *part {
            Piece::Many(i) => Tip(i),
            Piece::One(i) => Tree::fork(i, Self::decode(code)?, Self::decode(code)?),
        })
    }
    fn word(&self, law: Associative, b: &mut LogicBudget) -> Result<Seq<u8>, E> {
        match self {
            Tip(i) => Ok(Seq::piece(Piece::Many(*i))),
            Fork(i, c) => c[0]
                .word(law, b)?
                .concat(&Seq::piece(Piece::One(*i)), law, b)?
                .concat(&c[1].word(law, b)?, law, b),
        }
    }
    /// Return the root height and tilt only after all children balance.
    fn measure(&self, fringe: &[i16]) -> Option<(i16, i16)> {
        match self {
            Tip(i) => Some((*fringe.get(*i as usize)?, 0)),
            Fork(_, c) => {
                let l = c[0].measure(fringe)?.0;
                let r = c[1].measure(fringe)?.0;
                ((l - r).abs() <= 1).then_some((1 + l.max(r), l - r))
            }
        }
    }
}

// Untrusted search: enumerate only bracketings of the exposed pivots.
// Neither their orientations nor a particular rotation is a checker rule.
fn bracketings(lo: u8, hi: u8) -> Vec<Shape> {
    if lo == hi {
        return vec![Tip(lo)];
    }
    let mut out = vec![];
    for i in lo..hi {
        for l in bracketings(lo, i) {
            for r in bracketings(i + 1, hi) {
                out.push(Tree::fork(i, l.clone(), r));
            }
        }
    }
    out
}
impl Proof {
    pub fn propose(b: &mut LogicBudget) -> Result<Self, E> {
        let mut base = vec![];
        leaf().encode(&mut base);
        let mut steps = BTreeMap::new();
        let mut rebindings = BTreeMap::new();
        for case in cases() {
            let (before, fringe) = case.premise();
            let width = fringe.len() as u8 - 1;
            let mut code = vec![];
            for shape in bracketings(0, width) {
                b.charge(2 * width as usize + 1)?;
                if shape.measure(&fringe).is_some() {
                    shape.encode(&mut code);
                    let targets = shape.positions()?;
                    let mut changes = vec![];
                    for (from, label) in before.positions()? {
                        b.charge(targets.len())?;
                        let (&to, _) = targets
                            .iter()
                            .find(|(_, v)| **v == label)
                            .ok_or(E::Unproved)?;
                        if from != to {
                            changes.push((from, to));
                        }
                    }
                    rebindings.insert(case, changes);
                    break;
                }
            }
            steps.insert(case, code);
        }
        Ok(Self {
            base,
            steps,
            rebindings,
        })
    }
    pub fn replay(&self, b: &mut LogicBudget) -> Result<Theorem, E> {
        let start = b.remaining();
        let law = Append::propose().replay(b)?;
        let check = |code: &Pattern, len: usize, b: &mut LogicBudget| {
            b.charge(1 + code.len())?;
            if code.len() != len {
                return Err(E::InvalidNode);
            }
            let mut rest = code.as_slice();
            let tree = Shape::decode(&mut rest)?;
            if !rest.is_empty() {
                return Err(E::InvalidNode);
            }
            Ok(tree)
        };
        // Filling the empty position consumes exactly the independent leaf.
        let base = check(&self.base, 3, b)?;
        if base != leaf() || base.measure(&[0, 0]) != Some((1, 0)) {
            return Err(E::Unproved);
        }
        let mut rows = BTreeMap::new();
        for case in cases() {
            let (before, fringe) = case.premise();
            let code = self.steps.get(&case).ok_or(E::MissingWitness)?;
            let after = check(code, 2 * fringe.len() - 1, b)?;
            // The input labels are pairwise distinct by position. Equality
            // of tagged words checks linear coverage *and* relative order.
            if before.word(law, b)? != after.word(law, b)? {
                return Err(E::Unproved);
            }
            let old = 1 + i16::from(case.difference.max(0));
            let (height, tilt) = after.measure(&fringe).ok_or(E::Unproved)?;
            // Close the SAME strengthened IH at the next ancestor. A
            // repair stops propagation, a growing internal tree is tilted.
            if height != old
                && !(height == old + 1 && case.grows && case.split == Split::Whole && tilt != 0)
            {
                return Err(E::Unproved);
            }
            before.rebind(
                &after,
                self.rebindings.get(&case).ok_or(E::MissingWitness)?,
                b,
            )?;
            rows.insert(case, (before, after));
        }
        if self.steps.len() != rows.len() || self.rebindings.len() != rows.len() {
            return Err(E::InvalidNode);
        }
        Ok(Theorem {
            rows,
            cost: start - b.remaining(),
        })
    }
}
impl Theorem {
    pub fn logic_steps(&self) -> usize {
        self.cost
    }
    pub fn branches(&self) -> usize {
        self.rows.len()
    }
}

/// Instantiation of the checked induction, not another set of balancing
/// rules. Capture the old subtrees before plugging them, exactly once each.
pub(crate) type Concrete<T> = Tree<T, ()>;
struct Bindings<T> {
    pivots: BTreeMap<u8, T>,
    fringe: BTreeMap<u8, Concrete<T>>,
}
impl<T> Bindings<T> {
    fn capture(&mut self, pattern: &Shape, tree: Concrete<T>) -> Result<(), E> {
        match (pattern, tree) {
            (Tip(i), t) if !self.fringe.contains_key(i) => {
                self.fringe.insert(*i, t);
                Ok(())
            }
            (Fork(i, children), Fork(x, c)) if !self.pivots.contains_key(i) => {
                self.pivots.insert(*i, x);
                let [l, r] = *c;
                self.capture(&children[0], l)?;
                self.capture(&children[1], r)
            }
            _ => Err(E::Unproved),
        }
    }
    fn fill(&mut self, pattern: &Shape) -> Result<Concrete<T>, E> {
        match pattern {
            Tip(i) => self.fringe.remove(i).ok_or(E::MissingWitness),
            Fork(i, c) => Ok(Tree::fork(
                self.pivots.remove(i).ok_or(E::MissingWitness)?,
                self.fill(&c[0])?,
                self.fill(&c[1])?,
            )),
        }
    }
}
impl<T> Concrete<T> {
    pub(crate) fn height(&self, b: &mut LogicBudget) -> Result<i32, E> {
        b.charge(1)?;
        match self {
            Tip(()) => Ok(0),
            Fork(_, c) => Ok(1 + c[0].height(b)?.max(c[1].height(b)?)),
        }
    }
    fn tilt(&self, b: &mut LogicBudget) -> Result<i8, E> {
        let Fork(_, c) = self else {
            return Err(E::Unproved);
        };
        (c[0].height(b)? - c[1].height(b)?)
            .try_into()
            .map_err(|_| E::Overflow)
    }
}
impl Theorem {
    /// Structural recursion on the strict suffix of the original gap path.
    /// The caller checks the actual closed tree, old balance and separation.
    pub(crate) fn fill<T>(
        &self,
        old: Concrete<T>,
        path: &[Side],
        item: T,
        trace: &mut Vec<Case>,
        b: &mut LogicBudget,
    ) -> Result<Concrete<T>, E> {
        b.charge(1)?;
        let Some((&side, rest)) = path.split_first() else {
            if !matches!(old, Tip(())) {
                return Err(E::Unproved);
            }
            return Ok(Tree::fork(item, Tip(()), Tip(())));
        };
        let Fork(x, c) = old else {
            return Err(E::Unproved);
        };
        let [l, r] = *c;
        let (child, sibling) = if side == Side::Left { (l, r) } else { (r, l) };
        let old_height = child.height(b)?;
        let diff = old_height - sibling.height(b)?;
        let child = self.fill(child, rest, item, trace, b)?;
        let growth = child.height(b)? - old_height;
        if !(-1..=1).contains(&diff) || !(0..=1).contains(&growth) {
            return Err(E::Unproved);
        }
        let split = if diff + growth <= 1 {
            Split::Whole
        } else {
            let tilt = child.tilt(b)?;
            if tilt.abs() != 1 {
                return Err(E::Unproved);
            }
            if (tilt > 0) == (side == Side::Left) {
                Split::Outer
            } else {
                let Fork(_, c) = &child else {
                    return Err(E::Unproved);
                };
                Split::Inner(c[1 - side.index()].tilt(b)?)
            }
        };
        let case = Case {
            side,
            difference: diff as i8,
            grows: growth == 1,
            split,
        };
        let (before, after) = self.rows.get(&case).ok_or(E::MissingWitness)?;
        let mut bindings = Bindings {
            pivots: BTreeMap::new(),
            fringe: BTreeMap::new(),
        };
        bindings.capture(before, Tree::oriented(x, side, child, sibling))?;
        let output = bindings.fill(after)?;
        if !bindings.pivots.is_empty() || !bindings.fringe.is_empty() {
            return Err(E::Unproved);
        }
        trace.push(case);
        Ok(output)
    }
}
