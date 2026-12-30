//! Optional, implementation-side equations over ordered **node identities**.
//! `Root` and `Member` are singletons. A hit splits the separated input as
//! `Root ++ Skipped ++ Member ++ Tail`: Skipped contains no match, Member
//! matches, Tail is nonempty. Thus neither endpoint is eligible. A miss or
//! insertion uses `Root ++ Tail` (possibly empty Tail); on insertion Member
//! is the separate second input. These facts never authorize a call.
mod model;
use super::step::Node;
use super::*;
use crate::VirBasicBlock;
use crate::verification::VerificationPreview;
use crate::verifier::summary::{SegmentExit, authorized_extraction};
pub use model::{Decomposition, Example as SequenceExample};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Selector<F = VirFieldId> {
    Address,
    /// The exact u64 field, by source name for providers or ID for VIR.
    Field(F),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    Root,
    Skipped,
    Member,
    Tail,
}

/// Concatenation is written in vector order. `miss` permits Root and Tail;
/// `detached` denotes one node, not a sequence variable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SequenceSpec<F = VirFieldId> {
    Extract {
        by: Selector<F>,
        miss: Vec<Part>,
        hit: Vec<Part>,
        detached: Part,
    },
    Insert {
        output: Vec<Part>,
    },
}

impl<F> SequenceSpec<F> {
    pub fn first_internal(by: Selector<F>) -> Self {
        use Part::*;
        Self::Extract {
            by,
            miss: vec![Root, Tail],
            hit: vec![Root, Skipped, Tail],
            detached: Member,
        }
    }
    pub fn after_root() -> Self {
        use Part::*;
        Self::Insert {
            output: vec![Root, Member, Tail],
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Branch {
    Extract(Case),
    Insert { suffix: bool },
}

/// Normal forms in one constructor world. `Next` is a distinguished
/// nonmatching node on a recursive path, or the last node of a pair.
/// `Prefix` and `Suffix` stand for whole words, not one sample element.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Atom {
    Head,
    Next,
    Prefix,
    Item,
    Suffix,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Equation {
    pub branch: Branch,
    pub site: VirLocation,
    pub remaining: Vec<Atom>,
    pub detached: Option<Atom>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum SequenceError {
    /// A different source closure or verification configuration.
    Input,
    Unchecked,
    Unsupported,
    Replay(ExtractionFailure),
    Selector {
        site: VirLocation,
        actual: Selector,
    },
    Mismatch {
        actual: Equation,
        expected: Equation,
    },
}
impl From<ExtractionFailure> for SequenceError {
    fn from(e: ExtractionFailure) -> Self {
        Self::Replay(e)
    }
}

/// Read-only observations, not an importable proof or a summary extension.
#[derive(Debug, PartialEq, Eq)]
pub struct SequenceReport {
    pub equations: Vec<Equation>,
    /// In the same constructor order as `equations`.
    pub decompositions: Vec<Decomposition>,
    pub block_visits: usize,
    pub logic_steps: usize,
}

impl Branch {
    fn hit(self) -> bool {
        matches!(self, Self::Extract(Case::Here | Case::ThereHit))
    }

    // Substitute the *input* split in the requested postcondition. This
    // never consults the observed successor map or the returned SSA value.
    fn expand(self, spec: &SequenceSpec, site: VirLocation) -> Result<Equation, SequenceError> {
        use Atom::*;
        use Branch::*;
        use Case::*;
        let (word, detached) = match (self, spec) {
            (Extract(_), SequenceSpec::Extract { hit, detached, .. }) if self.hit() => {
                let item = match detached {
                    Part::Member => Item,
                    Part::Root => Head,
                    _ => return Err(SequenceError::Unsupported),
                };
                (hit, Some(item))
            }
            (Extract(_), SequenceSpec::Extract { miss, .. }) => (miss, None),
            (Insert { .. }, SequenceSpec::Insert { output }) => (output, None),
            _ => return Err(SequenceError::Unsupported),
        };
        let mut remaining = vec![];
        for part in word {
            let chunk: &[Atom] = match (part, self) {
                (Part::Root, _) => &[Head],
                (Part::Member, Insert { .. } | Extract(Here | ThereHit)) => &[Item],
                (Part::Skipped, Extract(Here)) => &[],
                (Part::Skipped, Extract(ThereHit)) => &[Next, Prefix],
                (Part::Tail, Extract(Singleton) | Insert { suffix: false }) => &[],
                (Part::Tail, Extract(LastChild)) => &[Next],
                (Part::Tail, Extract(ThereMiss)) => &[Next, Suffix],
                (Part::Tail, _) => &[Suffix],
                _ => return Err(SequenceError::Unsupported),
            };
            remaining.extend_from_slice(chunk);
        }
        Ok(Equation {
            branch: self,
            site,
            remaining,
            detached,
        })
    }
}

// Logical forward cells are independent of the permission slots. A result
// attachment is NOT a successor. Only actual stores can change a local cell.
#[derive(Clone, Copy)]
enum Link {
    End,
    To(Node),
    Reduced,
}
struct Frontier {
    branch: Branch,
    next: BTreeMap<Node, Link>,
    compared: Option<Selector>,
    descended: bool,
}

impl Frontier {
    fn new(branch: Branch) -> Self {
        use Link::*;
        use Node::*;
        let next = match branch {
            Branch::Extract(Case::Singleton) => [(Root, End)].into(),
            Branch::Extract(Case::LastChild) => [(Root, To(Child)), (Child, End)].into(),
            Branch::Extract(_) => [(Root, To(Child)), (Child, To(Rest))].into(),
            Branch::Insert { suffix } => {
                [(Root, if suffix { To(Rest) } else { End }), (Child, End)].into()
            }
        };
        Self {
            branch,
            next,
            compared: None,
            descended: false,
        }
    }

    fn apply(&mut self, op: &I, frame: &Frame, layout: &Layout) -> Option<()> {
        use Node::*;
        use Term::*;
        match *op {
            I::Write { pointer, value, .. } => {
                let Field(node, field) = frame.get(pointer)? else {
                    return None;
                };
                if field == layout.forward {
                    *self.next.get_mut(&node)? = match frame.get(value)? {
                        Address(n) => Link::To(n),
                        Null => Link::End,
                        _ => return None,
                    };
                } else if field != layout.backward {
                    return None;
                }
            }
            I::Compare {
                left,
                right,
                predicate,
                result,
            }
            | I::PointerCompare {
                left,
                right,
                predicate,
                result,
            } => {
                if let (Target, candidate) | (candidate, Target) =
                    (frame.get(left)?, frame.get(right)?)
                {
                    let by = match candidate {
                        ChildKey(field) => Selector::Field(field),
                        Address(Child) => Selector::Address,
                        _ => return None,
                    };
                    // The walk checks the eventual branch, including SSA
                    // forwarding. Computing a bit on a terminal child does
                    // not add that child to the sequence being searched.
                    let positive = match predicate {
                        VirIntegerPredicate::Equal => true,
                        VirIntegerPredicate::NotEqual => false,
                        _ => return None,
                    };
                    if self.descended || frame.get(result.id)? != Comparison(result.id, positive) {
                        return None;
                    }
                    match self.branch {
                        Branch::Extract(Case::LastChild) => return Some(()),
                        Branch::Extract(Case::Here | Case::ThereHit | Case::ThereMiss) => (),
                        _ => return None,
                    }
                    if self.compared.replace(by).is_some_and(|old| old != by) {
                        return None;
                    }
                }
            }
            I::Call { ref arguments, .. } => {
                // Frame::descend checks the strict child, unmodified selector,
                // parent frame and unique self-call. Apply the stronger word IH
                // only there, never at an arbitrary call returning an owner.
                let [child, _, selector] = arguments.as_slice() else {
                    return None;
                };
                if self.descended
                    || self.compared.is_none()
                    || frame.get(*child)? != Address(Child)
                    || frame.get(*selector)? != Target
                {
                    return None;
                }
                self.descended = true;
                match self.branch {
                    Branch::Extract(Case::ThereMiss) => (),
                    Branch::Extract(Case::ThereHit) => {
                        self.next.insert(Child, Link::Reduced);
                        self.next.insert(Selected, Link::End);
                    }
                    _ => return None,
                }
            }
            _ => (),
        }
        Some(())
    }

    fn equation(&self, frame: &Frame, result: VirValueId, site: VirLocation) -> Option<Equation> {
        use Node::*;
        let recursive = matches!(
            self.branch,
            Branch::Extract(Case::ThereHit | Case::ThereMiss)
        );
        if self.descended != recursive
            || self.compared.is_some() != (recursive || self.branch.hit())
        {
            return None;
        }
        let atom = |node| match node {
            Root => Atom::Head,
            Child
                if matches!(
                    self.branch,
                    Branch::Extract(Case::Here) | Branch::Insert { .. }
                ) =>
            {
                Atom::Item
            }
            Child => Atom::Next,
            Selected => Atom::Item,
            Rest => Atom::Suffix,
        };
        let Term::Address(mut node) = frame.get(result)? else {
            return None;
        };
        let detached = if self.branch.hit() {
            if !matches!(self.next.get(&node)?, Link::End) {
                return None;
            }
            let member = atom(node);
            node = frame.attached(node)?;
            Some(member)
        } else {
            None
        };
        let mut remaining = vec![];
        let mut seen = BTreeSet::new();
        loop {
            if !seen.insert(node) {
                return None;
            }
            remaining.push(atom(node));
            if node == Rest {
                break;
            }
            match *self.next.get(&node)? {
                Link::End => break,
                Link::To(child) => {
                    if frame.attached(node)? != child {
                        return None;
                    }
                    node = child;
                }
                Link::Reduced => {
                    // IH: Child ++ Prefix ++ Item ++ Suffix lost precisely
                    // Item. Prefix may be empty; Suffix is still nonempty.
                    remaining.extend([Atom::Prefix, Atom::Suffix]);
                    break;
                }
            }
        }
        Some(Equation {
            branch: self.branch,
            site,
            remaining,
            detached,
        })
    }
}

/// Check a sequence contract against this particular checked implementation.
/// No caller-supplied summary, path, length, matching index or IH is accepted.
/// The ordinary verdict and public module contracts are not changed.
pub fn verify(
    preview: &VerificationPreview,
    function: VirFunctionId,
    spec: &SequenceSpec,
    budget: &mut LogicBudget,
) -> Result<SequenceReport, SequenceError> {
    use SequenceError::Unchecked;
    if !preview.is_checked() {
        return Err(Unchecked);
    }
    let report = preview.verification().ok_or(Unchecked)?;
    let unit = preview
        .validated_unit()
        .ok_or(Unchecked)?
        .resolve()
        .map_err(|_| Unchecked)?;
    check(&unit, report, function, spec, budget)
}

// Only the immutable preview or the issuer holding the original source
// closure may pair a unit with its verification result.
pub(crate) fn check(
    unit: &ResolvedVirUnit<'_>,
    report: &crate::ProgramVerification,
    function: VirFunctionId,
    spec: &SequenceSpec,
    budget: &mut LogicBudget,
) -> Result<SequenceReport, SequenceError> {
    use SequenceError::{Unchecked, Unsupported};
    let checked = report.functions().get(&function).ok_or(Unsupported)?;
    if !checked.is_verified() || !report.trust_report().entries().is_empty() {
        return Err(Unchecked);
    }
    let summary = checked.summary();
    let start = budget.remaining();
    charge(budget, unit.runtime().functions.len())?;
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Unsupported)?;
    // Each term is substituted at most once per world. The ordinary replay
    // charges for every visited instruction and edge, including repeats.
    let mut equations = vec![];
    let mut frontier = None;
    let mut visits = 0;
    let mut selector = None;
    let mut visit = |branch, frame: &Frame, block: &VirBasicBlock, layout: &Layout| {
        visits += 1;
        let path = frontier.get_or_insert_with(|| Frontier::new(branch));
        if path.branch != branch {
            return Err(Error::Profile);
        }
        for (i, op) in block.instructions.iter().enumerate() {
            let site = VirLocation::Instruction {
                function,
                block: block.id,
                ordinal: i as u64,
            };
            let compared = path.compared;
            path.apply(&op.instruction, frame, layout)
                .ok_or(Error::Instruction(site))?;
            if compared.is_none()
                && let Some(by) = path.compared
            {
                selector.get_or_insert((by, site));
            }
        }
        if let T::Return { values } = &block.terminator.terminator {
            let site = VirLocation::Terminator {
                function,
                block: block.id,
            };
            let result = *values.first().ok_or(Error::Edge(site))?;
            equations.push(
                path.equation(frame, result, site)
                    .ok_or(Error::Edge(site))?,
            );
            frontier = None;
        }
        Ok(())
    };
    let canonical = match spec {
        SequenceSpec::Extract { by, .. } if authorized_extraction(summary) => {
            let proof = summary.extraction.as_ref().ok_or(Unchecked)?;
            if !proof.equality_selector() {
                return Err(Unsupported);
            }
            let [decl] = unit.as_unit().specs.predicates() else {
                return Err(Unsupported);
            };
            let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
                return Err(Unsupported);
            };
            let (actual, _) = replay(unit, function, d, budget, |case, frame, block, layout| {
                visit(Branch::Extract(case), frame, block, layout)
            })?;
            if proof.predicate != decl.id
                || actual.descent != proof.descent
                || actual.effects != proof.effects
                || equations
                    .iter()
                    .map(|e| (e.branch, e.site))
                    .ne(proof.exits.iter().map(|&(c, block)| {
                        (
                            Branch::Extract(c),
                            VirLocation::Terminator { function, block },
                        )
                    }))
            {
                return Err(Unchecked);
            }
            let (actual, site) = selector.ok_or(Unsupported)?;
            if actual != *by {
                return Err(SequenceError::Selector { site, actual });
            }
            SequenceSpec::first_internal(*by)
        }
        SequenceSpec::Insert { .. } if summary.segment_exit() == Some(SegmentExit::Inserted) => {
            if !summary.inserts_after_root() {
                return Err(Unsupported);
            }
            let proof = summary.insertion.as_ref().ok_or(Unchecked)?;
            let actual = induction::insert::observe_insertion(
                unit,
                f,
                budget,
                |suffix, frame, block, layout| {
                    visit(Branch::Insert { suffix }, frame, block, layout)
                },
            )?;
            if actual != *proof
                || equations
                    .iter()
                    .map(|e| (e.branch, e.site))
                    .ne(proof.exits.iter().map(|&(suffix, block)| {
                        (
                            Branch::Insert { suffix },
                            VirLocation::Terminator { function, block },
                        )
                    }))
            {
                return Err(Unchecked);
            }
            SequenceSpec::after_root()
        }
        _ => return Err(Unsupported),
    };
    // Close the stronger IH in every world BEFORE checking a user's claim.
    // In particular a bad residual equation cannot prove itself recursively.
    for actual in &equations {
        charge(budget, 1 + actual.remaining.len())?;
        if actual.branch.expand(&canonical, actual.site)? != *actual {
            return Err(Unchecked);
        }
    }
    let law = model::lemma(budget)?;
    let decompositions = model::check(&equations, law, budget)?;
    for (actual, model) in equations.iter().zip(&decompositions) {
        let terms = match spec {
            SequenceSpec::Extract { miss, hit, .. } => {
                if actual.branch.hit() {
                    hit.len()
                } else {
                    miss.len()
                }
            }
            SequenceSpec::Insert { output } => output.len(),
        };
        charge(budget, 1 + terms)?;
        let expected = model.requested(actual, spec, law, budget)?;
        // Keep the previous independent substitution as a migration oracle.
        if expected != actual.branch.expand(spec, actual.site)? {
            return Err(Unchecked);
        }
        if *actual != expected {
            return Err(SequenceError::Mismatch {
                actual: actual.clone(),
                expected,
            });
        }
    }
    Ok(SequenceReport {
        equations,
        decompositions,
        block_visits: visits,
        logic_steps: start - budget.remaining(),
    })
}
