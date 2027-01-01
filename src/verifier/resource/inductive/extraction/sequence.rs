//! Optional, implementation-side equations over ordered **node identities**.
//! `Root` and `Member` are singletons. A hit splits the separated input as
//! `Root ++ Skipped ++ Member ++ Tail`: Skipped contains no match, Member
//! matches, Tail is nonempty. Thus neither endpoint is eligible. A miss or
//! insertion uses `Root ++ Tail` (possibly empty Tail); on insertion Member
//! is the separate second input. These facts never authorize a call.
mod model;
mod source;
#[cfg(test)]
mod tests;
use super::step::Node;
use super::*;
use crate::VirBasicBlock;
use crate::predicate_logic::delivery::word::{Prefix, Strict};
use crate::verification::VerificationPreview;
use crate::verifier::summary::{SegmentExit, authorized_extraction};
pub use model::{Decomposition, Example as SequenceExample};
use source::Source;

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

// Logical forward cells are independent of the permission slots. A result
// attachment is NOT a successor. Only actual stores can change a local cell.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Link {
    End,
    To(Node),
    Reduced,
}
struct Frontier {
    prefix: Prefix<Node>,
    separate: Option<Node>,
    next: BTreeMap<Node, Link>,
    computed: BTreeMap<VirValueId, (Selector, VirIntegerPredicate, VirLocation)>,
    compared: Option<(Selector, bool)>,
    child_result: Option<Node>,
}

impl Frontier {
    fn new(separate: Option<Node>) -> Self {
        // The independent insert operand is a single item. Discover
        // the chain itself from actual forward reads, not the exit label.
        let mut next = BTreeMap::new();
        if let Some(item) = separate {
            next.insert(item, Link::End);
        }
        Self {
            prefix: Prefix::new(Node::Root),
            separate,
            next,
            computed: BTreeMap::new(),
            compared: None,
            child_result: None,
        }
    }

    fn apply(&mut self, op: &I, frame: &Frame, layout: &Layout, site: VirLocation) -> Option<()> {
        use Term::*;
        use step::Node::Root;
        match *op {
            I::Load {
                result, pointer, ..
            } => {
                let Field(node, field) = frame.get(pointer)? else {
                    return None;
                };
                if field == layout.forward {
                    let target = match frame.get(result.id)? {
                        Address(n) => Some(n),
                        Null => None,
                        _ => return None,
                    };
                    self.prefix.record(node, target)?;
                    let link = target.map_or(Link::End, Link::To);
                    if self.next.insert(node, link).is_some_and(|old| old != link) {
                        return None;
                    }
                }
            }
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
                        Address(n) if self.prefix.read(Root)? == Some(n) => Selector::Address,
                        _ => return None,
                    };
                    if self
                        .computed
                        .insert(result.id, (by, predicate, site))
                        .is_some()
                    {
                        return None;
                    }
                }
            }
            I::Call {
                ref arguments,
                ref results,
                ..
            } => {
                // Frame::descend checks the strict child, unmodified selector,
                // parent frame and unique self-call. Apply the stronger word IH
                // only there, never at an arbitrary call returning an owner.
                let [child, _, selector] = arguments.as_slice() else {
                    return None;
                };
                let strict = Strict::bind(Root, |n| self.prefix.read(n)?)?;
                let Address(returned) = frame.get(results.first()?.id)? else {
                    return None;
                };
                if self.child_result.is_some()
                    || !matches!(self.compared, Some((_, false)))
                    || frame.get(*child)? != Address(strict.child)
                    || frame.get(*selector)? != Target
                    || self.next.get(&strict.child) != Some(&Link::To(strict.tail))
                {
                    return None;
                }
                strict.reclose(self.prefix.names(), returned)?;
                self.child_result = Some(returned);
                if returned != strict.child {
                    self.next.insert(strict.child, Link::Reduced);
                    self.next.insert(returned, Link::End);
                }
            }
            _ => (),
        }
        Some(())
    }

    fn equation(
        &self,
        questions: &step::Questions,
        frame: &Frame,
        result: VirValueId,
        site: VirLocation,
    ) -> Option<(Source, Equation)> {
        let decision = self.compared.map(|(_, answer)| answer);
        let source = Source::derive(&self.prefix, self.separate, decision, self.child_result)?;
        if decision != questions.selected()
            || self.child_result.map(|_| source.detached.is_some()) != questions.child_result()
            || questions.links().ne(self
                .prefix
                .names()
                .iter()
                .filter_map(|&n| Some((n, self.prefix.read(n)?.is_some()))))
        {
            return None;
        }
        let Term::Address(mut node) = frame.get(result)? else {
            return None;
        };
        let detached = if node != Node::Root {
            if !matches!(self.next.get(&node)?, Link::End) {
                return None;
            }
            let member = source.atom(node)?;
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
            let atom = source.atom(node)?;
            remaining.push(atom);
            if atom == Atom::Suffix {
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
        // Only now classify the observation for display and exit pairing.
        let branch = if self.separate.is_some() {
            Branch::Insert {
                suffix: questions.present(Node::Root)?,
            }
        } else {
            Branch::Extract(questions.case()?)
        };
        Some((
            source,
            Equation {
                branch,
                site,
                remaining,
                detached,
            },
        ))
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
    let mut sources = vec![];
    let mut frontier = None;
    let mut visits = 0;
    let mut selector = None;
    let separate = summary.insertion.as_ref().map(|_| step::ITEM);
    let visit =
        |questions: &step::Questions, frame: &Frame, block: &VirBasicBlock, layout: &Layout| {
            visits += 1;
            let path = frontier.get_or_insert_with(|| Frontier::new(separate));
            for (i, op) in block.instructions.iter().enumerate() {
                let site = VirLocation::Instruction {
                    function,
                    block: block.id,
                    ordinal: i as u64,
                };
                path.apply(&op.instruction, frame, layout, site)
                    .ok_or(Error::Instruction(site))?;
            }
            if let T::Branch { condition, .. } = &block.terminator.terminator
                && let Some(Term::Comparison(source, positive)) = frame.get(*condition)
            {
                let &(by, predicate, site) = path.computed.get(&source).ok_or(Error::Profile)?;
                let expected = if positive {
                    VirIntegerPredicate::Equal
                } else {
                    VirIntegerPredicate::NotEqual
                };
                let decision = (by, questions.selected().ok_or(Error::Profile)?);
                if path.child_result.is_some()
                    || predicate != expected
                    || path
                        .compared
                        .replace(decision)
                        .is_some_and(|old| old != decision)
                    || selector.get_or_insert((by, site)).0 != by
                {
                    return Err(Error::Instruction(site));
                }
            }
            if let T::Return { values } = &block.terminator.terminator {
                let site = VirLocation::Terminator {
                    function,
                    block: block.id,
                };
                let result = *values.first().ok_or(Error::Edge(site))?;
                let (source, equation) = path
                    .equation(questions, frame, result, site)
                    .ok_or(Error::Edge(site))?;
                sources.push(source);
                equations.push(equation);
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
            // Replay demands without search. Neither the proposed label
            // nor an index into the proof is passed to the observer.
            let (descent, plan) = check_cases(
                unit,
                function,
                d,
                walk::supplied(proof.plan.answers()),
                budget,
                visit,
            )?;
            if plan != proof.plan
                || !plan.covers_cases(&proof.exits)
                || proof.predicate != decl.id
                || descent != proof.descent
                || plan.effects() != &proof.effects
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
            let actual = induction::insert::observe_insertion(unit, f, budget, &proof.plan, visit)?;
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
    for (source, actual) in sources.iter().zip(&equations) {
        charge(budget, 1 + actual.remaining.len())?;
        let (remaining, detached) = source.expand(&canonical)?;
        if remaining != actual.remaining || detached != actual.detached {
            return Err(Unchecked);
        }
    }
    let law = model::lemma(budget)?;
    let decompositions = model::check(&sources, &equations, law, budget)?;
    for ((source, actual), model) in sources.iter().zip(&equations).zip(&decompositions) {
        let terms = match spec {
            SequenceSpec::Extract { miss, hit, .. } => {
                if source.detached.is_some() {
                    hit.len()
                } else {
                    miss.len()
                }
            }
            SequenceSpec::Insert { output } => output.len(),
        };
        charge(budget, 1 + terms)?;
        let expected = model.requested(actual, spec, law, budget)?;
        let (remaining, detached) = source.expand(spec)?;
        if remaining != expected.remaining || detached != expected.detached {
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
