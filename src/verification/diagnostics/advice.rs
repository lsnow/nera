//! Suggestions never constitute premises. Only a separate, already checked
//! preview can describe a checked edit; rendering never invokes the verifier.
use super::*;
use crate::{ResourceObligationKind as K, U64Interval, VirSpecClauseOrigin};
use DiagnosticReason as R;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdviceTarget {
    Local,
    Caller,
    Implementation,
    Loop,
    Resource,
    Analysis,
    Interface,
    Input,
}
use AdviceTarget as T;

/// A direction to investigate, not an applied or verified edit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Advice {
    pub target: AdviceTarget,
    pub unchecked: &'static str,
}
impl Advice {
    pub(crate) const fn new(target: T, unchecked: &'static str) -> Self {
        Self { target, unchecked }
    }
}
impl DiagnosticReason {
    pub fn advice(self) -> Advice {
        let (target, text) = match self {
            R::InvalidInput => (
                T::Input,
                "correct the reported source or unit error before reasoning about obligations",
            ),
            R::ContractInstantiation => (
                T::Interface,
                "check contract bindings and consistency at the boundary before using any clause",
            ),
            R::SummaryValidation => (
                T::Interface,
                "rebuild and validate the summary against this exact implementation and configuration",
            ),
            R::UnsupportedCapability | R::UnsupportedTheory => (
                T::Analysis,
                "isolate the unsupported operation and express it using supported checks; do not assume its result",
            ),
            R::BudgetExhausted => (
                T::Analysis,
                "inspect the reported limit and split the proof at a verified boundary; exhaustion is not a missing premise",
            ),
            R::Precondition => (
                T::Caller,
                "compare the actual arguments with the declared requirement; establish it before the call or correct the arguments",
            ),
            R::EntryRequirement => (
                T::Implementation,
                "establish the entry condition from actual inputs before relying on it; entry assumptions are not evidence",
            ),
            R::Postcondition => (
                T::Implementation,
                "check each return against the promised result and entry values; repair the implementation or establish the missing fact there",
            ),
            R::Frame => (
                T::Implementation,
                "trace the actual access back to the entry footprint and keep effects inside the declared frame",
            ),
            R::SummaryUnavailable => (
                T::Implementation,
                "inspect the callee's unproved checks and summary losses before relying on its result",
            ),
            R::Invariant => (
                T::Loop,
                "check the initial state and every back edge, preserving resources and bounds on each path",
            ),
            R::Predicate => (
                T::Implementation,
                "check the predicate definition, witness and matching resources where the abstraction is opened or restored",
            ),
            R::ResourceConsumed => (
                T::Resource,
                "find the move and use the new owner instead of reusing the consumed path",
            ),
            R::ResourceAuthority => (
                T::Resource,
                "trace permission availability and any overlapping loans before this use; an address alone cannot restore authority",
            ),
            R::Borrow => (
                T::Resource,
                "check the loan range and last uses of derived views before reusing the source",
            ),
            R::Cleanup => (
                T::Resource,
                "account for each owner on every exit; restore, return or release it exactly once",
            ),
            R::Bounds => (
                T::Local,
                "check the index or range against the actual length on every path before this access",
            ),
            R::Initialization => (
                T::Local,
                "check the required initialization state on every path; for loops inspect the written range and skipped iterations",
            ),
            R::InvalidWitness => (
                T::Implementation,
                "check the witness type, scope and relation to the predicate at this proof step",
            ),
            R::PrecisionLoss => (
                T::Analysis,
                "inspect where cases or relations were dropped; preserve the needed distinction locally before the merge",
            ),
            R::MissingFact | R::Unknown => (
                T::Local,
                "trace the required fact from its definition through branches and calls; check where it stops being available",
            ),
            R::RefutedCondition => (
                T::Local,
                "compare the failing operation with the values reaching it and correct the computation",
            ),
        };
        Advice::new(target, text)
    }
}
impl VerifierDiagnostic {
    pub fn advice(&self) -> Advice {
        if let DiagnosticCheck::Resource(o) = self.check()
            && matches!(
                o.kind(),
                K::PredicateActionValid { .. } | K::PredicateBoundaryRestored { .. }
            )
            && matches!(
                self.reason(),
                R::MissingFact | R::Predicate | R::ResourceAuthority
            )
        {
            return R::Predicate.advice();
        }
        if let DiagnosticCheck::Resource(o) = self.check()
            && o.failure().is_none()
        {
            match o.kind() {
                K::LoopInvariantEstablished {
                    back_edge: false, ..
                } => {
                    return Advice::new(
                        T::Loop,
                        "establish the invariant before the loop, including zero iterations",
                    );
                }
                K::LoopInvariantEstablished {
                    back_edge: true, ..
                } => {
                    return Advice::new(
                        T::Loop,
                        "check updates and skipped writes on every back edge against the invariant",
                    );
                }
                K::CheckTrue { .. } => {
                    return Advice::new(
                        T::Local,
                        "keep the assertion and check the values and branch guards that must establish it",
                    );
                }
                K::IndexWithinBounds { .. } | K::SliceIndexWithinBounds { .. } => {
                    return Advice::new(
                        T::Local,
                        "ensure index < length before indexing; correct the index or handle the out-of-range case",
                    );
                }
                _ => (),
            }
        }
        self.reason().advice()
    }
    /// Only intervals that contradict the comparison for every pair, never a sample from
    /// an auxiliary query, a guessed input or a claim of path reachability.
    pub fn bound_conflict(&self) -> Option<BoundConflict> {
        if self.status() != ObligationStatus::Refuted {
            return None;
        }
        let DiagnosticCheck::Resource(o) = self.check() else {
            return None;
        };
        let (left, right, strict) = match o.kind() {
            K::IndexWithinBounds { values, length, .. } => {
                (values, U64Interval::exact(length), true)
            }
            K::SliceIndexWithinBounds {
                values,
                length_values,
                ..
            } => (values, length_values, true),
            K::SliceRangeOrdered {
                start_values,
                end_values,
                ..
            } => (start_values, end_values, false),
            K::SliceRangeWithinBounds {
                end_values,
                length_values,
                ..
            } => (end_values, length_values, false),
            _ => return None,
        };
        (left.lower() > right.upper() || (strict && left.lower() == right.upper())).then_some(
            BoundConflict {
                left,
                right,
                strict,
            },
        )
    }
}
/// The required comparison is `<` if strict and `<=` otherwise.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundConflict {
    pub left: U64Interval,
    pub right: U64Interval,
    pub strict: bool,
}

/// Describes only the supplied revised source, never the original verdict.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct CheckedInsertion<'a> {
    pub offset: usize,
    pub inserted: &'a str,
}
impl VerificationPreview {
    /// Compare two completed single-file reports. Accept exactly one explicit
    /// invariant inserted in the failing function. No discovery or recheck.
    pub fn checked_invariant_insertion<'a>(
        &self,
        diagnostic: usize,
        offset: usize,
        revised: &'a Self,
    ) -> Option<CheckedInsertion<'a>> {
        let d = self.diagnostics()?.get(diagnostic)?;
        let a = self.source_input()?;
        let b = revised.source_input()?;
        if self.outcome() != PreviewOutcome::Unproved
            || !revised.is_checked()
            || !self.trust_report()?.entries().is_empty()
            || !revised.trust_report()?.entries().is_empty()
            || a.is_module_program()
            || b.is_module_program()
            || a.sources().entries().len() != 1
            || b.sources().entries().len() != 1
            || a.logical_name() != b.logical_name()
            || a.source().path() != b.source().path()
            || a.effective() != b.effective()
            || self.config() != revised.config()
        {
            return None;
        }
        let old = a.source().text().ok()?;
        let new = b.source().text().ok()?;
        let end = offset.checked_add(new.len().checked_sub(old.len())?)?;
        let inserted = new.get(offset..end)?;
        if old.get(..offset)? != new.get(..offset)? || old.get(offset..)? != new.get(end..)? {
            return None;
        }
        let unit = revised.validated_unit()?.as_unit();
        let start = offset + inserted.len() - inserted.trim_start().len();
        let stop = offset + inserted.trim_end().len();
        for inv in unit
            .specs
            .loop_invariants()
            .iter()
            .filter(|i| i.function == d.function())
        {
            let VirSpecClauseOrigin::Explicit { origin } = unit.specs.clause(inv.clause)?.origin
            else {
                continue;
            };
            let pos = unit.source_map.source_span_for_origin(origin)?;
            if pos.span.start() == start
                && pos.span.end() == stop
                && revised.locate_vir_span(pos)?.source == b.source_id()
            {
                return Some(CheckedInsertion { offset, inserted });
            }
        }
        None
    }
}
