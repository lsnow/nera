//! Typed, local resource derivations over an immutable checked preview.
//! `check` is check-only: it never calls proposal search or the R3 recorder.
//! This is a bounded observation, not a certificate or a summary authority.
mod check;
pub mod lemma;
pub mod linear;
pub mod physical;
mod propose;
mod source;
#[cfg(test)]
mod tests;

use super::*;
use crate::{
    CompilerVersions, VirLoanId, VirMemoryAccess, VirPredicateBinding, VirPredicateId,
    predicate_logic::LogicBudget,
    verification::VerificationPreview,
    verifier::summary::{self, SummaryBinding, SummaryState},
};
use resource_steps::Token;

pub use check::check;
pub use propose::{project_r3, propose};
pub use source::goal;

/// The predecessor case and arm are not inferred from the destination guard.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Incoming {
    pub block: VirBlockId,
    pub case: usize,
    pub arm: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Phase {
    EntryAction(u32),
    Before,
    Instruction,
    AfterAction(u32),
    Control,
    Exit(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Site {
    pub location: VirLocation,
    pub incoming: Option<Incoming>,
    pub case: usize,
    /// Canonical instruction site, also on its trailing predicate actions.
    pub instance: Option<u64>,
    pub phase: Phase,
}
impl Site {
    pub fn before(self) -> Self {
        Self {
            phase: Phase::Before,
            ..self
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteKind {
    Initialize,
    Write,
    Store,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Write {
    pub kind: WriteKind,
    pub pointer: VirValueId,
    pub value: VirValueId,
    pub access: VirMemoryAccess,
    pub offset: u64,
    pub word: u64,
    pub permission: Token,
}

/// What the real instruction, declaration or return requires. Never a source
/// of physical permissions, even if all the fields of a Token are filled in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Claim {
    Predicate {
        open: bool,
        predicate: VirPredicateId,
        holder: u32,
        bindings: Vec<VirPredicateBinding>,
    },
    Write(Box<Write>),
    Jump(VirBlockId),
    Branch {
        condition: VirValueId,
        arms: [VirBlockId; 2],
    },
    Return {
        values: Vec<VirValueId>,
        loans: BTreeSet<VirLoanId>,
        attached: BTreeSet<AbstractAllocationId>,
        payloads: BTreeSet<AbstractAllocationId>,
    },
}
impl Claim {
    fn weight(&self) -> usize {
        match self {
            Self::Predicate { bindings, .. } => 1 + bindings.len(),
            Self::Return {
                values,
                loans,
                attached,
                payloads,
            } => 1 + values.len() + loans.len() + attached.len() + payloads.len(),
            _ => 1,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Objective {
    pub site: Site,
    pub claim: Claim,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Binding {
    // Includes the validated unit (including declarations), entry, function
    // and full analysis configuration, not a span or diagnostic checksum.
    summary: SummaryBinding,
    versions: CompilerVersions,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Goal {
    binding: Binding,
    entry: VirBlockId,
    objectives: Vec<Objective>,
    instructions: usize,
    exits: usize,
}
impl Goal {
    pub fn objectives(&self) -> &[Objective] {
        &self.objectives
    }
    pub fn versions(&self) -> CompilerVersions {
        self.binding.versions
    }
    /// Bind even a completely hand-written candidate to this program. The
    /// checker must still reconstruct all objectives and validate every use.
    pub fn candidate(&self, terms: Vec<Term>, steps: Vec<Step>) -> Derivation {
        Derivation {
            binding: self.binding.clone(),
            terms,
            steps,
        }
    }
}

/// Pure nodes are shareable within the same raw pre-instruction snapshot.
/// There is intentionally no sort for an owner or a logical duty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    Pointer(VirMemoryAccess),
    Word,
    Equality,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expression {
    Operand(VirValueId),
    Literal(u64),
    Equal(usize, usize),
    Symmetry(usize),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Term {
    pub site: Site,
    pub sort: Sort,
    pub expression: Expression,
}

/// A linear reference is consumed exactly once. A fork produces one
/// continuation per mutually exclusive arm, not two copies of the input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Entry,
    After(usize),
    Arm { step: usize, arm: u8 },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    Open,
    Close,
    Write {
        address: usize,
        value: usize,
        equality: usize,
    },
    Jump,
    Branch,
    Return,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub conclusion: Objective,
    pub input: Input,
    pub rule: Rule,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation<S = Step> {
    binding: Binding,
    pub terms: Vec<Term>,
    pub steps: Vec<S>,
}

/// The dependency record is owned by the judgment, not the editable input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judgment {
    evidence: Derivation,
    instructions: usize,
    exits: usize,
    logic_steps: usize,
}
impl Judgment {
    pub fn terms(&self) -> &[Term] {
        &self.evidence.terms
    }
    pub fn steps(&self) -> &[Step] {
        &self.evidence.steps
    }
    pub fn instructions(&self) -> usize {
        self.instructions
    }
    pub fn exits(&self) -> usize {
        self.exits
    }
    pub fn logic_steps(&self) -> usize {
        self.logic_steps
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage {
    Goal,
    Proposal,
    Pure,
    Linear,
    Finish,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Reference,
    Scope,
    Type,
    Operand,
    False,
    Unused,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Unchecked,
    Unsupported,
    Binding,
    Transfer(VirLocation),
    Projection(usize),
    Budget(Stage),
    Term { index: usize, reason: Reason },
    Missing(Site),
    Unexpected(usize),
    Site { step: usize, expected: Site },
    Conclusion(usize),
    Input(usize),
    Rule(usize),
    Premise { step: usize, reason: Reason },
}
use Failure as E;
fn spend(b: &mut LogicBudget, stage: Stage, units: usize) -> Result<(), E> {
    b.charge(units).map_err(|_| E::Budget(stage))
}
