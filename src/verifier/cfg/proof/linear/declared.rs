//! Mandatory source-backed linear proof. No user-supplied heap or premises.
//! The same verifier accepts complete explicit evidence or tries bounded search.
use super::*;
use crate::{
    ResolvedVirUnit, VirAbiSignature, VirConstant, VirFunction, VirOriginId, VirTerminator,
    VirUnit, VirValue,
    predicate_logic::protocol::{Operation, Role},
    verifier::{
        CfgAnalysisConfig, FunctionVerification, ProgramVerification, VerificationError,
        proof as ir,
        summary::{SummaryRegistry, SummaryState},
    },
    vir::protocol::Declaration,
};
mod body;
mod caller;
mod replay;
mod search;
type Contract = Operation<VirFunctionId, VirOriginId>;
type Checks = BTreeMap<VirFunctionId, FunctionVerification>;
type Key = (VirBlockId, usize);
struct Environment<'a> {
    contracts: &'a ir::InstantiatedContracts,
    registry: &'a SummaryRegistry,
    config: CfgAnalysisConfig,
}

/// The target ordinal is in the frozen target, not the predecessor. These
/// are witnesses for SSA transport, never new permissions or issuances.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub from: ir::Incoming,
    pub step: usize,
    pub to: (VirBlockId, usize),
    pub owners: Vec<(Id, PredicateBinding)>,
    pub moves: Vec<(Place, Place)>,
}
struct Route {
    key: Key,
    steps: std::ops::Range<usize>,
    edges: std::ops::Range<usize>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tail {
    pub location: VirLocation,
    pub case: usize,
    pub instance: u64,
    pub arg: VirValueId,
    pub returned: VirValueId,
}
struct Graph {
    binders: BTreeMap<Key, usize>,
    tails: Vec<Tail>,
    prefix: ir::Goal,
    slots: Vec<Slot>,
    events: Vec<Event>,
    objectives: Vec<Objective>,
    routes: Vec<Route>,
    edges: Vec<Edge>,
    dead: Vec<ir::Incoming>,
    exits: usize,
}
/// A cut binds the current revision, not a predecessor's historical number.
/// The two ranges are disjoint since every step costs at least one unit.
fn revision(start: usize) -> usize {
    crate::predicate_logic::MAX_SUBSTITUTION_NODES + start
}

/// Complete, editable, untrusted. No missing part is filled by search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Guidance {
    pub prefix: ir::Derivation,
    pub tails: Vec<Tail>,
    pub steps: Vec<Step>,
    pub edges: Vec<Edge>,
}
/// Editable questions for a manual proof. No state, rule or initial context
/// supplied through this object is ever used by the production checker.
#[derive(Clone, Debug)]
pub struct Questions {
    pub prefix: ir::Goal,
    pub objectives: Vec<Objective>,
    pub edges: Vec<Edge>,
    pub tails: Vec<Tail>,
    pub revisions: BTreeMap<(VirBlockId, usize), usize>,
}
pub fn questions(
    program: &ResolvedVirUnit<'_>,
    config: CfgAnalysisConfig,
    b: &mut LogicBudget,
) -> Result<Questions, VerificationError> {
    let p = program
        .as_unit()
        .specs
        .protocol
        .as_ref()
        .ok_or(VerificationError::ContractInstantiation)?;
    let pending = crate::verifier::verify::analyze(program, config)?;
    let (g, _) = prepare(program, &pending, p, config, b)?;
    Ok(Questions {
        prefix: g.prefix,
        objectives: g.objectives,
        edges: g.edges,
        tails: g.tails,
        revisions: g.binders,
    })
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    exits: Vec<VirLocation>,
    calls: Judgment,
    tails: Vec<Tail>,
    prefix: ir::Judgment,
    edges: Vec<Edge>,
    dead: Vec<ir::Incoming>,
    search: Option<usize>,
}
impl Report {
    pub fn implementation_exits(&self) -> &[VirLocation] {
        &self.exits
    }
    pub fn judgment(&self) -> &Judgment {
        &self.calls
    }
    pub fn prefix(&self) -> &ir::Judgment {
        &self.prefix
    }
    pub fn tails(&self) -> &[Tail] {
        &self.tails
    }
    pub fn edges(&self) -> &[Edge] {
        &self.edges
    }
    pub fn unreachable_arms(&self) -> &[ir::Incoming] {
        &self.dead
    }
    pub fn search_steps(&self) -> Option<usize> {
        self.search
    }
    pub fn guidance(&self) -> Guidance {
        Guidance {
            prefix: self.prefix.evidence.clone(),
            tails: self.tails.clone(),
            steps: self.calls.steps().to_vec(),
            edges: self.edges.clone(),
        }
    }
}
/// This runs the entire production path again, not a check on a preview.
pub fn verify_with_guidance(
    program: &ResolvedVirUnit<'_>,
    config: CfgAnalysisConfig,
    guidance: &Guidance,
    b: &mut LogicBudget,
) -> Result<ProgramVerification, VerificationError> {
    if program.as_unit().specs.protocol.is_none() {
        return Err(VerificationError::ContractInstantiation);
    }
    crate::verifier::verify::verify_using(program, config, Some(guidance), b)
}

fn prepare(
    program: &ResolvedVirUnit<'_>,
    pending: &crate::verifier::verify::Pending,
    p: &Declaration,
    config: CfgAnalysisConfig,
    b: &mut LogicBudget,
) -> Result<(Graph, Vec<VirLocation>), VerificationError> {
    let (exits, tails) = implementations(program, pending, p, b)?;
    let checks = &pending.functions;
    let unit = program.as_unit();
    let fail = |error| VerificationError::Protocol {
        function: unit.runtime.entry,
        origin: p.origin,
        error,
    };
    let env = Environment {
        config,
        registry: &pending.summaries,
        contracts: &pending.contracts,
    };
    let mut g = caller::recover(program, checks, p, &env, b).map_err(fail)?;
    g.tails = tails;
    Ok((g, exits))
}

fn implementations(
    program: &ResolvedVirUnit<'_>,
    pending: &crate::verifier::verify::Pending,
    p: &Declaration,
    b: &mut LogicBudget,
) -> Result<(Vec<VirLocation>, Vec<Tail>), VerificationError> {
    let checks = &pending.functions;
    let unit = program.as_unit();
    let mut exits = vec![];
    let mut tails = vec![];
    for f in &unit.runtime.functions {
        let proof = &checks[&f.id];
        let op = p.operations.iter().find(|op| op.function == f.id);
        let fail = |error| VerificationError::Protocol {
            function: f.id,
            origin: op.map_or(p.origin, |op| op.origin),
            error,
        };
        if !proof.is_verified()
            || proof.summary().state != SummaryState::Closed
            || !proof.summary().audit_complete
            || proof
                .summary()
                .recursion
                .as_ref()
                .is_some_and(|r| !r.final_recheck)
        {
            return Err(fail(E::Unsupported));
        }
        if let Some(op) = op {
            tails.extend(body::check(program, f, p, op, proof, &mut exits, b).map_err(fail)?);
        }
    }
    Ok((exits, tails))
}
pub(in crate::verifier) fn verify(
    program: &ResolvedVirUnit<'_>,
    pending: &crate::verifier::verify::Pending,
    config: CfgAnalysisConfig,
    explicit: Option<&Guidance>,
    b: &mut LogicBudget,
) -> Result<Option<Report>, VerificationError> {
    let unit = program.as_unit();
    let Some(p) = unit.specs.protocol.as_ref() else {
        return Ok(None);
    };
    // A provider anchor is a real operation, not an application. Check every
    // implementation, but never invent a caller or issue an application proof.
    if p.operations.len() == unit.runtime.functions.len() {
        if explicit.is_some() || program.application_entry().is_some() {
            return Err(VerificationError::ContractInstantiation);
        }
        implementations(program, pending, p, b)?;
        return Ok(None);
    }
    let start = b.remaining();
    let (g, exits) = prepare(program, pending, p, config, b)?;
    let fail = |error| VerificationError::Protocol {
        function: unit.runtime.entry,
        origin: p.origin,
        error,
    };
    let generated;
    let (guide, search) = if let Some(g) = explicit {
        (g, None)
    } else {
        let mut budget = LogicBudget::default();
        let available = budget.remaining();
        generated = search::propose(&g, &mut budget).map_err(fail)?;
        (&generated, Some(available - budget.remaining()))
    };
    let (prefix, calls) = replay::check(&g, guide, start, b).map_err(fail)?;
    Ok(Some(Report {
        exits,
        calls,
        prefix,
        edges: guide.edges.clone(),
        tails: guide.tails.clone(),
        dead: g.dead,
        search,
    }))
}

#[test]
fn last_charge_before_publication_cannot_leave_a_partial_local_report() {
    for text in [
        include_str!("../../../../../tests/support/source-protocol.nera"),
        include_str!("../../../../../tests/support/protocol-loop.nera"),
    ] {
        let source = crate::SourceFile::from_text("local.nera", text);
        let v = crate::verification::verify_source(&source, Default::default());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let proof = v.verification().unwrap();
        let report = proof.local_protocol().unwrap();
        let pending = crate::verifier::verify::analyze(&unit, Default::default()).unwrap();
        let p = unit.as_unit().specs.protocol.as_ref().unwrap();
        let (g, _) = prepare(
            &unit,
            &pending,
            p,
            Default::default(),
            &mut LogicBudget::default(),
        )
        .unwrap();
        let propose = |extra| {
            let mut b = LogicBudget::default();
            b.charge(b.remaining() - report.search_steps().unwrap() + extra)
                .unwrap();
            search::propose(&g, &mut b)
        };
        assert_eq!(propose(0).unwrap(), report.guidance());
        assert_eq!(propose(1), Err(E::Budget));
        let repeat = |extra| {
            let mut b = LogicBudget::default();
            b.charge(b.remaining() - report.judgment().logic_steps() + extra)
                .unwrap();
            let result =
                crate::verifier::verify::verify_using(&unit, Default::default(), None, &mut b);
            assert_eq!(b.remaining(), 0);
            result
        };
        assert!(matches!(
            repeat(1),
            Err(VerificationError::Protocol {
                error: Failure::Budget,
                ..
            })
        ));
        assert_eq!(repeat(0).unwrap().local_protocol(), Some(report));
    }
}
