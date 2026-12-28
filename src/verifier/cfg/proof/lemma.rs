//! One scoped application rule for reusable equations and spatial sequents.
//! Only the declaration proofs are shared. Each physical application has to
//! consume its own inputs and reauthenticate its complete frame.
use super::{
    Binding, CompilerVersions, LogicBudget, SummaryState, VerificationPreview, VirFunctionId,
    VirLocation,
};
use crate::{
    VirValue,
    predicate_logic::{
        LogicError,
        lemmas::{self, Apply, Conclusion, Guard, Op, Package, Sort, Statement},
        models::sequence,
    },
    verifier::inductive::{
        InductiveCheckError, InductiveInstanceId,
        transform::{Concatenation, PackageSelection},
    },
};
use std::collections::BTreeSet;
mod induction;
mod model;
mod search;
mod spatial;
pub use induction::Induction;
pub use search::{Proposal, propose, propose_unique};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Declaration {
    Equation(Statement),
    /// Index in the bound unit's actual declarations, not a proof flag.
    Spatial(u32),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    Equation(lemmas::Proof),
    Spatial { induction: Induction, order: Apply },
}
/// A pure model argument is never a source of a physical identity. Opaque
/// keys may alias. Only the program supplies Word and Address arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Object(u64),
    Set(BTreeSet<u64>),
    Key(Option<u64>),
    Value,
    Map,
    Seq,
    /// Concrete preorder for the independent interpretation (None is a tip).
    Tree(Vec<Option<u64>>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    pub arguments: Vec<Value>,
    pub guards: Vec<Guard>,
    pub equation: [lemmas::Expr; 2],
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Spec {
    pub library: Vec<Declaration>,
    pub models: Vec<Model>,
    pub additions: Vec<VirLocation>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Flow {
    pub site: VirLocation,
    pub case: usize,
    pub instance: u64,
    pub helper: u32,
    pub arguments: Vec<VirValue>,
    pub consume: [PackageSelection; 2],
    pub boundary: InductiveInstanceId,
    pub produce: PackageSelection,
    pub frame: Vec<PackageSelection>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub application: Apply,
    pub flow: Option<Flow>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    spec: Spec,
    pub bodies: Vec<Body>,
    pub proof: super::Derivation<Step>,
}
#[derive(Clone, Debug)]
pub struct Goal {
    binding: Binding,
    spec: Spec,
    library: Vec<Statement>,
    targets: Vec<(Statement, Option<Flow>)>,
}
impl Goal {
    pub fn targets(&self) -> &[(Statement, Option<Flow>)] {
        &self.targets
    }
    pub fn candidate(&self, bodies: Vec<Body>, steps: Vec<Step>) -> Derivation {
        Derivation {
            spec: self.spec.clone(),
            bodies,
            proof: super::Derivation {
                binding: self.binding.clone(),
                terms: vec![],
                steps,
            },
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Judgment {
    evidence: Derivation,
    products: Vec<Concatenation>,
    logic_steps: usize,
}
impl Judgment {
    pub fn evidence(&self) -> &Derivation {
        &self.evidence
    }
    pub fn products(&self) -> &[Concatenation] {
        &self.products
    }
    pub fn logic_steps(&self) -> usize {
        self.logic_steps
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Unchecked,
    Unsupported,
    Binding,
    Budget,
    Coverage,
    Schema,
    Pure,
    Model(usize, LogicError),
    Declaration(usize, LogicError),
    Application(usize, LogicError),
    /// Supply the declaration (None) or distinguish the indicated formal.
    Ambiguous {
        target: usize,
        argument: Option<usize>,
    },
    Physical(usize, InductiveCheckError),
    Flow(usize),
    Site(VirLocation),
}
use Failure as E;
fn charge(b: &mut LogicBudget, n: usize) -> Result<(), E> {
    b.charge(n).map_err(|_| E::Budget)
}
fn logic(error: LogicError, at: impl FnOnce(LogicError) -> E) -> E {
    if error == LogicError::Budget {
        E::Budget
    } else {
        at(error)
    }
}

/// The independent demand supplies only typed equations, model values and
/// addition sites. All observed concatenation uses are mandatory.
pub fn goal(
    v: &VerificationPreview,
    f: VirFunctionId,
    spec: &Spec,
    b: &mut LogicBudget,
) -> Result<Goal, E> {
    charge(
        b,
        1 + spec.library.len() + spec.models.len() + spec.additions.len(),
    )?;
    let report = v.verification().ok_or(E::Unchecked)?;
    let body = report.functions().get(&f).ok_or(E::Unsupported)?;
    if !v.is_checked()
        || !body.is_verified()
        || !report.trust_report().entries().is_empty()
        || body.summary().state != SummaryState::Closed
        || !body.summary().audit_complete
    {
        return Err(E::Unchecked);
    }
    let binding = Binding {
        summary: body.summary().binding.clone(),
        versions: CompilerVersions::CURRENT,
    };
    let unit = v.validated_unit().ok_or(E::Unchecked)?.as_unit();
    let mut library = vec![];
    for (i, item) in spec.library.iter().enumerate() {
        let d = match item {
            Declaration::Equation(d) if matches!(d.conclusion, Conclusion::Equal(_)) => {
                d.validate(b)
                    .map_err(|e| logic(e, |r| E::Declaration(i, r)))?;
                d.clone()
            }
            Declaration::Spatial(helper) => spatial::statement(unit, *helper, b)?,
            _ => return Err(E::Schema),
        };
        library.push(d);
    }
    let mut targets = Vec::new();
    for (i, m) in spec.models.iter().enumerate() {
        let q = model::question(m, b).map_err(|e| logic(e, |r| E::Model(i, r)))?;
        targets.push((q, None));
    }
    let mut seen = BTreeSet::new();
    for &site in &spec.additions {
        if site.function() != f || !seen.insert(site) {
            return Err(E::Site(site));
        }
        crate::verification::arithmetic::addition(v, site, b)
            .map_err(|e| logic(e, |r| E::Model(targets.len(), r)))?;
        targets.push((model::addition(), None));
    }
    for route in spatial::routes(v, f, b)? {
        let q = spatial::statement(unit, route.helper, b)?;
        targets.push((q, Some(route)));
    }
    if targets.is_empty() {
        return Err(E::Coverage);
    }
    Ok(Goal {
        binding,
        spec: spec.clone(),
        library,
        targets,
    })
}

/// Check the complete library, including unused branches. Dependencies point
/// strictly backwards. No search occurs on this path.
pub fn check(
    v: &VerificationPreview,
    f: VirFunctionId,
    spec: &Spec,
    d: &Derivation,
    b: &mut LogicBudget,
) -> Result<Judgment, E> {
    let start = b.remaining();
    let g = goal(v, f, spec, b)?;
    if d.spec != g.spec || d.proof.binding != g.binding {
        return Err(E::Binding);
    }
    if !d.proof.terms.is_empty() {
        return Err(E::Pure);
    }
    if d.bodies.len() != g.library.len() || d.proof.steps.len() != g.targets.len() {
        return Err(E::Coverage);
    }
    let mut orders = vec![];
    let mut prefix = lemmas::Prefix::new(&g.library);
    for (i, (statement, body)) in g.library.iter().zip(&d.bodies).enumerate() {
        let fail = |e| logic(e, |r| E::Declaration(i, r));
        orders.push(match (body, &spec.library[i]) {
            (Body::Equation(p), Declaration::Equation(_)) => {
                prefix.advance(Some(p), b).map_err(fail)?;
                None
            }
            (Body::Spatial { induction, order }, Declaration::Spatial(id)) => {
                let field = spatial::child(v, *id, induction.on, b)?;
                induction.replay(statement, field, b).map_err(fail)?;
                let law = sequence::Associative::from_prefix(&prefix, order, b).map_err(fail)?;
                prefix.advance(None, b).map_err(fail)?;
                Some(law)
            }
            _ => return Err(E::Schema),
        });
    }
    let mut products = vec![];
    for (i, ((target, required), step)) in g.targets.iter().zip(&d.proof.steps).enumerate() {
        let a = &step.application;
        let post = a
            .bind(&g.library, &target.parameters, &target.requires, b)
            .map_err(|e| logic(e, |r| E::Application(i, r)))?;
        if post != target.conclusion {
            return Err(E::Application(i, LogicError::Unproved));
        }
        match (required, &step.flow) {
            (None, None) => (),
            (Some(w), Some(flow)) => {
                charge(b, flow.frame.len() + flow.arguments.len() + 1)?;
                if spec.library[a.lemma] != Declaration::Spatial(w.helper)
                    || a.arguments.iter().copied().ne(0..w.arguments.len())
                    || !spatial::matches(w, flow)
                {
                    return Err(E::Flow(i));
                }
                let law = orders[a.lemma].ok_or(E::Schema)?;
                products.push(spatial::apply(v, flow, law, i, b)?);
            }
            _ => return Err(E::Flow(i)),
        }
    }
    charge(b, 1)?;
    Ok(Judgment {
        evidence: d.clone(),
        products,
        logic_steps: start - b.remaining(),
    })
}
