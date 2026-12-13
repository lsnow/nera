//! Explicit local candidate binding. This records syntactic package choices;
//! the resource adapter replays the theorem and authenticates current authority.
use super::*;
use crate::predicate_logic::auxiliary::{
    Claim, Proof,
    induction::{InductionRule, segment_shape},
};

impl Elaborator {
    pub(in crate::frontend::hir::predicate) fn elaborate_inductive_transform(
        &mut self,
        predicate: HirPredicateId,
        operation: Op,
        goal: &[L],
        helper: &crate::frontend::AstHelperUse,
        span: ByteSpan,
    ) -> Result<HirStatementKind, FrontendFailure> {
        let (bindings, request) = self.select_helper(helper, |id| {
            self.transform_candidate(predicate, operation, goal, helper, span, id)
        })?;
        let function = self.current_function.expect("local action function");
        let mut locals = request.values();
        let mut seen = BTreeSet::new();
        locals.retain(|id| seen.insert(*id));
        let action = self.specs.predicate_actions.len() as u32;
        let scope = self.scopes.last_mut().unwrap();
        scope.inductive_bindings = bindings;
        self.specs.predicate_actions.push(HirPredicateAction {
            id: action,
            predicate,
            function,
            scope: scope.id,
            kind: HirPredicateActionKind::Inductive(request),
            witnesses: Default::default(),
            span,
        });
        Ok(HirStatementKind::Predicate { action, locals })
    }

    fn transform_candidate(
        &self,
        predicate: HirPredicateId,
        operation: Op,
        goal: &[L],
        helper: &crate::frontend::AstHelperUse,
        span: ByteSpan,
        id: usize,
    ) -> Result<(Bindings, Request<HirLocalId, HirLocalId>), FrontendFailure> {
        let bad = || {
            FrontendFailure::unsupported(
                span,
                "local auxiliary application requires a matching private segment rule and closed package candidates",
            )
        };
        let rule = match operation {
            Op::Fold => InductionRule::Concatenate,
            Op::Unfold => InductionRule::Split,
            Op::Finish => return Err(bad()),
        };
        let h = &self.specs.helpers[id];
        if h.definition.module != self.current_module as u32
            || !h.definition.dependencies.is_empty()
            || !matches!(&h.proof, Proof::Induction(p) if p.rule == rule)
            || helper.arguments.len() != h.definition.parameters.len()
        {
            return Err(bad());
        }
        let Some(crate::PredicateBody::Inductive(body)) =
            &self.predicates[predicate.index()].representation
        else {
            return Err(bad());
        };
        let shape = segment_shape(body).ok_or_else(bad)?;
        if goal.len() != body.parameters.len() {
            return Err(bad());
        }
        let parameters = goal
            .iter()
            .zip(&body.parameters)
            .map(|(v, p)| self.inductive_action_local(v, p.ty))
            .collect::<Result<Vec<_>, _>>()?;
        let arguments = helper
            .arguments
            .iter()
            .zip(&h.definition.parameters)
            .map(|(name, ty)| self.inductive_action_name(name, *ty, helper.span))
            .collect::<Result<Vec<_>, _>>()?;
        let (Claim::Spatial(premise), Claim::Spatial(conclusion)) =
            (&h.definition.premise, &h.definition.conclusion)
        else {
            return Err(bad());
        };
        let bind = |s: &crate::predicate_logic::auxiliary::induction::Segment| {
            if s.predicate != predicate.get() {
                return None;
            }
            s.arguments
                .iter()
                .map(|p| arguments.get(*p as usize).copied())
                .collect::<Option<Vec<_>>>()
        };
        let (parts, whole) = match rule {
            InductionRule::Concatenate => (&premise.segments, &conclusion.segments),
            InductionRule::Split => (&conclusion.segments, &premise.segments),
        };
        let ([left, right], [whole]) = (parts.as_slice(), whole.as_slice()) else {
            return Err(bad());
        };
        let (left, right, whole) = (
            bind(left).ok_or_else(bad)?,
            bind(right).ok_or_else(bad)?,
            bind(whole).ok_or_else(bad)?,
        );
        if parameters != whole || self.specs.predicate_actions.len() >= 4096 {
            return Err(bad());
        }
        let mut bindings = self
            .scopes
            .last()
            .ok_or_else(bad)?
            .inductive_bindings
            .clone();
        let (holder, right_holder, steps) = match rule {
            InductionRule::Concatenate => {
                bindings.concatenate(predicate, &left, &right, &whole, &shape)
            }
            InductionRule::Split => bindings.split(predicate, &whole, &left, &right, &shape),
        }
        .map_err(|message| FrontendFailure::unsupported(span, message))?;
        let kind = match rule {
            InductionRule::Concatenate => Kind::Concatenate {
                helper: id as u32,
                arguments,
                left: holder,
                right: right_holder,
                steps,
            },
            InductionRule::Split => Kind::Split {
                helper: id as u32,
                arguments,
                right: right_holder,
                steps,
            },
        };
        let request = Request {
            holder,
            parameters,
            opened: vec![],
            kind,
        };
        Ok((bindings, request))
    }
}
