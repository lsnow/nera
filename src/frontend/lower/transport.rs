//! Demand-driven owner transport. The plan is block-local, uses typed
//! carriers (not pointer equality), and emits ordinary checked instructions.
use super::*;
use crate::{
    HirPredicateActionKind as H, InductivePredicateActionKind as Action,
    InductivePredicateCarrier as Carrier,
};
use HirStatementKind as S;

type Positions = Vec<(u32, Option<HirLocalId>)>;
type Chain = BTreeMap<(crate::HirPredicateId, u32), Carrier<HirLocalId>>;
#[derive(Default)]
pub(super) struct Plan {
    // Complete constructor edges survive unrelated scalar definitions.
    // Any explicit transport or unaccounted effect ends this candidate group.
    chain: Chain,
    groups: BTreeMap<HirLocalId, Positions>,
    packed: BTreeSet<HirLocalId>,
}

fn direct(value: &HirExpression) -> Option<HirLocalId> {
    let HirExpressionKind::Read {
        place,
        mode: HirUseMode::Move,
    } = &value.kind
    else {
        return None;
    };
    let HirPlaceBase::Local(id) = place.base;
    place.projections.is_empty().then_some(id)
}

// Shared with actual tail lowering. Literal definitions do not consume the
// recovered child and are still emitted at their original sites.
pub(super) fn tail_steps<'s>(
    statements: &'s [HirStatement],
    locals: &[crate::HirLocal],
) -> Option<[&'s HirStatement; 3]> {
    let (ret, prior) = statements.split_last()?;
    let mut steps = prior.iter().rev().filter(|s| !s.transport_literal(locals));
    let release = steps.next()?;
    let take = steps.next()?;
    Some([take, release, ret])
}

// A requires-clause alone does not distinguish a one-head consumer
// (the caller retains the rest) from a whole-segment consumer. Look for
// the actual tail demand; VIR independently checks the complete cut.
fn demands_segment(hir: &HirProgram, callee: crate::HirFunctionId, slot: u32) -> bool {
    struct Demand<'a> {
        locals: &'a [crate::HirLocal],
        callee: crate::HirFunctionId,
        root: HirLocalId,
        slot: usize,
        found: bool,
    }
    impl<'h> HirVisitor<'h> for Demand<'_> {
        fn visit_block(&mut self, block: &'h HirBlock) {
            if let Some([take, release, ret]) = tail_steps(&block.statements, self.locals)
                && let S::DetachOwner { parent, local, .. } = take.kind
                && parent == self.root
                && matches!(release.kind,S::Free{pointer} if pointer==parent)
                && let S::Return { value: Some(value) } = &ret.kind
                && let HirExpressionKind::Call(call) = &value.kind
                && call.callee == self.callee
                && call.arguments.get(self.slot).and_then(direct) == Some(local)
            {
                self.found = true;
            } else if !self.found {
                crate::frontend::hir::visit::walk_block(self, block);
            }
        }
    }
    let Some(body) = hir.function_by_id(callee).and_then(|f| f.body()) else {
        return false;
    };
    let Some(&root) = body.parameters.get(slot as usize) else {
        return false;
    };
    let mut demand = Demand {
        locals: &body.locals,
        callee,
        root,
        slot: slot as usize,
        found: false,
    };
    demand.visit_block(&body.root);
    demand.found
}

impl Plan {
    pub(super) fn before(
        &mut self,
        lower: &mut Lowerer<'_>,
        statement: &HirStatement,
    ) -> Result<(), FrontendFailure> {
        let span = statement.span;
        // Hand off a rebuilt package, preserving its local descent bindings
        // across a reader. Only the single consuming argument is evaluated
        // here; intervening observations are not transport candidates.
        if let S::Let { local, value } = &statement.kind
            && let HirExpressionKind::Call(call) = &value.kind
            && let Some(source) = call.arguments.first().and_then(direct)
            && let Some(children) = self.groups.remove(&source)
        {
            if !self.packed.remove(&source) {
                Self::pack(lower, source, &children, span)?;
            }
            if matches!(lower.hir.type_kind(value.ty), Some(HirTypeKind::Own { .. })) {
                self.groups.insert(*local, children);
                self.packed.insert(*local);
            }
        }
        // A constructor call and each direct slot recovery already bring
        // a complete package. Their children have no prior local bindings.
        if let S::Let { local, value } = &statement.kind
            && matches!(value.kind, HirExpressionKind::Call(_))
            && matches!(lower.hir.type_kind(value.ty), Some(HirTypeKind::Own { .. }))
            && lower
                .hir
                .specs()
                .predicate_actions
                .iter()
                .any(|a| matches!(a.kind, H::Compose { .. }))
        {
            self.groups.entry(*local).or_default();
        }
        if let S::DetachOwner { parent, local, .. } = &statement.kind
            && self.groups.contains_key(parent)
        {
            self.groups.insert(*local, vec![]);
        }
        // Pack each root before moving it to the real typed result buffer.
        if let S::Return {
            value:
                Some(HirExpression {
                    kind: HirExpressionKind::StructConstructor { fields },
                    ..
                }),
        } = &statement.kind
        {
            for field in fields {
                if let Some(id) = direct(&field.value)
                    && let Some(edges) = self.groups.get(&id)
                    && self.packed.insert(id)
                {
                    Self::pack(lower, id, edges, span)?;
                }
            }
        }
        if let S::Return { value: Some(v) } = &statement.kind
            && let Some(id) = direct(v)
            && let Some(edges) = self.groups.get(&id)
            && self.packed.insert(id)
        {
            Self::pack(lower, id, edges, span)?;
        }
        // Trace a candidate back through named loads and whole shared views.
        // The verifier separately records the actual field and generation.
        if !self.groups.is_empty()
            && let S::Let { local, value } = &statement.kind
        {
            let place = match &value.kind {
                HirExpressionKind::Read { place, .. } if matches!(place.projections.as_slice(),[_,f] if matches!(f.kind,HirProjectionKind::Field{..})) => {
                    Some(place)
                }
                HirExpressionKind::Borrow { place, .. } if place.projections.len() == 1 => {
                    Some(place)
                }
                _ => None,
            };
            if let Some(place) = place {
                let HirPlaceBase::Local(base) = place.base;
                let root = lower.descent_roots.get(&base).copied().unwrap_or(base);
                if self.groups.contains_key(&root) {
                    lower.descent_roots.insert(*local, root);
                }
            }
        }
        if let S::Let { local, value } = &statement.kind
            && let Some(source) = direct(value)
            && let Some(children) = self.groups.remove(&source)
        {
            // A local move is a single-root handoff, just like nesting.
            // The destination keeps the same children and physical slots.
            if !self.packed.remove(&source) {
                Self::pack(lower, source, &children, span)?;
            }
            self.groups.insert(*local, children);
            self.packed.insert(*local);
        }
        if let S::Predicate { action, .. } = statement.kind {
            let a = &lower.hir.specs().predicate_actions[action as usize];
            match &a.kind {
                H::Inductive(crate::InductivePredicateAction {
                    holder,
                    kind: Action::Fold { carrier, .. },
                    ..
                }) => {
                    self.chain.insert((a.predicate, *holder), *carrier);
                    return Ok(());
                }
                H::Compose {
                    open,
                    head,
                    positions,
                    ..
                } => return self.compose(lower, *open, *head, positions, span),
                _ => {}
            }
        }
        if self.chain.is_empty()
            || lower
                .function
                .body()
                .is_some_and(|b| statement.transport_literal(&b.locals))
        {
            return Ok(());
        }
        let chain = std::mem::take(&mut self.chain);
        let (value, returns) = match &statement.kind {
            S::Return { value: Some(value) } => (value, true),
            S::Let { value, .. } => (value, false),
            _ => return Ok(()),
        };
        let mut demands = Vec::new();
        if let HirExpressionKind::Call(call) = &value.kind {
            // Transport precedes call lowering. Never move a child ahead of
            // an address observation, a field read or another call.
            if !call.arguments.iter().all(|v| match &v.kind {
                HirExpressionKind::Read { place, .. } => place.projections.is_empty(),
                HirExpressionKind::NullPointer => true,
                _ => false,
            }) {
                return Ok(());
            }
            for i in &lower.hir.specs().predicate_interfaces {
                if i.function == call.callee
                    && !i.ensures
                    && let [slot] = i.parameters.as_slice()
                    && let Some(id) = call.arguments.get(*slot as usize).and_then(direct)
                    && demands_segment(lower.hir, call.callee, *slot)
                {
                    demands.push((Some(i.predicate), id));
                }
            }
        } else if returns
            && lower.function.signature.parameters.is_empty()
            && matches!(lower.hir.type_kind(value.ty), Some(HirTypeKind::Own { .. }))
            && let Some(id) = direct(value)
        {
            demands.push((None, id));
        }
        let [(predicate, root)] = demands.as_slice() else {
            return Ok(());
        };
        Self::deliver(lower, &chain, *predicate, *root, span)
    }

    fn deliver(
        lower: &mut Lowerer<'_>,
        chain: &Chain,
        predicate: Option<crate::HirPredicateId>,
        root: HirLocalId,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        let mut roots = chain.iter().filter(|((p, _), c)| {
            predicate.is_none_or(|id| id == *p) && matches!(c,Carrier::Step{head,..} if *head==root)
        });
        let Some((&(p, mut holder), _)) = roots.next() else {
            return Ok(());
        };
        if roots.next().is_some() {
            return Err(FrontendFailure::unsupported(
                span,
                "ambiguous owner delivery",
            ));
        }
        let mut seen = BTreeSet::new();
        let mut owners = Vec::new();
        loop {
            match chain.get(&(p, holder)) {
                Some(Carrier::Base) => break,
                Some(&Carrier::Step { head, tail }) if seen.insert(head) => {
                    owners.push(head);
                    holder = tail;
                }
                _ => return Ok(()), // no complete proposal; the consumer still checks delivery
            }
        }
        for pair in owners.windows(2).rev() {
            lower.attach(pair[0], pair[1], None, span)?;
        }
        Ok(())
    }

    fn pack(
        lower: &mut Lowerer<'_>,
        root: HirLocalId,
        edges: &Positions,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        for &(field, descendant) in edges {
            if let Some(id) = descendant {
                lower.attach(root, id, Some(field), span)?;
            }
        }
        Ok(())
    }

    fn compose(
        &mut self,
        lower: &mut Lowerer<'_>,
        open: bool,
        head: HirLocalId,
        positions: &Positions,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        if open {
            let local = self
                .groups
                .remove(&head)
                .is_some_and(|edges| !edges.is_empty());
            if self.packed.remove(&head) && local {
                for &(field, child) in positions {
                    if let Some(child) = child {
                        lower.recover_position(head, field, child, span)?;
                    }
                }
            }
        } else {
            // A root is local until it becomes somebody else's child. Only
            // then must *its* direct nonempty slots be complete.
            for &(_, target) in positions {
                if let Some(child) = target
                    && let Some(edges) = self.groups.get(&child)
                    && self.packed.insert(child)
                {
                    Self::pack(lower, child, edges, span)?;
                }
            }
            self.groups.insert(head, positions.clone());
        }
        Ok(())
    }
}

impl Lowerer<'_> {
    pub(super) fn attach(
        &mut self,
        parent: HirLocalId,
        child: HirLocalId,
        field: Option<u32>,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        let owner = |id| {
            self.lookup_local(id, span)?
                .permission
                .ok_or_else(|| invalid_hir(span))
        };
        let parent = owner(parent)?;
        let token = owner(child)?;
        self.emit(
            match field {
                None => VirInstruction::PermissionAttach {
                    parent,
                    child: token,
                },
                Some(field) => VirInstruction::PermissionAttachAt {
                    parent,
                    field,
                    child: token,
                },
            },
            span,
        )?;
        self.set_local_drop_flag(child, false, span)
    }

    fn recover_position(
        &mut self,
        parent: HirLocalId,
        field: u32,
        child: HirLocalId,
        span: ByteSpan,
    ) -> Result<(), FrontendFailure> {
        let parent = self
            .lookup_local(parent, span)?
            .permission
            .ok_or_else(|| invalid_hir(span))?;
        let mut value = self.lookup_local(child, span)?;
        let result = self.fresh_value(VirType::Permission, span)?;
        self.emit(
            VirInstruction::PermissionDetachAt {
                parent,
                field,
                pointer: value.value,
                result,
            },
            span,
        )?;
        value.permission = Some(result.id);
        value.drop_flag = Some(self.lower_generated_drop_flag(true, span)?);
        self.environment.reassign(child, value, span)
    }
}
