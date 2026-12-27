//! Candidate selection, never permission creation. Only the verifier can tie
//! these source coordinates to a live constructor and its original token.
mod flow;
mod guarded;
use super::*;
use crate::predicate_logic::inductive::InductiveTerm;
use crate::{InductivePredicateActionKind as Action, InductivePredicateCarrier as Carrier};
pub(super) use guarded::Demand;
use predicate::inductive::SourceSchema;

pub(super) struct Tail {
    parent: HirLocalId,
    pointer: HirLocalId,
    argument: usize,
}

fn field(place: &HirPlace) -> Option<(HirLocalId, HirFieldId)> {
    let HirPlaceBase::Local(id) = place.base;
    let [deref, member] = place.projections.as_slice() else {
        return None;
    };
    let HirProjectionKind::Field { field } = member.kind else {
        return None;
    };
    matches!(deref.kind, HirProjectionKind::Dereference).then_some((id, field))
}

impl Elaborator {
    // A recursive non-tail consumer can demand one direct child at a time.
    // This is only a candidate: neither the guard nor the raw load grants it.
    fn position_candidate(
        &self,
        prefix: &[HirStatement],
        condition: &AstExpression,
        call: &AstExpression,
    ) -> Option<Tail> {
        use AstExpressionKind as E;
        let E::Call {
            callee, arguments, ..
        } = &call.kind
        else {
            return None;
        };
        let function = self.current_function?;
        let [arg] = arguments.as_slice() else {
            return None;
        };
        if self.function_names.get(&self.key(callee)) != Some(&function) {
            return None;
        }
        let [decl] = self.predicates.as_slice() else {
            return None;
        };
        let crate::PredicateBody::Inductive(body) = decl.representation.as_ref()? else {
            return None;
        };
        if body.step.children.len() < 2 {
            return None;
        }
        let test = self.transport_test(prefix, condition)?;
        let pointer = self.named_operand(arg)?;
        let nil = test.other(pointer)?;
        // Siblings may already have been loaded or consumed on their own
        // guarded paths. Follow this call's operand, never the latest load.
        let HirExpressionKind::Read { place, .. } = self.definition(prefix, pointer)? else {
            return None;
        };
        let (parent, member) = field(place)?;
        if test.equal
            || prefix.iter().any(|s| {
                matches!(
                    s.kind,
                    HirStatementKind::AttachOwner { .. } | HirStatementKind::DetachOwner { .. }
                )
            })
            || parent.index() != 0
            || !matches!(
                self.definition(prefix, nil)?,
                HirExpressionKind::NullPointer
            )
        {
            return None;
        }
        let positions = body
            .validate_positions(&SourceSchema(self), &mut Default::default(), false)
            .ok()?;
        let HirTypeKind::Struct { fields } = &self.types[positions.first()?.pointee.index()].kind
        else {
            return None;
        };
        positions
            .iter()
            .any(|p| fields.get(p.child_field as usize) == Some(&member))
            .then_some(Tail {
                parent,
                pointer,
                argument: 0,
            })
    }

    // The single-link case instead transfers the child in a tail jump.
    // Neither form is a general ptr -> Own conversion.
    pub(super) fn tail_candidate(
        &self,
        prefix: &[HirStatement],
        next: &AstStatement,
    ) -> Option<Tail> {
        use AstExpressionKind as E;
        use AstStatementKind as S;
        let S::If {
            condition,
            then_block,
            ..
        } = &next.kind
        else {
            return None;
        };
        let (ret, steps) = then_block.statements.split_last()?;
        if let S::Let { value, .. } = &ret.kind {
            self.anchors::<0>(steps)?;
            return self.position_candidate(prefix, condition, value);
        }
        let [index] = self.anchors(steps)?;
        let release = &steps[index];
        let S::Free { pointer: owner } = &release.kind else {
            return None;
        };
        let S::Return { value: Some(call) } = &ret.kind else {
            return None;
        };
        let E::Call {
            callee, arguments, ..
        } = &call.kind
        else {
            return None;
        };
        let function = self.current_function?;
        if self.function_names.get(&self.key(callee)) != Some(&function) {
            return None;
        }
        let test = self.transport_test(prefix, condition)?;
        let mut relevant = prefix
            .iter()
            .rev()
            .filter(|s| !s.transport_literal(&self.locals) && !test.defines(s));
        let load = relevant.next()?;
        let open = relevant.next()?;
        let HirStatementKind::Predicate { action, .. } = open.kind else {
            return None;
        };
        let request = self.specs.predicate_actions.get(action as usize)?;
        let HirPredicateActionKind::Inductive(r) = &request.kind else {
            return None;
        };
        let Action::Unfold {
            carrier: Carrier::Opaque { head: parent, .. },
            ..
        } = r.kind
        else {
            return None;
        };
        let HirStatementKind::Let {
            local: pointer,
            value,
        } = &load.kind
        else {
            return None;
        };
        let HirExpressionKind::Read { place, .. } = &value.kind else {
            return None;
        };
        let (base, member) = field(place)?;
        let crate::PredicateBody::Inductive(body) = self.predicates[request.predicate.index()]
            .representation
            .as_ref()?
        else {
            return None;
        };
        let shape = body
            .validate(&SourceSchema(self), &mut Default::default())
            .ok()?;
        let InductiveTerm::Parameter(end) = shape.endpoint else {
            return None;
        };
        let HirTypeKind::Struct { fields } = &self.types[shape.pointee.index()].kind else {
            return None;
        };
        let argument = parent.index();
        if base != parent
            || self.lookup(owner, release.span).ok()?.local != parent
            || fields.get(shape.child_field as usize) != Some(&member)
            || test.equal
            || test.other(*pointer) != Some(r.parameters[end as usize])
            || self.named_operand(arguments.get(argument)?) != Some(*pointer)
            || !self.specs.predicate_interfaces.iter().any(|i| {
                i.function == function
                    && !i.ensures
                    && i.predicate == request.predicate
                    && i.parameters == [parent.get()]
            })
        {
            return None;
        }
        Some(Tail {
            parent,
            pointer: *pointer,
            argument,
        })
    }

    pub(super) fn elaborate_tail(
        &mut self,
        tail: Tail,
        statements: &[AstStatement],
    ) -> Result<Vec<HirStatement>, FrontendFailure> {
        let (ret, prefix) = statements.split_last().expect("validated recursive arm");
        let mut ret = ret.clone();
        let value = match &mut ret.kind {
            AstStatementKind::Return { value: Some(value) }
            | AstStatementKind::Let { value, .. } => value,
            _ => unreachable!(),
        };
        let AstExpressionKind::Call { arguments, .. } = &mut value.kind else {
            unreachable!()
        };
        let operand = &mut arguments[tail.argument];
        let span = operand.span;
        let mut out = Vec::with_capacity(statements.len() + 1);
        // Delay recovery up to the actual parent release (or child call).
        let at = prefix
            .iter()
            .position(|s| matches!(s.kind, AstStatementKind::Free { .. }))
            .unwrap_or(prefix.len());
        for step in &prefix[..at] {
            out.push(self.elaborate_statement(step, None)?);
        }
        // Not a source identifier. Rewrite only this one argument, leaving
        // every other occurrence of the saved address a raw pointer.
        let hidden = "$recovered";
        let local = self.declare_local(
            hidden,
            false,
            SemanticValue {
                ty: self.locals[tail.parent.index()].ty,
                allocation: None,
            },
            span,
        )?;
        operand.kind = AstExpressionKind::Name(hidden.into());
        out.push(HirStatement {
            id: node_identity::UNASSIGNED_NODE_ID,
            kind: HirStatementKind::DetachOwner {
                inferred: true,
                parent: tail.parent,
                pointer: tail.pointer,
                local,
            },
            span,
        });
        for step in prefix[at..].iter().chain([&ret]) {
            out.push(self.elaborate_statement(step, None)?);
        }
        Ok(out)
    }

    // A caller has no locals for the hidden children of a factory result.
    // Read all requested addresses while the root is still whole, then
    // request the corresponding positions, before opening the root itself.
    pub(super) fn open_positions(
        &mut self,
        s: &AstStatement,
        out: &mut Vec<HirStatement>,
    ) -> Result<bool, FrontendFailure> {
        use AstStatementKind as S;
        use HirStatementKind as H;
        let S::Predicate {
            predicate,
            opened: Some(names),
            operation,
            locals,
            witnesses,
            helper,
        } = &s.kind
        else {
            return Ok(false);
        };
        let Some(id) = self.predicate_names.get(&self.key(predicate)) else {
            return Ok(false);
        };
        if !matches!(&self.predicates[id.index()].representation,Some(crate::PredicateBody::Inductive(b)) if b.step.children.len()>1)
        {
            return Ok(false);
        }
        let span = s.span;
        let bad = || {
            FrontendFailure::elaboration(
                span,
                "expected one fresh child binding or _ per descent position",
            )
        };
        if helper.is_some() || *operation != crate::frontend::AstPredicateOperation::Unfold {
            return Err(bad());
        }
        let H::Predicate { action, mut locals } = self.elaborate_predicate_action(
            *operation, predicate, locals, witnesses, None, None, span,
        )?
        else {
            return Err(bad());
        };
        let HirPredicateActionKind::Compose {
            head,
            mut positions,
            arguments,
            open: true,
        } = self.specs.predicate_actions[action as usize].kind.clone()
        else {
            return Err(bad());
        };
        if names.len() != positions.len() {
            return Err(bad());
        }
        let owner = self.locals[head.index()].clone();
        let HirTypeKind::Own { pointee } = self.types[owner.ty.index()].kind else {
            return Err(bad());
        };
        let HirTypeKind::Struct { fields } = self.types[pointee.index()].kind.clone() else {
            return Err(bad());
        };
        let mut take = vec![];
        for (name, (index, child)) in names.iter().zip(&mut positions) {
            if name == "_" {
                continue;
            }
            if self.scopes.iter().any(|s| s.bindings.contains_key(name)) {
                return Err(bad());
            }
            let member = &self.fields[fields[*index as usize].index()];
            let load = self.elaborate_statement(
                &AstStatement {
                    kind: S::Let {
                        name: format!("$child${action}${index}"),
                        mutable: false,
                        annotation: None,
                        value: AstExpression {
                            kind: AstExpressionKind::Place(AstPlace {
                                base: owner.name.clone(),
                                projections: vec![AstPlaceProjection::Field {
                                    name: member.name.clone(),
                                    span,
                                }],
                                span,
                            }),
                            span,
                        },
                    },
                    span,
                },
                None,
            )?;
            let H::Let { local: pointer, .. } = load.kind else {
                return Err(bad());
            };
            out.push(load);
            let local = self.declare_local(
                name,
                false,
                SemanticValue {
                    ty: owner.ty,
                    allocation: None,
                },
                span,
            )?;
            *child = Some(local);
            locals.push(local);
            take.push(HirStatement {
                id: node_identity::UNASSIGNED_NODE_ID,
                span,
                kind: H::DetachOwner {
                    inferred: true,
                    parent: head,
                    pointer,
                    local,
                },
            });
        }
        self.specs.predicate_actions[action as usize].kind = HirPredicateActionKind::Compose {
            head,
            positions,
            arguments,
            open: true,
        };
        out.extend(take);
        out.push(HirStatement {
            id: node_identity::UNASSIGNED_NODE_ID,
            span,
            kind: H::Predicate { action, locals },
        });
        Ok(true)
    }

    // Straight-line, direct owner fields only. Record the source owner of
    // each store, never search the heap for a matching pointer. Opening uses
    // the saved construction, not a second interpretation of mutable links.
    pub(super) fn bind_positions(
        &mut self,
        statements: &mut [HirStatement],
        imported_openings: &BTreeSet<u32>,
    ) -> Result<(), FrontendFailure> {
        use HirExpressionKind as E;
        use HirStatementKind as S;
        // A scalar recursive consumer has no local Compose action. Reject
        // implicit parent disposal at its return rather than letting lowering
        // disguise a missing explicit free as a generic unit error.
        if let [decl] = self.predicates.as_slice()
            && let Some(crate::PredicateBody::Inductive(body)) = &decl.representation
            && body.step.children.len() > 1
            && let Some(last) = statements.last()
            && matches!(last.kind, S::Return { .. })
        {
            for statement in statements.iter() {
                let S::If { then_block, .. } = &statement.kind else {
                    continue;
                };
                let Some(first) = then_block.statements.first() else {
                    continue;
                };
                if let S::DetachOwner { parent, .. } = first.kind
                    && !statements
                        .iter()
                        .any(|s| matches!(s.kind,S::Free{pointer} if pointer==parent))
                {
                    return Err(FrontendFailure::unsupported(
                        last.span,
                        "recursive disposal requires explicit release of the parent",
                    ));
                }
            }
        }
        if !statements.iter().any(|s| {
            let S::Predicate { action, .. } = s.kind else {
                return false;
            };
            matches!(
                self.specs.predicate_actions[action as usize].kind,
                HirPredicateActionKind::Compose { .. }
            )
        }) {
            return Ok(());
        }
        // This profile has no implicit-drop instructions. Diagnose missing
        // source cleanup before lowering; actual releases still need proof.
        let mut outstanding = BTreeSet::new();
        let mut addresses = BTreeMap::new();
        // Stores name stable allocation sites. Moving a folded root only
        // changes which current local can propose that site for delivery.
        let mut origins = BTreeMap::new();
        let mut current = BTreeMap::new();
        let mut nested = BTreeSet::new();
        let mut stores = BTreeMap::<(HirLocalId, HirFieldId), Option<HirLocalId>>::new();
        let mut sealed = BTreeMap::<HirLocalId, Vec<(u32, Option<HirLocalId>)>>::new();
        let address = |value: &HirExpression| match &value.kind {
            E::RawAddress { place, .. } if matches!(place.projections.as_slice(),[p] if matches!(p.kind,HirProjectionKind::Dereference)) =>
            {
                let HirPlaceBase::Local(id) = place.base;
                matches!(
                    self.types[self.locals[id.index()].ty.index()].kind,
                    HirTypeKind::Own { .. }
                )
                .then_some(id)
            }
            _ => None,
        };
        for s in statements {
            let bad = || {
                FrontendFailure::unsupported(
                    s.span,
                    "composition requires direct, uniquely bound local owners",
                )
            };
            match &mut s.kind {
                S::Let { value, .. }
                    if matches!(
                        self.types[value.ty.index()].kind,
                        HirTypeKind::Integer(HirIntegerType::U64)
                    ) && matches!(&value.kind,E::Call(c) if c.arguments.len()==1 && matches!(self.types[c.arguments[0].ty.index()].kind,HirTypeKind::Own{..})) =>
                {
                    let E::Call(c) = &value.kind else {
                        unreachable!()
                    };
                    let E::Read {
                        place,
                        mode: HirUseMode::Move,
                    } = &c.arguments[0].kind
                    else {
                        return Err(bad());
                    };
                    let HirPlaceBase::Local(id) = place.base;
                    if !place.projections.is_empty() || nested.contains(&id) {
                        return Err(bad());
                    }
                    // Retire exactly this syntactic subtree. The verifier
                    // checks the complete current constructor and every slot.
                    let mut todo = vec![id];
                    while let Some(node) = todo.pop() {
                        if !outstanding.remove(&node) {
                            return Err(bad());
                        }
                        todo.extend(
                            sealed
                                .remove(&node)
                                .ok_or_else(bad)?
                                .into_iter()
                                .filter_map(|(_, child)| child),
                        );
                    }
                }
                S::Let { local, value } if !self.locals[local.index()].mutable => {
                    if matches!(self.types[value.ty.index()].kind, HirTypeKind::Own { .. }) {
                        if let E::Read {
                            place,
                            mode: HirUseMode::Move,
                        } = &value.kind
                        {
                            let HirPlaceBase::Local(source) = place.base;
                            if !place.projections.is_empty() || !outstanding.remove(&source) {
                                return Err(bad());
                            }
                            if nested.contains(&source) {
                                return Err(FrontendFailure::unsupported(
                                    s.span,
                                    "only a visible composition root may move",
                                ));
                            }
                            let children = sealed.remove(&source).ok_or_else(bad)?;
                            sealed.insert(*local, children);
                            let origin = *origins.get(&source).ok_or_else(bad)?;
                            origins.insert(*local, origin);
                        } else if let E::Call(c) = &value.kind {
                            // Readers return the very package they received.
                            // Only a direct move of a packed visible result is
                            // a candidate; no hidden locals are synthesized.
                            let (origin, children) = if let Some(arg) = c.arguments.first() {
                                let E::Read {
                                    place,
                                    mode: HirUseMode::Move,
                                } = &arg.kind
                                else {
                                    return Err(bad());
                                };
                                let HirPlaceBase::Local(id) = place.base;
                                if !place.projections.is_empty()
                                    || nested.contains(&id)
                                    || !outstanding.remove(&id)
                                {
                                    return Err(bad());
                                }
                                (
                                    *origins.get(&id).ok_or_else(bad)?,
                                    sealed.remove(&id).ok_or_else(bad)?,
                                )
                            } else {
                                (*local, vec![])
                            };
                            origins.insert(*local, origin);
                            sealed.insert(*local, children);
                        } else if matches!(value.kind, E::Allocate { .. }) {
                            origins.insert(*local, *local);
                        } else {
                            return Err(bad());
                        }
                        current.insert(origins[local], *local);
                        outstanding.insert(*local);
                    }
                    // An immutable copy of a directly stored link can name
                    // the *same* proposed owner after the source cell changes.
                    // Never look up a token by raw address. Compose will still
                    // check the actual field, generation and complete child.
                    let saved = match &value.kind {
                        E::Read { place, .. } => field(place).and_then(|(base, member)| {
                            stores
                                .get(&(*origins.get(&base)?, member))
                                .copied()
                                .flatten()
                        }),
                        _ => None,
                    };
                    if let Some(id) = address(value).or(saved) {
                        addresses.insert(*local, id);
                    }
                }
                S::DetachOwner {
                    parent,
                    local,
                    inferred: true,
                    ..
                } if sealed.get(parent).is_some_and(Vec::is_empty) => {
                    origins.insert(*local, *local);
                    current.insert(*local, *local);
                    outstanding.insert(*local);
                    sealed.insert(*local, vec![]);
                }
                S::Assign { destination, value } => {
                    let Some(key) = field(destination) else {
                        return Err(bad());
                    };
                    let source = match &value.kind {
                        E::Read { place, .. } if place.projections.is_empty() => {
                            let HirPlaceBase::Local(id) = place.base;
                            addresses.get(&id).copied()
                        }
                        _ => address(value),
                    };
                    let base = *origins.get(&key.0).ok_or_else(bad)?;
                    stores.insert(
                        (base, key.1),
                        source.and_then(|id| origins.get(&id).copied()),
                    );
                }
                S::Predicate { action, .. } if matches!(&self.specs.predicate_actions[*action as usize].kind,HirPredicateActionKind::Inductive(r) if r.position_base()) =>
                    {}
                S::Predicate { action, locals } => {
                    let HirPredicateActionKind::Compose {
                        open,
                        head,
                        positions,
                        ..
                    } = &mut self.specs.predicate_actions[*action as usize].kind
                    else {
                        return Err(bad());
                    };
                    let HirTypeKind::Own { pointee } =
                        self.types[self.locals[head.index()].ty.index()].kind
                    else {
                        return Err(bad());
                    };
                    let HirTypeKind::Struct { fields } = &self.types[pointee.index()].kind else {
                        return Err(bad());
                    };
                    let origin = *origins.get(head).ok_or_else(bad)?;
                    if *open {
                        let edges = sealed.remove(head).ok_or_else(bad)?;
                        if edges.is_empty() {
                            // These are the actual recovered bindings, not a
                            // lookup of owners by their loaded raw addresses.
                            for &(index, child) in positions.iter() {
                                stores.insert(
                                    (origin, *fields.get(index as usize).ok_or_else(bad)?),
                                    child,
                                );
                            }
                        } else {
                            if imported_openings.contains(action) {
                                return Err(FrontendFailure::unsupported(
                                    s.span,
                                    "child bindings require an imported construction",
                                ));
                            }
                            *positions = edges;
                        }
                    } else {
                        for (index, child) in positions.iter_mut() {
                            *child = stores
                                .get(&(origin, *fields.get(*index as usize).ok_or_else(bad)?))
                                .copied()
                                .flatten()
                                .and_then(|site| current.get(&site).copied());
                            if child.is_some_and(|id| !sealed.contains_key(&id)) {
                                return Err(FrontendFailure::unsupported(
                                    s.span,
                                    "a nonempty descent requires an already folded child",
                                ));
                            }
                        }
                        if sealed.insert(*head, positions.clone()).is_some() {
                            return Err(bad());
                        }
                    }
                    for &(_, child) in positions.iter() {
                        if let Some(id) = child {
                            if *open {
                                nested.remove(&id);
                            } else {
                                nested.insert(id);
                            }
                            if !locals.contains(&id) {
                                locals.push(id);
                            }
                        }
                    }
                }
                S::Free { pointer } => {
                    outstanding.remove(pointer);
                }
                S::Return { value: Some(v) }
                    if matches!(self.types[v.ty.index()].kind, HirTypeKind::Own { .. }) =>
                {
                    let E::Read {
                        place,
                        mode: HirUseMode::Move,
                    } = &v.kind
                    else {
                        return Err(bad());
                    };
                    let HirPlaceBase::Local(root) = place.base;
                    if !place.projections.is_empty()
                        || !outstanding.contains(&root)
                        || nested.contains(&root)
                        || sealed.len() != outstanding.len()
                        || outstanding.iter().any(|id| {
                            !sealed.contains_key(id) || *id != root && !nested.contains(id)
                        })
                    {
                        return Err(FrontendFailure::unsupported(
                            s.span,
                            "constructor must return its only complete folded root",
                        ));
                    }
                }
                S::Return {
                    value:
                        Some(HirExpression {
                            kind: E::StructConstructor { fields },
                            ..
                        }),
                } => {
                    let mut roots = BTreeSet::new();
                    for field in fields {
                        let E::Read {
                            place,
                            mode: HirUseMode::Move,
                        } = &field.value.kind
                        else {
                            return Err(bad());
                        };
                        let HirPlaceBase::Local(id) = place.base;
                        if !place.projections.is_empty()
                            || nested.contains(&id)
                            || !outstanding.contains(&id)
                            || !roots.insert(id)
                        {
                            return Err(FrontendFailure::unsupported(
                                field.value.span,
                                "expected a distinct complete root in each result field",
                            ));
                        }
                    }
                    if roots.len() != 2
                        || sealed.len() != outstanding.len()
                        || outstanding.iter().any(|id| {
                            !sealed.contains_key(id) || !(roots.contains(id) || nested.contains(id))
                        })
                    {
                        return Err(FrontendFailure::unsupported(
                            s.span,
                            "result fields must account for every folded root",
                        ));
                    }
                }
                S::Return { .. } if !outstanding.is_empty() => {
                    return Err(FrontendFailure::unsupported(
                        s.span,
                        "local composition requires explicit release of every allocation",
                    ));
                }
                S::Return { .. } | S::Assert { .. } => {}
                _ => return Err(bad()),
            }
        }
        Ok(())
    }
}
