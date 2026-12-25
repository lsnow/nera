//! Typed, erased local recursive requests. These tables describe input sources,
//! not checked resource instances; structural validity never grants authority.
use crate::predicate_logic::{LogicType, inductive::*};

/// Source of a ghost witness, tied to an actual earlier unfold action. The
/// bounded local profile permits only refolding that same binder and holder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InductiveOpenedInput {
    pub action: u32,
    pub holder: u32,
    pub branch: BranchId,
    pub binder: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InductivePredicateCarrier<B> {
    Base,
    Step {
        head: B,
        tail: u32,
    },
    /// Guarded opaque opening: empty grants no authority, nonempty grants
    /// head reads and, with complete value snapshots, temporary writes that
    /// must be restored before refold. The optional tail holder receives a
    /// closed child responsibility anchored to this same live opening.
    Opaque {
        head: B,
        /// Optional destination for the independently tracked, anchored tail.
        tail: Option<u32>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InductivePredicateActionKind<V, B> {
    /// Explicit split at an unfold obligation. The input holder also receives
    /// the left output; right is a distinct destination. Depth is untrusted.
    Split {
        helper: u32,
        arguments: Vec<V>,
        right: u32,
        steps: u32,
    },
    /// Explicit helper application at this fold obligation. Holders and the
    /// constructor depth are requests, never persistent resource certificates.
    Concatenate {
        helper: u32,
        arguments: Vec<V>,
        left: u32,
        right: u32,
        steps: u32,
    },
    Fold {
        carrier: InductivePredicateCarrier<B>,
        witnesses: Vec<Option<V>>,
    },
    Unfold {
        carrier: InductivePredicateCarrier<B>,
        witnesses: Vec<Option<V>>,
    },
    Finish {
        head: Option<B>,
        tail: Option<u32>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InductivePredicateAction<V, B> {
    pub holder: u32,
    pub parameters: Vec<V>,
    pub opened: Vec<InductiveOpenedInput>,
    pub kind: InductivePredicateActionKind<V, B>,
}
impl<V: Copy, B: Copy> InductivePredicateAction<V, B> {
    /// An authority-free standalone Base in the branching profile. This
    /// excludes step, helper and opaque requests, even with empty inputs.
    pub(crate) fn position_base(&self) -> bool {
        use InductivePredicateActionKind as K;
        self.opened.is_empty()
            && match &self.kind {
                K::Fold {
                    carrier: InductivePredicateCarrier::Base,
                    witnesses,
                } => witnesses.iter().all(Option::is_none),
                K::Unfold {
                    carrier: InductivePredicateCarrier::Base,
                    witnesses,
                } => witnesses.is_empty(),
                K::Finish {
                    head: None,
                    tail: None,
                } => true,
                _ => false,
            }
    }

    pub(crate) fn uses_helper(&self) -> bool {
        matches!(
            self.kind,
            InductivePredicateActionKind::Concatenate { .. }
                | InductivePredicateActionKind::Split { .. }
        )
    }

    pub(crate) fn valid_helper<T: Copy + Eq>(
        &self,
        helpers: &[crate::predicate_logic::auxiliary::CheckedDeclaration<T>],
        predicate: u32,
        module: u32,
    ) -> bool
    where
        V: Eq,
    {
        use crate::predicate_logic::auxiliary::{Claim, Proof, induction::InductionRule};
        let (helper, arguments, rule) = match &self.kind {
            InductivePredicateActionKind::Concatenate {
                helper, arguments, ..
            } => (helper, arguments, InductionRule::Concatenate),
            InductivePredicateActionKind::Split {
                helper, arguments, ..
            } => (helper, arguments, InductionRule::Split),
            _ => return true,
        };
        let Some(h) = helpers.get(*helper as usize) else {
            return false;
        };
        let goal = match rule {
            InductionRule::Concatenate => &h.definition.conclusion,
            InductionRule::Split => &h.definition.premise,
        };
        let Claim::Spatial(conclusion) = goal else {
            return false;
        };
        let [goal] = conclusion.segments.as_slice() else {
            return false;
        };
        h.definition.module == module
            && arguments.len() <= crate::predicate_logic::auxiliary::MAX_PARAMETERS
            && self.parameters.len() <= MAX_PARAMETERS
            && goal.arguments.len() == self.parameters.len()
            && h.definition.dependencies.is_empty()
            && matches!(&h.proof, Proof::Induction(p) if p.rule == rule)
            && arguments.len() == h.definition.parameters.len()
            && goal.predicate == predicate
            && goal
                .arguments
                .iter()
                .map(|p| arguments.get(*p as usize).copied())
                .collect::<Option<Vec<_>>>()
                .as_ref()
                == Some(&self.parameters)
    }
    pub(crate) fn unfold_branch(&self) -> Option<BranchId> {
        match self.kind {
            InductivePredicateActionKind::Unfold {
                carrier: InductivePredicateCarrier::Base,
                ..
            } => Some(BranchId::Base),
            InductivePredicateActionKind::Unfold { .. } => Some(BranchId::Step),
            _ => None,
        }
    }
    pub fn head(&self) -> Option<B> {
        use InductivePredicateActionKind::*;
        match &self.kind {
            Concatenate { .. } | Split { .. } => None,
            Fold { carrier, .. } | Unfold { carrier, .. } => match carrier {
                InductivePredicateCarrier::Base => None,
                InductivePredicateCarrier::Step { head, .. }
                | InductivePredicateCarrier::Opaque { head, .. } => Some(*head),
            },
            Finish { head, .. } => *head,
        }
    }
    pub fn values(&self) -> Vec<V> {
        let mut result = self.parameters.clone();
        match &self.kind {
            InductivePredicateActionKind::Concatenate { arguments, .. }
            | InductivePredicateActionKind::Split { arguments, .. } => {
                result.extend(arguments.iter().copied())
            }
            InductivePredicateActionKind::Fold { witnesses, .. }
            | InductivePredicateActionKind::Unfold { witnesses, .. } => {
                result.extend(witnesses.iter().flatten().copied())
            }
            _ => {}
        }
        result
    }
    pub(crate) fn map<U, C, E>(
        &self,
        mut value: impl FnMut(V) -> Result<U, E>,
        mut binding: impl FnMut(B) -> Result<C, E>,
    ) -> Result<InductivePredicateAction<U, C>, E> {
        let parameters = self
            .parameters
            .iter()
            .map(|v| value(*v))
            .collect::<Result<_, _>>()?;
        let mut carrier = |c: &InductivePredicateCarrier<B>| {
            Ok(match c {
                InductivePredicateCarrier::Base => InductivePredicateCarrier::Base,
                InductivePredicateCarrier::Opaque { head, tail } => {
                    InductivePredicateCarrier::Opaque {
                        head: binding(*head)?,
                        tail: *tail,
                    }
                }
                InductivePredicateCarrier::Step { head, tail } => InductivePredicateCarrier::Step {
                    head: binding(*head)?,
                    tail: *tail,
                },
            })
        };
        use InductivePredicateActionKind::*;
        let kind = match &self.kind {
            Split {
                helper,
                arguments,
                right,
                steps,
            } => Split {
                helper: *helper,
                arguments: arguments
                    .iter()
                    .map(|v| value(*v))
                    .collect::<Result<_, _>>()?,
                right: *right,
                steps: *steps,
            },
            Concatenate {
                helper,
                arguments,
                left,
                right,
                steps,
            } => Concatenate {
                helper: *helper,
                arguments: arguments
                    .iter()
                    .map(|v| value(*v))
                    .collect::<Result<_, _>>()?,
                left: *left,
                right: *right,
                steps: *steps,
            },
            Fold {
                carrier: c,
                witnesses,
            } => Fold {
                carrier: carrier(c)?,
                witnesses: witnesses
                    .iter()
                    .map(|v| v.map(&mut value).transpose())
                    .collect::<Result<_, _>>()?,
            },
            Unfold {
                carrier: c,
                witnesses,
            } => Unfold {
                carrier: carrier(c)?,
                witnesses: witnesses
                    .iter()
                    .map(|v| v.map(&mut value).transpose())
                    .collect::<Result<_, _>>()?,
            },
            Finish { head, tail } => Finish {
                head: head.map(binding).transpose()?,
                tail: *tail,
            },
        };
        Ok(InductivePredicateAction {
            holder: self.holder,
            opened: self.opened.clone(),
            parameters,
            kind,
        })
    }
    /// Shared shape checks; each IR independently checks its own value types,
    /// scope/dominance, nominal layout, owner carrier and source provenance.
    pub(crate) fn valid<T: Copy>(
        &self,
        body: &InductiveDefinition<T>,
        value: impl Fn(V, LogicType<T>) -> bool,
        head: impl Fn(B, T, V) -> bool,
    ) -> bool {
        if self.opened.len() > crate::predicate_logic::MAX_EXISTENTIALS
            || (!self.opened.is_empty()
                && !matches!(self.kind, InductivePredicateActionKind::Fold { .. }))
            || self.parameters.len() != body.parameters.len()
            || self.parameters.len() > MAX_PARAMETERS
            || !self
                .parameters
                .iter()
                .zip(&body.parameters)
                .all(|(v, p)| value(*v, p.ty))
        {
            return false;
        }
        let Some(InductiveTerm::Parameter(root)) = body.step.owns.first() else {
            return false;
        };
        let Some(parameter) = body.parameters.get(*root as usize) else {
            return false;
        };
        let LogicType::Address(pointee) = parameter.ty else {
            return false;
        };
        let check_head = |b| head(b, pointee, self.parameters[*root as usize]);
        use InductivePredicateActionKind::*;
        match &self.kind {
            Split {
                arguments,
                right,
                steps,
                ..
            } => {
                *right != self.holder
                    && (1..=4096).contains(steps)
                    && arguments.len() <= crate::predicate_logic::auxiliary::MAX_PARAMETERS
                    && arguments
                        .iter()
                        .all(|v| value(*v, LogicType::Address(pointee)))
            }
            Concatenate {
                arguments,
                left,
                right,
                steps,
                ..
            } => {
                *left == self.holder
                    && left != right
                    && (1..=4096).contains(steps)
                    && arguments.len() <= crate::predicate_logic::auxiliary::MAX_PARAMETERS
                    && arguments
                        .iter()
                        .all(|v| value(*v, LogicType::Address(pointee)))
            }
            Fold { carrier, witnesses } | Unfold { carrier, witnesses } => {
                if let InductivePredicateCarrier::Opaque { head, tail } = carrier {
                    return *tail != Some(self.holder)
                        && check_head(*head)
                        && witnesses.is_empty()
                        && self.opened.is_empty();
                }
                let branch = match carrier {
                    InductivePredicateCarrier::Base => &body.base,
                    InductivePredicateCarrier::Step { head, tail }
                        if *tail != self.holder && check_head(*head) =>
                    {
                        &body.step
                    }
                    _ => return false,
                };
                let branch_id = match carrier {
                    InductivePredicateCarrier::Base => BranchId::Base,
                    _ => BranchId::Step,
                };
                let mut seen = std::collections::BTreeSet::new();
                if self.opened.iter().any(|source| {
                    source.holder != self.holder
                        || source.branch != branch_id
                        || !seen.insert(source.binder)
                        || !matches!(witnesses.get(source.binder as usize), Some(None))
                }) {
                    return false;
                }
                if matches!(
                    self.kind,
                    Unfold {
                        carrier: InductivePredicateCarrier::Base,
                        ..
                    }
                ) {
                    return witnesses.is_empty();
                }
                witnesses.len() == branch.witnesses.len()
                    && witnesses
                        .iter()
                        .zip(&branch.witnesses)
                        .enumerate()
                        .all(|(index, (v, w))| {
                            v.map_or(
                                matches!(self.kind, Unfold { .. })
                                    || w.default.is_some()
                                    || seen.contains(&(index as u32)),
                                |v| value(v, w.binder.ty),
                            )
                        })
            }
            Finish { head: None, tail } => tail.is_none(),
            Finish {
                head: Some(b),
                tail,
            } => check_head(*b) && *tail != Some(self.holder),
        }
    }
}

impl InductivePredicateAction<crate::VirValueId, crate::VirPredicateBinding> {
    pub(crate) fn valid_opened_sources(
        &self,
        action: &crate::VirPredicateAction,
        actions: &[crate::VirPredicateAction],
    ) -> bool {
        self.opened.iter().all(|input| {
            let Some(source) = actions.get(input.action as usize) else {
                return false;
            };
            let crate::VirPredicateActionKind::Inductive(open) = &source.kind else {
                return false;
            };
            let boundary = |location| match location {
                crate::VirLocation::BlockEntry { .. } => Some(0),
                crate::VirLocation::Instruction { ordinal, .. } => ordinal.checked_add(1),
                _ => None,
            };
            source.id == input.action
                && source.id < action.id
                && source.predicate == action.predicate
                && source.location.function() == action.location.function()
                && source.location.block() == action.location.block()
                && boundary(source.location)
                    .zip(boundary(action.location))
                    .is_some_and(|(a, b)| a <= b)
                && open.holder == input.holder
                // Owner-field roundtrips change the root's SSA pointer. This
                // is only source-shape admission: the resource consumer checks
                // frozen arguments, opening identity and the unique new carrier.
                && open.parameters.len() == self.parameters.len()
                && open.parameters.iter().zip(&self.parameters).all(|(old, new)| {
                    old == new || open.head().zip(self.head()).is_some_and(|(a, b)| {
                        *old == a.pointer && *new == b.pointer
                    })
                })
                && open.unfold_branch() == Some(input.branch)
        })
    }
    /// Structural SSA/type checks shared by admission and located transfer.
    /// These establish no resource facts or access rights.
    pub(crate) fn valid_sources(
        &self,
        body: &InductiveDefinition<crate::VirMemoryAccess>,
        block: &crate::VirBasicBlock,
        boundary: usize,
    ) -> bool {
        self.valid(
            body,
            |id, ty| {
                use crate::predicate_logic::LogicType as L;
                match ty {
                    L::Address(access) => {
                        block.value_type_at_boundary(boundary, id)
                            == Some(crate::VirType::Pointer { access })
                    }
                    L::U64 | L::Usize => {
                        block.value_type_at_boundary(boundary, id) == Some(crate::VirType::U64)
                    }
                    L::Bool => {
                        block.value_type_at_boundary(boundary, id) == Some(crate::VirType::Bool)
                    }
                    _ => false,
                }
            },
            |binding, access, root| {
                binding.pointer == root
                    && block.value_type_at_boundary(boundary, binding.pointer)
                        == Some(crate::VirType::Pointer { access })
                    && block.value_type_at_boundary(boundary, binding.permission)
                        == Some(crate::VirType::Permission)
            },
        )
    }
}
