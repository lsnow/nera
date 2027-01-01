//! SSA transport is a relation on occurrences, not on abstract values.
//! Ordinary values may fan out. A demanded coordinate must have exactly one
//! use and that destination exactly one definition, even for equal values.
use super::*;
use crate::{VirBasicBlock, VirBlockTarget, VirType, VirValue};

pub(super) struct Coordinates {
    sources: BTreeMap<VirValueId, Option<VirValueId>>,
    targets: BTreeSet<VirValueId>,
    conflicts: BTreeSet<VirValueId>,
}

impl Coordinates {
    pub(super) fn new(pairs: impl IntoIterator<Item = (VirValueId, VirValueId)>) -> Self {
        let mut sources = BTreeMap::new();
        let mut targets = BTreeSet::new();
        let mut conflicts = BTreeSet::new();
        for (from, to) in pairs {
            sources
                .entry(from)
                .and_modify(|v| *v = None)
                .or_insert(Some(to));
            if !targets.insert(to) {
                conflicts.insert(to);
            }
        }
        Self {
            sources,
            targets,
            conflicts,
        }
    }

    pub(super) fn mentions(&self, id: VirValueId) -> bool {
        self.sources.contains_key(&id)
    }

    pub(super) fn unique(&self, source: VirValueId) -> Option<VirValueId> {
        let target = (*self.sources.get(&source)?)?;
        (!self.conflicts.contains(&target)).then_some(target)
    }

    pub(super) fn binding(&self, b: PredicateBinding) -> Option<PredicateBinding> {
        (b.pointer != b.permission).then_some(PredicateBinding {
            pointer: self.unique(b.pointer)?,
            permission: self.unique(b.permission)?,
        })
    }

    pub(super) fn covers(&self, required: impl Iterator<Item = VirValueId>) -> Option<()> {
        for id in required {
            self.unique(id)?;
        }
        Some(())
    }
}

impl PredicateBinding {
    // This is the SSA consequence of a move, not permission to execute one.
    pub(super) fn moved(self, source: VirValueId, result: VirValue) -> Option<Self> {
        (source == self.permission
            && result.ty == VirType::Permission
            && result.id != source
            && result.id != self.pointer)
            .then_some(Self {
                permission: result.id,
                ..self
            })
    }
}

/// The ordered VIR operands, excluding verifier-only anchors. A binding names
/// coordinates only: its authority must still be checked by the consumer.
pub(super) struct BlockArguments<'a> {
    arguments: &'a [VirValueId],
    parameters: &'a [VirValue],
    pub(super) coordinates: Coordinates,
}

impl<'a> BlockArguments<'a> {
    pub(super) fn to(target: &'a VirBlockTarget, block: &'a VirBasicBlock) -> Option<Self> {
        (target.block == block.id).then_some(())?;
        Self::new(&target.arguments, &block.parameters)
    }

    pub(super) fn new(arguments: &'a [VirValueId], parameters: &'a [VirValue]) -> Option<Self> {
        if arguments.len() != parameters.len() {
            return None;
        }
        let coordinates =
            Coordinates::new(arguments.iter().zip(parameters).map(|(&a, p)| (a, p.id)));
        coordinates.conflicts.is_empty().then_some(Self {
            arguments,
            parameters,
            coordinates,
        })
    }

    fn pairs(&self) -> impl Iterator<Item = (VirValueId, VirValueId)> + '_ {
        self.arguments
            .iter()
            .zip(self.parameters)
            .map(|(&a, p)| (a, p.id))
    }

    // Closed transfer: every live or possibly live permission must travel.
    // Even spent tokens cannot fan out if passed. A sealed reservation adds
    // a separate demand for its exact binding, regardless of availability.
    fn linear(&self, before: &ResourceState) -> Option<()> {
        for (&id, param) in self.arguments.iter().zip(self.parameters) {
            let value = *before.value(id)?;
            if !crate::verifier::transfer::abstract_value_matches_type(value, param.ty) {
                return None;
            }
            if param.ty == VirType::Permission {
                self.coordinates.unique(id)?;
            }
        }
        self.coordinates
            .covers(before.values().iter().filter_map(|(&id, v)| match v {
                AbstractValue::Permission(p)
                    if p.availability() != PermissionAvailability::Consumed =>
                {
                    Some(id)
                }
                _ => None,
            }))
    }

    pub(super) fn project(&self, before: &ResourceState) -> Option<ResourceState> {
        self.linear(before)?;
        before
            .project_cfg_case(&self.pairs().collect::<Vec<_>>())
            .ok()
    }

    /// Check an actual projection without treating it as proof of its input.
    pub(super) fn check(
        &self,
        before: &ResourceState,
        after: &ResourceState,
        renames: &[(VirValueId, VirValueId)],
    ) -> Option<()> {
        let (args, anchors) = renames.split_at_checked(self.parameters.len())?;
        if !args.iter().copied().eq(self.pairs()) || after.values().len() != renames.len() {
            return None;
        }
        let mut seen = BTreeSet::new();
        for &(a, b) in anchors {
            if a != b
                || self.coordinates.targets.contains(&b)
                || !seen.insert(b)
                || !matches!(
                    before.value(a)?,
                    AbstractValue::Bool(_) | AbstractValue::U64(_)
                )
            {
                return None;
            }
        }
        self.linear(before)?;
        let remapper = ExpressionRemapper::new(before, renames);
        for &(source, dest) in renames {
            if after.value(dest)? != &remapper.value(*before.value(source)?) {
                return None;
            }
        }
        Some(())
    }
}

impl ResourceState {
    pub(in crate::verifier) fn project_linear_edge(
        &self,
        target: &VirBlockTarget,
        block: &VirBasicBlock,
    ) -> Option<Self> {
        BlockArguments::to(target, block)?.project(self)
    }
}

#[cfg(test)]
mod tests;
