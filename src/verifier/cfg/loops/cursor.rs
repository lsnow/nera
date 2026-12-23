//! Coordinates for a checked, restoring segment cut. SSA forwarding merely
//! proposes the second coordinate; both its initial and step values are proved.
use super::*;
use crate::AbstractPointer;

#[derive(Clone, Copy)]
pub(super) struct Cut {
    cursor: VirValueId,
    current: AbstractPointer,
    prior: Option<(VirValueId, AbstractPointer)>,
}

impl Cut {
    pub(super) fn pointer(self, id: VirValueId) -> Option<AbstractPointer> {
        if id == self.cursor {
            return Some(self.current);
        }
        self.prior.filter(|(slot, _)| *slot == id).map(|(_, p)| p)
    }

    pub(super) fn advanced(self, state: &ResourceState) -> bool {
        state.segment_advanced(self.cursor, self.current)
            && self.prior.is_none_or(|(id, _)| {
                state.value(id) == Some(&AbstractValue::Pointer(self.current))
            })
    }

    pub(super) fn infer(
        function: &VirFunction,
        header: VirBlockId,
        entry: &ResourceState,
        cursor: VirValueId,
        current: AbstractPointer,
    ) -> Option<Self> {
        // The synthetic checked view and field addresses must not become
        // observable. Follow every forwarded SSA alias, including joins. A
        // Load produces a field *value*, not an alias of the view's address.
        let blocks: BTreeMap<_, _> = function.blocks.iter().map(|b| (b.id, b)).collect();
        let mut aliases: BTreeMap<VirValueId, Vec<VirValueId>> = BTreeMap::new();
        let mut hidden = Vec::new();
        let mut compared = BTreeSet::new();
        for b in &function.blocks {
            for inst in &b.instructions {
                match inst.instruction {
                    VirInstruction::FieldAddress { result, .. }
                    | VirInstruction::LoanBeginChecked {
                        reference_result: result,
                        ..
                    } => hidden.push(result.id),
                    VirInstruction::PointerCompare { left, right, .. } => {
                        compared.extend([left, right])
                    }
                    // A synthetic pointer must not escape via a raw field,
                    // even if that field is later restored.
                    VirInstruction::Write { value, .. } | VirInstruction::Store { value, .. } => {
                        compared.insert(value);
                    }
                    _ => (),
                }
            }
            let mut edge = |target: &crate::VirBlockTarget| {
                for (src, dst) in target
                    .arguments
                    .iter()
                    .zip(&blocks[&target.block].parameters)
                {
                    if matches!(dst.ty, VirType::Pointer { .. }) {
                        aliases.entry(*src).or_default().push(dst.id);
                    }
                }
            };
            match &b.terminator.terminator {
                VirTerminator::Jump { target } => edge(target),
                VirTerminator::Branch {
                    then_target,
                    else_target,
                    ..
                } => {
                    edge(then_target);
                    edge(else_target);
                }
                VirTerminator::Return { .. } => (),
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(id) = hidden.pop() {
            if compared.contains(&id) {
                return None;
            }
            if seen.insert(id)
                && let Some(next) = aliases.get(&id)
            {
                hidden.extend(next);
            }
        }
        // Stop forwarding at the first return to the header. Never infer a
        // predecessor from an unrelated copy of the initial before argument.
        let parameters = &blocks.get(&header)?.parameters;
        let mut todo = vec![cursor];
        let mut prior = None;
        seen.clear();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            for &dst in aliases.get(&id).into_iter().flatten() {
                if !parameters.iter().any(|p| p.id == dst) {
                    todo.push(dst);
                } else if dst != cursor
                    && let Some(p) = entry.segment_prior(current, dst)
                {
                    if prior.is_some_and(|old| old != (dst, p)) {
                        return None;
                    }
                    prior = Some((dst, p));
                }
            }
        }
        Some(Self {
            cursor,
            current,
            prior,
        })
    }
}
