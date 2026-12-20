//! Read only the bounds already stored at an adjacent comparison. No relation
//! queries, cross-block tracing, or reconstruction from successful continuations.
use super::*;
use crate::{
    AbstractBool, AbstractValue, ResourceObligationKind, VerifierFindingSite, VirInstruction,
    VirIntegerPredicate, VirValueId,
};

/// Paired difference bounds in one recorded pre-comparison state. Neither a
/// verdict on the comparison nor evidence that its transfer used these facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssertionBounds {
    pub comparison: VirLocation,
    pub left: VirValueId,
    pub right: VirValueId,
    pub predicate: VirIntegerPredicate,
    pub left_minus_right: i128,
    pub right_minus_left: i128,
}

impl VerificationPreview {
    /// Only an unknown assertion whose condition is defined by the immediately
    /// preceding Compare. Never combine bounds from distinct guarded cases.
    pub fn assertion_bounds(&self, index: usize) -> Option<AssertionBounds> {
        let diagnostic = self.diagnostics()?.get(index)?;
        if diagnostic.status() != ObligationStatus::Unknown {
            return None;
        }
        let DiagnosticCheck::Resource(o) = diagnostic.check() else {
            return None;
        };
        let ResourceObligationKind::CheckTrue { condition } = o.kind() else {
            return None;
        };
        let VerifierFindingSite::Runtime(VirLocation::Instruction {
            function,
            block,
            ordinal,
        }) = diagnostic.finding().site()
        else {
            return None;
        };
        let at = ordinal.checked_sub(1)?;
        let i = usize::try_from(at).ok()?;
        let body = self
            .validated_unit()?
            .as_unit()
            .runtime
            .functions
            .iter()
            .find(|f| f.id == function)?;
        let instructions = &body.blocks.iter().find(|b| b.id == block)?.instructions;
        let VirInstruction::Compare {
            result,
            predicate,
            left,
            right,
        } = instructions.get(i)?.instruction
        else {
            return None;
        };
        if result.id != condition || left == right {
            return None;
        }
        let cfg = self
            .verification()?
            .functions()
            .get(&function)?
            .cfg()
            .block(block)?;
        let states = cfg.instruction_conditional_states();
        let [after] = states.get(i)?.cases() else {
            return None;
        };
        if after.value(condition) != Some(&AbstractValue::Bool(AbstractBool::Unknown)) {
            return None;
        }
        let before = if i == 0 {
            cfg.entry_conditional_state()
        } else {
            states.get(i - 1)?
        };
        let [case] = before.cases() else {
            return None;
        };
        let bound = |a, b| {
            case.relations()
                .bounds()
                .find(|r| r.left == Some(a) && r.right == Some(b))
                .map(|r| r.bound)
        };
        Some(AssertionBounds {
            comparison: VirLocation::Instruction {
                function,
                block,
                ordinal: at,
            },
            left,
            right,
            predicate,
            left_minus_right: bound(left, right)?,
            right_minus_left: bound(right, left)?,
        })
    }
}
