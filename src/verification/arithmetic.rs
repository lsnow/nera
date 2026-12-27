//! Optional bridge from verified SSA to mathematical arithmetic. A wrapping
//! addition can be perfectly safe without satisfying this stronger property.
use super::VerificationPreview;
use crate::{
    AbstractValue, VirInstruction, VirLocation,
    predicate_logic::{
        LogicBudget, LogicError as E,
        models::{Nat, Operation},
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sum {
    pub case: usize,
    pub lower: Nat,
    pub upper: Nat,
}

/// Prove that the actual `WordAdd` implements natural addition on *all*
/// incoming guarded cases. No operand bounds supplied by the caller. The
/// bounds are conservative: a correlation may be lost, never assumed.
pub fn addition(
    v: &VerificationPreview,
    site: VirLocation,
    b: &mut LogicBudget,
) -> Result<Vec<Sum>, E> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = site
    else {
        return Err(E::InvalidNode);
    };
    if !v.is_checked() {
        return Err(E::Unproved);
    }
    let report = v.verification().ok_or(E::Unproved)?;
    if !report.trust_report().entries().is_empty() {
        return Err(E::Unproved);
    }
    let runtime = v.validated_unit().ok_or(E::Unproved)?.runtime();
    b.charge(1 + runtime.functions.len())?;
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(E::InvalidNode)?;
    b.charge(f.blocks.len())?;
    let code = f
        .blocks
        .iter()
        .find(|q| q.id == block)
        .ok_or(E::InvalidNode)?;
    let index = usize::try_from(ordinal).map_err(|_| E::InvalidNode)?;
    let VirInstruction::WordAdd { left, right, .. } = code
        .instructions
        .get(index)
        .ok_or(E::InvalidNode)?
        .instruction
    else {
        return Err(E::TypeMismatch);
    };
    let checked = report.functions().get(&function).ok_or(E::Unproved)?;
    let state = checked.cfg().block(block).ok_or(E::Unproved)?;
    let before = match index.checked_sub(1) {
        None => state.entry_conditional_state(),
        Some(i) => state
            .instruction_conditional_states()
            .get(i)
            .ok_or(E::InvalidNode)?,
    };
    if !checked.is_verified() || !before.is_precise() || !before.is_reachable() {
        return Err(E::Unproved);
    }
    before
        .cases()
        .iter()
        .enumerate()
        .map(|(case, s)| {
            let word = |id| match s.value(id) {
                Some(AbstractValue::U64(x)) => Ok(*x),
                _ => Err(E::TypeMismatch),
            };
            let (x, y) = (word(left)?, word(right)?);
            let mut sum = |a: u64, c: u64| Nat(a.into()).apply(Operation::Add, Nat(c.into()), b);
            let lower = sum(x.lower(), y.lower())?;
            let upper = sum(x.upper(), y.upper())?;
            upper.word()?;
            Ok(Sum { case, lower, upper })
        })
        .collect()
}
