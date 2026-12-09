//! Immutable scalar capture adapter. Only historical origins maintained by the
//! ordinary resource domain may survive a package transition. SSA slots and
//! current field locations remain ephemeral branch-evaluation atoms.
use super::*;

/// Opaque to clients: a historical identity is supplied by resource tracking,
/// never by a source name, equal interval, or package declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ScalarIdentity(Identity);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Identity {
    Word(ScalarOriginCell),
    Bool(BoolOrigin),
}

pub(super) fn observe(
    ty: LogicType<VirMemoryAccess>,
    value: AbstractValue,
    word: Option<ScalarOrigin>,
    boolean: Option<BoolOrigin>,
    fallback: BranchAtom,
) -> Result<TypedLogicValue<VirMemoryAccess, BranchAtom, ()>, LogicError> {
    let value = match (ty, value) {
        (LogicType::U64 | LogicType::Usize, AbstractValue::U64(value)) => {
            let affine = if let Some(exact) = value.exact_value() {
                AffineValue::exact(exact)
            } else if let Some(origin) = word {
                let initial = origin.initial_interval().ok_or(LogicError::Unproved)?;
                let lower = initial.lower().max(value.lower());
                let upper = initial.upper().min(value.upper());
                if lower > upper {
                    return Err(LogicError::Unproved);
                }
                let mut result = AffineValue::exact(origin.addend);
                for (cell, coefficient) in origin.terms() {
                    if cell.initial_lower > cell.initial_upper {
                        return Err(LogicError::Unproved);
                    }
                    if coefficient == 0 {
                        continue;
                    }
                    if cell.initial_lower == cell.initial_upper {
                        result.constant = result
                            .constant
                            .checked_add(
                                i128::from(cell.initial_lower)
                                    .checked_mul(i128::from(coefficient))
                                    .ok_or(LogicError::Overflow)?,
                            )
                            .ok_or(LogicError::Overflow)?;
                    } else {
                        let atom = BranchAtom::Historical(ScalarIdentity(Identity::Word(cell)));
                        let entry = result.terms.entry(atom).or_default();
                        *entry = entry
                            .checked_add(i128::from(coefficient))
                            .ok_or(LogicError::Overflow)?;
                    }
                }
                result.lower = lower;
                result.upper = upper;
                result
            } else {
                AffineValue::variable(fallback, value.lower(), value.upper())?
            };
            LogicValue::Word(affine)
        }
        (LogicType::Bool, AbstractValue::Bool(value)) => LogicValue::BoolAtom {
            atom: boolean
                .map(|origin| BranchAtom::Historical(ScalarIdentity(Identity::Bool(origin))))
                .unwrap_or(fallback),
            negated: false,
            known: match value {
                AbstractBool::True => Some(true),
                AbstractBool::False => Some(false),
                AbstractBool::Unknown => None,
            },
        },
        _ => return Err(LogicError::TypeMismatch),
    };
    Ok(TypedLogicValue { ty, value })
}

/// Validate every leaf with the operation's shared budget before cloning a
/// symbolic value. Unknown without a historical identity is not a variable.
pub(super) fn freeze(
    value: TypedLogicValue<VirMemoryAccess, BranchAtom, ()>,
    budget: &mut LogicBudget,
) -> Result<instance::Argument, InductiveCheckError> {
    use instance::Argument;
    let fail = || InductiveCheckError::Arguments;
    let logic = |e| InductiveCheckError::Branch(BranchError::Logic(e));
    let leaves = value.value.capture_leaves(budget).map_err(logic)?;
    if matches!(value.ty, LogicType::U64 | LogicType::Usize) {
        if let LogicValue::Word(word) = &value.value {
            if word.lower == word.upper {
                return Ok(Argument::Word(value.ty, word.lower));
            }
        } else {
            return Err(fail());
        }
    } else if value.ty == LogicType::Bool && value.value.is_boolean() {
        if let Some(known) = value.value.known_boolean() {
            return Ok(Argument::Bool(known));
        }
    } else {
        return Err(fail());
    }
    validate_leaves(leaves, budget)?;
    Ok(Argument::Symbolic(value))
}

fn validate_leaves(
    leaves: Vec<&LogicValue<BranchAtom, ()>>,
    budget: &mut LogicBudget,
) -> Result<(), InductiveCheckError> {
    let fail = || InductiveCheckError::Arguments;
    let logic = |e| InductiveCheckError::Branch(BranchError::Logic(e));
    let mut word = |value: &AffineValue<BranchAtom>| -> Result<(), InductiveCheckError> {
        budget.charge(value.terms.len()).map_err(logic)?;
        if value.lower > value.upper
            || value.terms.keys().any(|atom| {
                !matches!(
                    atom,
                    BranchAtom::Historical(ScalarIdentity(Identity::Word(_)))
                )
            })
        {
            return Err(fail());
        }
        Ok(())
    };
    for leaf in leaves {
        match leaf {
            LogicValue::Word(value) => word(value)?,
            LogicValue::Bool(Some(_)) => {}
            LogicValue::BoolAtom {
                atom: BranchAtom::Historical(ScalarIdentity(Identity::Bool(_))),
                ..
            } => {}
            LogicValue::BoolComparison { left, right, .. } => {
                word(left)?;
                word(right)?;
            }
            _ => return Err(fail()),
        }
    }
    Ok(())
}

pub(super) fn thaw(
    value: &TypedLogicValue<VirMemoryAccess, BranchAtom, ()>,
    budget: &mut LogicBudget,
) -> Result<ActualBranchValue, InductiveCheckError> {
    let leaves = value
        .value
        .capture_leaves(budget)
        .map_err(|e| InductiveCheckError::Branch(BranchError::Logic(e)))?;
    validate_leaves(leaves, budget)?;
    Ok(BranchValue::Scalar(value.clone()))
}

#[cfg(test)]
mod tests;
