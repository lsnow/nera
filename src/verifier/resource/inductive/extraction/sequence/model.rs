//! The selection and strict descent are checked by the SSA frontier. Model
//! the input independently of its output and check the claimed word surgery.
use super::*;
use crate::predicate_logic::models::{
    Nat, Operation,
    sequence::{Associative, Context, Piece, Seq},
};

pub(super) fn lemma(b: &mut LogicBudget) -> Result<Associative, SequenceError> {
    crate::predicate_logic::models::sequence::Proof::propose()
        .replay(b)
        .map_err(failure)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Decomposition {
    pub input: Seq<Atom>,
    pub context: Context<Atom>,
    pub separate: Option<Atom>,
    pub remaining: Seq<Atom>,
    pub detached: Option<Atom>,
}

/// Optional finite oracle for a single equation. Values are original node
/// identities, not keys. It cannot authenticate a program, guard or handle.
#[derive(Clone, Copy, Debug)]
pub struct Example<'a, V> {
    pub input: &'a [V],
    pub separate: Option<V>,
    pub remaining: &'a [V],
    pub detached: Option<V>,
}
impl Decomposition {
    pub fn compare<V: Copy + Ord>(
        &self,
        objects: &BTreeMap<Atom, V>,
        words: &BTreeMap<Atom, Vec<V>>,
        observed: Example<'_, V>,
        b: &mut LogicBudget,
    ) -> Result<(), LogicError> {
        let before = self.input.instantiate(objects, words, b)?;
        let after = self.remaining.instantiate(objects, words, b)?;
        if self.input.pieces().contains(&Piece::Many(Atom::Suffix))
            && words.get(&Atom::Suffix).is_none_or(Vec::is_empty)
        {
            return Err(LogicError::MissingWitness);
        }
        let bind = |x| objects.get(&x).copied().ok_or(LogicError::Unbound);
        if before.elements() != observed.input
            || after.elements() != observed.remaining
            || self.separate.map(bind).transpose()? != observed.separate
            || self.detached.map(bind).transpose()? != observed.detached
        {
            return Err(LogicError::Unproved);
        }
        let mut left = before.identities(b)?;
        let mut right = after.identities(b)?;
        if observed.separate.is_some_and(|x| !left.insert(x))
            || observed.detached.is_some_and(|x| !right.insert(x))
        {
            return Err(LogicError::DuplicateName);
        }
        if left != right {
            return Err(LogicError::Unproved);
        }
        Ok(())
    }
    /// Interpret a user claim from the original context, not the successor
    /// map. The initial root is never part of the skipped search region.
    pub(super) fn requested(
        &self,
        actual: &Equation,
        spec: &SequenceSpec,
        law: Associative,
        b: &mut LogicBudget,
    ) -> Result<Equation, SequenceError> {
        use SequenceError::Unsupported;
        let (parts, detached) = match spec {
            SequenceSpec::Insert { output } if self.separate.is_some() => (output, None),
            SequenceSpec::Extract { hit, detached, .. } if self.detached.is_some() => {
                let selected = match detached {
                    Part::Root => Atom::Head,
                    Part::Member => Atom::Item,
                    _ => return Err(Unsupported),
                };
                (hit, Some(selected))
            }
            SequenceSpec::Extract { miss, .. } if self.separate.is_none() => (miss, None),
            _ => return Err(Unsupported),
        };
        let Some((Piece::One(Atom::Head), skipped)) = self.context.left.pieces().split_first()
        else {
            return Err(SequenceError::Unchecked);
        };
        let mut result = Seq::empty();
        for part in parts {
            let chunk = match part {
                Part::Root => Seq::piece(piece(Atom::Head)),
                Part::Member if self.separate.or(self.detached).is_some() => {
                    Seq::piece(piece(Atom::Item))
                }
                Part::Tail => self.context.right.clone(),
                Part::Skipped if self.detached.is_some() => {
                    let mut chunk = Seq::empty();
                    for &p in skipped {
                        chunk = chunk.concat(&Seq::piece(p), law, b).map_err(failure)?;
                    }
                    chunk
                }
                _ => return Err(Unsupported),
            };
            result = result.concat(&chunk, law, b).map_err(failure)?;
        }
        let remaining = result
            .pieces()
            .iter()
            .map(|&p| match p {
                Piece::One(x) | Piece::Many(x) => x,
            })
            .collect();
        Ok(Equation {
            branch: actual.branch,
            site: actual.site,
            remaining,
            detached,
        })
    }
}

fn failure(e: LogicError) -> SequenceError {
    if e == LogicError::Budget {
        Error::Budget.into()
    } else {
        SequenceError::Unchecked
    }
}
fn piece(x: Atom) -> Piece<Atom> {
    match x {
        Atom::Prefix | Atom::Suffix => Piece::Many(x),
        Atom::Head | Atom::Next | Atom::Item => Piece::One(x),
    }
}
fn word(parts: &[Atom], law: Associative, b: &mut LogicBudget) -> Result<Seq<Atom>, LogicError> {
    parts.iter().try_fold(Seq::empty(), |seq, &x| {
        seq.concat(&Seq::piece(piece(x)), law, b)
    })
}

fn decompose(
    source: &Source,
    law: Associative,
    b: &mut LogicBudget,
) -> Result<Decomposition, LogicError> {
    let separate = source.separate;
    let detached = source.detached;
    let parts = source.input.as_slice();
    if parts.first() != Some(&Atom::Head)
        || parts.iter().collect::<BTreeSet<_>>().len() != parts.len()
        || separate.is_some_and(|item| detached.is_some() || parts.contains(&item))
    {
        return Err(LogicError::Unproved);
    }
    // Remove the unique interior singleton, or use the empty gap after
    // the head for the identity and insertion specifications.
    let (left, right) = if let Some(item) = detached {
        let i = parts
            .iter()
            .position(|&a| a == item)
            .ok_or(LogicError::Unbound)?;
        if i == 0 || i + 1 == parts.len() {
            return Err(LogicError::Unproved);
        }
        (&parts[..i], &parts[i + 1..])
    } else {
        parts.split_at(1)
    };
    let input = word(parts, law, b)?;
    let context = Context {
        left: word(left, law, b)?,
        right: word(right, law, b)?,
    };
    let old = detached.map_or_else(Seq::empty, |x| Seq::piece(piece(x)));
    let new = separate.map_or_else(Seq::empty, |x| Seq::piece(piece(x)));
    let remaining = context.replace(&input, &old, &new, law, b)?;
    let offset = context.left.pieces().len();
    if let Some(x) = detached {
        input.occurrence(offset, x, b)?;
    }
    if let Some(x) = separate {
        remaining.occurrence(offset, x, b)?;
    }
    // Keep the length equation symbolic: the unknown lengths on both sides
    // must be the same ordered sum, not one sampled cardinality.
    let pre = input.length(b)?;
    let post = remaining.length(b)?;
    if pre.spans != post.spans
        || pre
            .units
            .apply(Operation::Add, Nat(u128::from(separate.is_some())), b)?
            != post
                .units
                .apply(Operation::Add, Nat(u128::from(detached.is_some())), b)?
    {
        return Err(LogicError::Unproved);
    }
    Ok(Decomposition {
        input,
        context,
        separate,
        remaining,
        detached,
    })
}

pub(super) fn check(
    sources: &[Source],
    equations: &[Equation],
    law: Associative,
    b: &mut LogicBudget,
) -> Result<Vec<Decomposition>, SequenceError> {
    if sources.len() != equations.len() {
        return Err(SequenceError::Unchecked);
    }
    sources
        .iter()
        .zip(equations)
        .map(|(source, observed)| {
            let model = decompose(source, law, b).map_err(failure)?;
            if observed.detached != model.detached
                || word(&observed.remaining, law, b).map_err(failure)? != model.remaining
            {
                return Err(SequenceError::Unchecked);
            }
            Ok(model)
        })
        .collect()
}
