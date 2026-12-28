//! Additional order lemma on the *actual* two separated packages. The
//! spatial theorem and token checks are replayed before any word equation.
//! No candidate state is exported. A suffix variable denotes its entire old
//! package, and is retained only after comparing its complete record.
use super::*;
use crate::predicate_logic::models::sequence::{Piece, Proof as ListProof, Seq};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SegmentPart {
    Head(AbstractAllocationId),
    Suffix(InductiveInstanceId),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Concatenation {
    pub left: Seq<SegmentPart>,
    pub right: Seq<SegmentPart>,
    pub whole: Seq<SegmentPart>,
    pub logic_steps: usize,
}
fn logic(e: LogicError) -> InductiveCheckError {
    InductiveCheckError::Branch(BranchError::Logic(e))
}

/// Check `nodes(whole) = nodes(left) ++ nodes(right)`. The arguments, cut,
/// outside premise and structural induction term come from `request`, not
/// from this pure conclusion. An opaque left prefix cannot be enumerated.
pub fn verify_concatenation(
    input: &ResourceState,
    request: &TransformRequest<'_>,
    b: &mut LogicBudget,
) -> Result<Concatenation, InductiveCheckError> {
    let start = b.remaining();
    let TransformEffect::Concatenate {
        left,
        right,
        end,
        destination,
    } = request.effect
    else {
        return Err(invalid());
    };
    let output = transfer_transform(input, request, b)?;
    compare(input, &output, left, right, end, destination, b).map(|mut report| {
        report.logic_steps = start - b.remaining();
        report
    })
}

/// Cancel exactly the changed paths from two private copies. An extra change
/// to a sealed descendant, loan, heap byte, unrelated holder or SSA survives
/// cancellation and fails equality, even if each ledger is valid in isolation.
pub(in crate::verifier::resource::inductive) fn compare(
    input: &ResourceState,
    output: &ResourceState,
    left: PackageSelection,
    right: PackageSelection,
    end: InductiveInstanceId,
    destination: PredicateHolder,
    b: &mut LogicBudget,
) -> Result<Concatenation, InductiveCheckError> {
    let start = b.remaining();
    let law = ListProof::propose().replay(b).map_err(logic)?;
    let mut out = compare_with(input, output, [left, right], end, destination, law, b)?;
    out.logic_steps = start - b.remaining();
    Ok(out)
}

/// Check-only path: the association law was obtained by explicit replay.
pub(super) fn compare_with(
    input: &ResourceState,
    output: &ResourceState,
    [left, right]: [PackageSelection; 2],
    end: InductiveInstanceId,
    destination: PredicateHolder,
    law: crate::predicate_logic::models::sequence::Associative,
    b: &mut LogicBudget,
) -> Result<Concatenation, InductiveCheckError> {
    let start = b.remaining();
    for state in [input, output] {
        charge(
            b,
            1 + state.allocations.len()
                + state.values.len()
                + state.loans.len()
                + state.predicates.len()
                + state.predicates.sealed_inductive.len(),
        )?;
    }
    let mut before = input.clone();
    let mut after = output.clone();
    let mut lhs = before
        .predicates
        .inductive
        .remove(&left.holder)
        .ok_or_else(invalid)?;
    let rhs = before
        .predicates
        .inductive
        .remove(&right.holder)
        .ok_or_else(invalid)?;
    let mut joined = after
        .predicates
        .inductive
        .remove(&destination)
        .ok_or_else(invalid)?;
    if lhs.id != left.instance || rhs.id != right.instance {
        return Err(invalid());
    }
    let shape = segment_shape(&lhs.definition.body).ok_or_else(invalid)?;
    let mut original = Seq::empty();
    let mut actual = Seq::empty();
    let mut fresh = BTreeSet::new();
    let range = before.next_predicate_scope..after.next_predicate_scope;
    loop {
        charge(b, 1)?;
        if !range.contains(&joined.id.0) || !fresh.insert(joined.id) {
            return Err(invalid());
        }
        if lhs.id == end {
            break;
        }
        // The only permitted changes to an explicit step are its generation,
        // tail instance and the final endpoint coordinates inherited from R.
        let mut expected = lhs.clone();
        expected.id = joined.id;
        expected.arguments[shape.end] = rhs.arguments[shape.end].clone();
        if let Some((_, last)) = shape.predecessor {
            expected.arguments[last] = rhs.arguments[last].clone();
        }
        let src = lhs.construction.step().ok_or_else(invalid)?;
        let dst = joined.construction.step().ok_or_else(invalid)?;
        expected.construction.step_mut().ok_or_else(invalid)?.tail = dst.tail;
        if joined != expected {
            return Err(invalid());
        }
        let head = |id| Seq::piece(Piece::One(SegmentPart::Head(id)));
        original = original
            .concat(&head(src.allocation), law, b)
            .map_err(logic)?;
        actual = actual
            .concat(&head(dst.allocation), law, b)
            .map_err(logic)?;
        lhs = before
            .predicates
            .sealed_inductive
            .remove(&src.tail)
            .ok_or_else(invalid)?;
        joined = after
            .predicates
            .sealed_inductive
            .remove(&dst.tail)
            .ok_or_else(invalid)?;
    }
    if lhs.construction != Construction::Base
        || range.start.checked_add(fresh.len() as u64) != Some(range.end)
    {
        return Err(invalid());
    }
    // Compare suffix identity modulo the one proven rename, not by address.
    joined.id = rhs.id;
    before.next_predicate_scope = range.end;
    if joined != rhs || before != after {
        return Err(invalid());
    }
    let suffix = if rhs.construction == Construction::Base {
        Seq::empty()
    } else {
        Seq::piece(Piece::Many(SegmentPart::Suffix(rhs.id)))
    };
    let whole = actual.concat(&suffix, law, b).map_err(logic)?;
    if whole != original.concat(&suffix, law, b).map_err(logic)? {
        return Err(invalid());
    }
    Ok(Concatenation {
        left: original,
        right: suffix,
        whole,
        logic_steps: start - b.remaining(),
    })
}
