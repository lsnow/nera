//! Bind the comparison that controls the cut, not a convenient word of the
//! same type. No concrete address, key value or permission enters the plan.
use super::*;
use step::Node;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Operand {
    Address,
    Word(VirFieldId, VirMemoryAccess, ByteRange),
}

impl Operand {
    pub(super) fn from_term(
        value: Term,
        layout: &Layout,
        memory: &VirMemorySchema,
    ) -> Option<Self> {
        match (value, layout.key) {
            (Term::Address(Node::Child), None) => Some(Self::Address),
            (Term::ChildKey(field), Some(access)) => {
                let offset = memory
                    .layout(layout.node.layout)?
                    .fields
                    .iter()
                    .find(|s| s.field == field)?
                    .offset_bytes;
                let range = ByteRange::from_start_and_length(
                    offset,
                    memory.layout(access.layout)?.size_bytes,
                )
                .ok()?;
                Some(Self::Word(field, access, range))
            }
            _ => None,
        }
    }
}

// Normal form: member <predicate> selector. NotEqual is only a reversed
// branch on equality in the existing segment contract, never a new policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Probe {
    pub operand: Operand,
    pub predicate: VirIntegerPredicate,
}

impl Probe {
    pub(super) fn comparison(
        operand: Operand,
        predicate: VirIntegerPredicate,
        target_left: bool,
    ) -> Option<Self> {
        use VirIntegerPredicate::{Equal, NotEqual};
        let predicate = match predicate {
            Equal | NotEqual => Equal,
            _ if operand == Operand::Address => return None,
            _ if target_left => swap_comparison_operands(predicate),
            _ => predicate,
        };
        Some(Self { operand, predicate })
    }

    pub(super) fn accepts(
        self,
        input: &ResourceState,
        member: AbstractPointer,
        target: AbstractValue,
    ) -> Option<bool> {
        match (self.operand, target) {
            (Operand::Address, AbstractValue::Pointer(p))
                if self.predicate == VirIntegerPredicate::Equal =>
            {
                current_address_equality(input, member, p)
            }
            (Operand::Word(_, access, range), AbstractValue::U64(word)) => {
                let AbstractProvenance::Known(id) = member.provenance() else {
                    return None;
                };
                let AbstractValue::U64(value) =
                    input.allocation(id)?.scalar_content(range, access)?
                else {
                    return None;
                };
                use crate::verifier::AbstractBool::*;
                match crate::verifier::transfer::compare_intervals(self.predicate, value, word) {
                    True => Some(true),
                    False => Some(false),
                    Unknown => None,
                }
            }
            _ => None,
        }
    }
}

// This pass sees the actual load observations and traversed edges, not the
// symbolic Frame. Forward only known SSA origins through block parameters.
#[derive(Clone, Copy)]
enum Origin {
    Input,
    Cell(VirFieldId, VirMemoryAccess, u64),
    Member(Operand),
    Comparison(Probe, bool),
}

impl Trace {
    pub(super) fn decision(
        &self,
        blocks: &BTreeMap<VirBlockId, &crate::VirBasicBlock>,
        source: VirValueId,
        memory: &VirMemorySchema,
        case: Case,
        expected: Option<Probe>,
    ) -> Option<()> {
        use Origin::*;
        if !self.selection(case) {
            return None;
        }
        let mut known = BTreeMap::from([(source, Input)]);
        let mut accesses = self.accesses.iter();
        let mut decision = None;
        for (i, &(id, _)) in self.visits.iter().enumerate() {
            let b = blocks.get(&id)?;
            for op in &b.instructions {
                match op.instruction {
                    I::FieldAddress {
                        result,
                        field,
                        field_access,
                        offset_bytes,
                        ..
                    } => {
                        known.insert(result.id, Cell(field, field_access, offset_bytes));
                    }
                    I::Load {
                        result,
                        pointer,
                        access,
                        ..
                    } => {
                        let ((_, owner, field), observed) = accesses.next()?;
                        let Cell(actual, ty, offset) = *known.get(&pointer)? else {
                            return None;
                        };
                        let bytes = ByteRange::from_start_and_length(
                            offset,
                            memory.layout(ty.layout)?.size_bytes,
                        )
                        .ok()?;
                        if actual != *field
                            || ty != access
                            || observed.range != SummaryRange::Exact(bytes)
                        {
                            return None;
                        }
                        let probe = match (owner, result.ty) {
                            (Node::Root, VirType::Pointer { .. }) => Operand::Address,
                            (Node::Child, VirType::U64) => Operand::Word(actual, access, bytes),
                            _ => continue,
                        };
                        known.insert(result.id, Member(probe));
                    }
                    I::Write { .. } => {
                        accesses.next()?;
                    }
                    I::RawAddress { base, result, .. }
                        if matches!(known.get(&base), Some(Member(Operand::Address))) =>
                    {
                        known.insert(result.id, Member(Operand::Address));
                    }
                    I::Compare {
                        left,
                        right,
                        predicate,
                        result,
                    }
                    | I::PointerCompare {
                        left,
                        right,
                        predicate,
                        result,
                    } => {
                        let (operand, target_left) = match (known.get(&left), known.get(&right)) {
                            (Some(Input), Some(Member(by))) => (*by, true),
                            (Some(Member(by)), Some(Input)) => (*by, false),
                            (Some(Input), _) | (_, Some(Input)) => return None,
                            _ => continue,
                        };
                        let probe = Probe::comparison(operand, predicate, target_left)?;
                        if Some(probe) != expected {
                            return None;
                        }
                        let positive = predicate != VirIntegerPredicate::NotEqual;
                        known.insert(result.id, Comparison(probe, positive));
                    }
                    _ => (),
                }
            }
            let Some(&(next, _)) = self.visits.get(i + 1) else {
                break;
            };
            let edge = match &b.terminator.terminator {
                T::Jump { target } => target,
                T::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    let yes = next == then_target.block;
                    if let Some(Comparison(by, positive)) = known.get(condition) {
                        if Some(yes == *positive) != case.take_here() {
                            return None;
                        }
                        decision = Some(*by);
                    }
                    if yes { then_target } else { else_target }
                }
                _ => return None,
            };
            known = blocks
                .get(&next)?
                .parameters
                .iter()
                .zip(&edge.arguments)
                .filter_map(|(p, a)| Some((p.id, *known.get(a)?)))
                .collect();
        }
        (decision == expected && accesses.next().is_none()).then_some(())
    }
}

impl Plan<Case> {
    // Validate the *given* cut independently of select(). All skipped
    // interiors must fail the actual comparison, and a hit must pass. Never
    // inspect a key after a hit, or the two endpoints of the original word.
    pub(in crate::verifier) fn confirms(
        &self,
        input: &ResourceState,
        target: AbstractValue,
        members: impl ExactSizeIterator<Item = AbstractPointer>,
        returned: usize,
        case: Case,
    ) -> Option<()> {
        let by = self.probe()?;
        if !matches!(
            (by.operand, target),
            (Operand::Address, AbstractValue::Pointer(_))
                | (Operand::Word(..), AbstractValue::U64(_))
        ) {
            return None;
        }
        let n = members.len();
        let hit = (returned != 0).then_some(returned);
        if Case::at(n, hit)? != case {
            return None;
        }
        for (i, member) in members
            .enumerate()
            .skip(1)
            .take(hit.unwrap_or(n.saturating_sub(2)))
        {
            if by.accepts(input, member, target)? != (Some(i) == hit) {
                return None;
            }
        }
        Some(())
    }
}
