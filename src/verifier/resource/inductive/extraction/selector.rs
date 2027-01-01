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
        member: Node,
        layout: &Layout,
        memory: &VirMemorySchema,
    ) -> Option<Self> {
        match (value, layout.key) {
            (Term::Address(n), None) if n == member => Some(Self::Address),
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

    fn word(self, input: &ResourceState, member: AbstractPointer) -> Option<U64Interval> {
        let (Operand::Word(_, access, range), AbstractProvenance::Known(id)) =
            (self.operand, member.provenance())
        else {
            return None;
        };
        let AbstractValue::U64(value) = input.allocation(id)?.scalar_content(range, access)? else {
            return None;
        };
        Some(value)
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
            (Operand::Word(..), AbstractValue::U64(word)) => {
                let value = self.word(input, member)?;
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

// Propose scalar cells, never a cut or an owner. A decided hit stops the
// scan for that cell. Each cell still goes through the ordinary transfer
// and the independent first-match check; coverage is checked separately.
impl Probe {
    pub(super) fn cells(
        self,
        input: &ResourceState,
        members: &[&InductiveInstance],
        target: U64Interval,
        limit: usize,
        budget: &mut LogicBudget,
    ) -> Result<Vec<U64Interval>, Error> {
        charge(budget, members.len())?;
        let mut cells = vec![(target, false)];
        for node in members.iter().skip(1).take(members.len().saturating_sub(2)) {
            if cells.iter().all(|(_, done)| *done) {
                break;
            }
            let member = node.construction.step().ok_or(Error::Profile)?.pointer;
            charge(budget, cells.len())?;
            let mut next = Vec::new();
            for (cell, done) in cells {
                let test = |r| self.accepts(input, member, AbstractValue::U64(r));
                if done {
                    next.push((cell, true));
                } else if let Some(hit) = test(cell) {
                    next.push((cell, hit));
                } else {
                    let pivot = self
                        .word(input, member)
                        .and_then(|v| v.exact_value())
                        .filter(|v| cell.contains(*v))
                        .ok_or(Error::Profile)?;
                    for part in cell.comparison_cells(pivot, self.predicate) {
                        next.push((part, test(part).ok_or(Error::Profile)?));
                    }
                }
                if next.len() > limit {
                    return Err(Error::Budget);
                }
            }
            cells = next;
        }
        Ok(cells.into_iter().map(|(r, _)| r).collect())
    }
}

// This pass sees the actual load observations and traversed edges, not the
// symbolic Frame. Forward only known SSA origins through block parameters.
#[derive(Clone, Copy)]
enum Origin {
    Input,
    Cell(VirFieldId, VirMemoryAccess, u64),
    Member(Operand),
    Comparison(VirValueId, bool, Probe),
}

impl Trace {
    pub(super) fn decision(
        &self,
        blocks: &BTreeMap<VirBlockId, &crate::VirBasicBlock>,
        source: VirValueId,
        memory: &VirMemorySchema,
        route: &plan::Route<Case>,
    ) -> Option<step::Questions> {
        use Origin::*;
        let (case, expected) = (route.guard, route.probe);
        if self.recovered()? != (case, route.cut) {
            return None;
        }
        let mut known = BTreeMap::from([(source, Input)]);
        let mut accesses = self.accesses.iter();
        let mut consumed = None;
        let mut questions = step::Questions::default();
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
                        if matches!(result.ty, VirType::Pointer { .. }) {
                            let [forward, backward] = self.links;
                            if actual == backward {
                                // Reading the declared predecessor consumes no
                                // answer. Its origin is the earlier Step.
                                let parent = self
                                    .spine
                                    .prefix()
                                    .names()
                                    .windows(2)
                                    .find(|pair| pair[1] == *owner)?[0];
                                if questions.present(parent) != Some(true) {
                                    return None;
                                }
                                if self.spine.child(Node::Root) == Some(parent) {
                                    known.insert(result.id, Member(Operand::Address));
                                }
                                continue;
                            }
                            if actual != forward {
                                return None;
                            }
                            questions.link(*owner, result.id, self.successor(*owner)?)?;
                        }
                        let probe = match (*owner, result.ty) {
                            (Node::Root, VirType::Pointer { .. }) => Operand::Address,
                            (n, VirType::U64) if self.spine.child(Node::Root) == Some(n) => {
                                Operand::Word(actual, access, bytes)
                            }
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
                        let positive = predicate != VirIntegerPredicate::NotEqual;
                        known.insert(result.id, Comparison(result.id, positive, probe));
                    }
                    I::Call { ref results, .. } => {
                        questions.descend(results.first()?.id, self.outcome()?)?;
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
                    if let Some(&Comparison(source, positive, by)) = known.get(condition) {
                        if consumed.replace(by).is_some_and(|old| old != by) {
                            return None;
                        }
                        questions.decide(source, id, *condition, yes == positive)?;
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
        (questions.case() == Some(case) && consumed == expected && accesses.next().is_none())
            .then_some(questions)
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
        evidence: usize,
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
        if n == 0 || hit.is_some_and(|i| i >= n - 1) {
            return None;
        }
        let mut skipped = 0;
        for (i, member) in members.enumerate().skip(1).take_while(|(i, _)| *i < n - 1) {
            let matched = by.accepts(input, member, target)?;
            if matched != (Some(i) == hit) {
                return None;
            }
            if matched {
                break;
            }
            skipped += 1;
        }
        (self.result_row(n, hit, skipped)? == evidence).then_some(())
    }
}
