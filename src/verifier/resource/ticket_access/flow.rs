//! Must-facts over a read-only DAG. Only a real comparison's successful
//! branch contributes a guard. At joins keep only common origins and facts.
use super::*;

type Fact = (Guard, Option<u64>);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Receiver,
    ReceiverToken,
    Ticket,
    TicketToken,
    Field(Role),
    Loaded(Role),
    Anchor,
    Word(u64),
    Condition(Fact),
    Element(u64),
    Data,
    Other,
}
use Value as V;

#[derive(Default)]
struct Frame {
    values: BTreeMap<VirValueId, Value>,
    facts: BTreeSet<Fact>,
}
impl Frame {
    fn get(&self, id: VirValueId) -> Value {
        self.values.get(&id).copied().unwrap_or(V::Other)
    }
    fn project(&self, target: &VirBlockTarget, block: &VirBasicBlock, extra: Option<Fact>) -> Self {
        let mut facts = self.facts.clone();
        facts.extend(extra);
        let values = block
            .parameters
            .iter()
            .zip(&target.arguments)
            .map(|(p, a)| (p.id, self.get(*a)))
            .collect();
        Self { values, facts }
    }
    fn meet(&mut self, other: &Self) {
        self.values
            .retain(|id, v| Some(&*v) == other.values.get(id));
        self.facts.retain(|f| other.facts.contains(f));
    }
    fn require(&self, site: VirLocation, i: u64) -> Result<(), E> {
        for guard in [
            Guard::Origin,
            Guard::Index,
            Guard::Occupancy,
            Guard::Generation,
            Guard::Initialized,
        ] {
            if !self
                .facts
                .contains(&(guard, (guard != Guard::Origin).then_some(i)))
            {
                return Err(E::Missing(site, guard));
            }
        }
        Ok(())
    }
    fn apply(
        &mut self,
        schema: &Schema,
        cfg: &FunctionCfgAnalysis,
        site: VirLocation,
        op: &I,
        reads: &mut Vec<Read>,
    ) -> Result<(), E> {
        let (result, value) = match *op {
            I::Constant {
                result,
                value: VirConstant::U64(n),
            } => (result, V::Word(n)),
            I::Constant { result, .. } => (result, V::Other),
            I::FieldAddress {
                result,
                base,
                field,
                ..
            } => {
                let role = *schema.fields.get(&field).ok_or(E::Schema)?;
                let expected = if matches!(role, Role::Origin | Role::Index | Role::Stamp) {
                    V::Ticket
                } else {
                    V::Receiver
                };
                if self.get(base) != expected {
                    return Err(E::Unsupported);
                }
                (result, V::Field(role))
            }
            I::RawAddress {
                result,
                base,
                source_permission,
                ..
            } if self.get(source_permission) == V::ReceiverToken => {
                // A comparison with another receiver field can be safe but
                // cannot establish the declared origin at a later Load.
                let origin = if self.get(base) == V::Field(Role::Anchor) {
                    V::Anchor
                } else {
                    V::Other
                };
                (result, origin)
            }
            I::IndexAddress {
                result,
                base,
                index,
                stride_bytes,
                ..
            } if self.get(base) == V::Field(Role::Array) && schema.stride == stride_bytes => {
                let V::Word(i) = self.get(index) else {
                    return Err(E::Unsupported);
                };
                if i >= schema.length {
                    return Err(E::Schema);
                }
                (result, V::Element(i))
            }
            I::Load {
                result,
                pointer,
                permission,
                ..
            } => {
                let token = self.get(permission);
                let value = match self.get(pointer) {
                    V::Field(Role::Array) => return Err(E::Unsupported),
                    V::Field(r) => {
                        let expected = if matches!(r, Role::Origin | Role::Index | Role::Stamp) {
                            V::TicketToken
                        } else {
                            V::ReceiverToken
                        };
                        if token != expected {
                            return Err(E::Authority(site));
                        }
                        V::Loaded(r)
                    }
                    V::Element(i) if token == V::ReceiverToken => {
                        self.require(site, i)?;
                        reads.push(schema.read(cfg, site, i, pointer, permission)?);
                        V::Data
                    }
                    _ => return Err(E::Authority(site)),
                };
                (result, value)
            }
            I::PointerCompare {
                result,
                predicate: C::Equal,
                left,
                right,
            } => {
                let value = match (self.get(left), self.get(right)) {
                    (V::Anchor, V::Loaded(Role::Origin)) | (V::Loaded(Role::Origin), V::Anchor) => {
                        V::Condition((Guard::Origin, None))
                    }
                    _ => V::Other,
                };
                (result, value)
            }
            I::Compare {
                result,
                predicate,
                left,
                right,
            } => (
                result,
                compare(predicate, self.get(left), self.get(right), schema.occupied),
            ),
            // An assertion is not a substitute for a guard that can skip the read.
            I::Check { .. } => return Ok(()),
            // No stale observations across writes, calls or loan changes.
            _ => return Err(E::Unsupported),
        };
        self.values.insert(result.id, value);
        Ok(())
    }
}

fn compare(predicate: C, a: Value, b: Value, occupied: u64) -> Value {
    use Role::*;
    use V::{Loaded, Word};
    let (guard, index) = match (predicate, a, b) {
        (C::Equal, Loaded(Index), Word(i)) | (C::Equal, Word(i), Loaded(Index)) => {
            (Guard::Index, i)
        }
        (C::Equal, Loaded(Occupancy(i)), Word(n)) | (C::Equal, Word(n), Loaded(Occupancy(i)))
            if n == occupied =>
        {
            (Guard::Occupancy, i)
        }
        (C::Equal, Loaded(Generation(i)), Loaded(Stamp))
        | (C::Equal, Loaded(Stamp), Loaded(Generation(i))) => (Guard::Generation, i),
        (C::GreaterThan, Loaded(Count), Word(i)) | (C::LessThan, Word(i), Loaded(Count)) => {
            (Guard::Initialized, i)
        }
        _ => return V::Other,
    };
    V::Condition((guard, Some(index)))
}

fn edges(t: &T) -> impl Iterator<Item = &VirBlockTarget> {
    match t {
        T::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        T::Jump { target } => [Some(target), None],
        T::Return { .. } => [None, None],
    }
    .into_iter()
    .flatten()
}

pub(super) fn walk(
    f: &VirFunction,
    cfg: &FunctionCfgAnalysis,
    schema: &Schema,
    budget: &mut LogicBudget,
) -> Result<Vec<Read>, E> {
    charge(budget, f.blocks.len())?;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    let mut incoming = BTreeMap::<VirBlockId, usize>::new();
    for b in &f.blocks {
        for edge in edges(&b.terminator.terminator) {
            *incoming.entry(edge.block).or_default() += 1;
        }
    }
    if incoming.contains_key(&f.entry) {
        return Err(E::Unsupported);
    }
    let params = &blocks[&f.entry].parameters;
    let entry = Frame {
        values: params
            .iter()
            .map(|v| v.id)
            .zip([V::Receiver, V::ReceiverToken, V::Ticket, V::TicketToken])
            .collect(),
        ..Default::default()
    };
    let mut pending = BTreeMap::from([(f.entry, entry)]);
    let mut ready = vec![f.entry];
    let mut reads = vec![];
    let mut visited = 0;
    while let Some(id) = ready.pop() {
        visited += 1;
        let b = blocks[&id];
        let mut frame = pending.remove(&id).ok_or(E::Unsupported)?;
        for (ordinal, op) in b.instructions.iter().enumerate() {
            charge(budget, 1)?;
            let site = VirLocation::Instruction {
                function: f.id,
                block: id,
                ordinal: ordinal as u64,
            };
            frame.apply(schema, cfg, site, &op.instruction, &mut reads)?;
        }
        let t = &b.terminator.terminator;
        if let T::Return { values } = t {
            let [word, token, storage] = values.as_slice() else {
                return Err(E::Unsupported);
            };
            if !matches!(frame.get(*word), V::Data | V::Word(0))
                || frame.get(*token) != V::ReceiverToken
                || frame.get(*storage) != V::TicketToken
            {
                return Err(E::Unsupported);
            }
        }
        for (n, target) in edges(t).enumerate() {
            charge(budget, target.arguments.len() + 1)?;
            let extra = match t {
                T::Branch { condition, .. } if n == 0 => match frame.get(*condition) {
                    V::Condition(fact) => Some(fact),
                    _ => None,
                },
                _ => None,
            };
            let next = frame.project(target, blocks[&target.block], extra);
            pending
                .entry(target.block)
                .and_modify(|old| old.meet(&next))
                .or_insert(next);
            let count = incoming.get_mut(&target.block).ok_or(E::Unsupported)?;
            *count -= 1;
            if *count == 0 {
                ready.push(target.block)
            }
        }
    }
    if visited != blocks.len() {
        return Err(E::Unsupported);
    }
    reads.sort_by_key(|r| r.slot);
    Ok(reads)
}
