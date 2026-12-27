//! Symbolic evaluation of a deliberately small VIR fragment. All other
//! instruction effects fail closed. Only the map obligations supply abstract
//! load values; changing even a single load coordinate invalidates the proof.
use super::*;

pub(super) struct Program<'a> {
    pub f: &'a VirFunction,
    pub cfg: &'a FunctionCfgAnalysis,
    pub memory: &'a VirMemorySchema,
    pub spec: &'a Spec,
    pub loops: BTreeMap<VirBlockId, &'a VirLoopBoundary>,
    pub order: Option<[VirFieldId; 2]>,
}
/// Location of the real state, not a projection of the expected model.
pub(super) struct Point {
    pub site: VirLocation,
    pub retiring: Option<Pos>,
    pub holders: BTreeMap<Pos, (Id, VirMemoryAccess, PredicateBinding)>,
}
#[derive(Clone, Copy)]
pub(super) struct Object {
    pub id: Id,
    pub access: VirMemoryAccess,
    pub live: bool,
}
pub(super) type Env = BTreeMap<Ssa, Value>;
pub(super) struct Machine<'a> {
    pub program: &'a Program<'a>,
    pub objects: Vec<Object>,
    pub env: Env,
    pub tape: Tape,
    pub mode: Option<(u64, bool)>,
    pub doubled: BTreeSet<u64>,
    dropping: Option<Pos>,
    pub released: Vec<Id>,
    points: Vec<Point>,
}
impl Program<'_> {
    pub fn block(&self, id: VirBlockId) -> Result<&VirBasicBlock> {
        self.f
            .blocks
            .iter()
            .find(|x| x.id == id)
            .ok_or(F::Unsupported)
    }
    fn schema(&self, access: VirMemoryAccess, length: Option<u64>) -> Result<()> {
        let m = self.memory;
        let c = self.spec.columns;
        let raw = |ty| match m.kind(ty) {
            Some(VirMemoryTypeKind::Pointer {
                pointee,
                kind: VirPointerKind::Raw,
                ..
            }) => Ok(*pointee),
            _ => Err(F::Schema),
        };
        let get = |id| m.field(id).map(|f| f.ty).ok_or(F::Schema);
        let node = match (m.kind(access.ty), length) {
            (Some(VirMemoryTypeKind::Array { element, length }), Some(n)) if *length == n => {
                raw(*element)?
            }
            (_, None) => access.ty,
            _ => return Err(F::Schema),
        };
        let Some(VirMemoryTypeKind::Struct { fields }) = m.kind(node) else {
            return Err(F::Schema);
        };
        if let Some([prev, next]) = self.order
            && (prev == next
                || [prev, next].contains(&c.link)
                || !fields.contains(&prev)
                || !fields.contains(&next)
                || raw(get(prev)?)? != node
                || raw(get(next)?)? != node)
        {
            return Err(F::Schema);
        }
        if fields.len() != 3 + self.order.map_or(0, |_| 2)
            || ![c.key, c.value, c.link].iter().all(|f| fields.contains(f))
            || !matches!(
                m.kind(get(c.key)?),
                Some(VirMemoryTypeKind::Integer(VirIntegerType::Usize))
            )
            || !matches!(
                m.kind(get(c.value)?),
                Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
            )
            || raw(get(c.link)?)? != node
        {
            return Err(F::Schema);
        }
        Ok(())
    }
    pub fn verify(
        &self,
        tape: Tape,
        answer: Value,
        b: &mut LogicBudget,
    ) -> Result<(Report, Vec<Point>)> {
        let mut block = self.block(self.f.entry)?;
        let [n, q] = block.parameters.as_slice() else {
            return Err(F::Schema);
        };
        if n.ty != crate::VirType::U64 || q.ty != crate::VirType::U64 {
            return Err(F::Schema);
        }
        let mut m = Machine {
            program: self,
            objects: vec![],
            env: [
                (n.id, Word(Width(1))),
                (q.id, Word(self.spec.query.lookup())),
            ]
            .into(),
            tape,
            mode: None,
            points: vec![],
            doubled: BTreeSet::new(),
            dropping: None,
            released: vec![],
        };
        let mut visited = BTreeSet::new();
        let mut migrations = vec![];
        loop {
            if !visited.insert(block.id) {
                return Err(F::Backedge);
            }
            if let Some(boundary) = self.loops.get(&block.id) {
                let Some(Cycle(cut)) = m.tape.pop_front() else {
                    return Err(F::Prefix);
                };
                migrations.push(m.induct(boundary, &cut, b)?);
            }
            match m.block(block, b)? {
                Some(id) => block = self.block(id)?,
                None => break,
            }
        }
        if !m.tape.is_empty() || m.objects.iter().any(|o| o.live) || m.dropping.is_some() {
            return Err(F::Release);
        }
        let VirTerminator::Return { values } = &block.terminator.terminator else {
            return Err(F::Return);
        };
        let [v] = values.as_slice() else {
            return Err(F::Return);
        };
        if m.read(*v)? != answer {
            return Err(F::Return);
        }
        let answer = if let Payload(p, v) = answer {
            Some((m.objects[p].id, v))
        } else {
            None
        };
        Ok((
            Report {
                migrations,
                answer,
                released: m.released,
                logic_steps: 0,
            },
            m.points,
        ))
    }
}
impl<'a> Machine<'a> {
    pub fn fork(&self, tape: Tape, mode: (u64, bool)) -> Self {
        Self {
            program: self.program,
            objects: self.objects.clone(),
            env: self.env.clone(),
            tape,
            mode: Some(mode),
            points: vec![],
            doubled: BTreeSet::new(),
            dropping: None,
            released: vec![],
        }
    }
    fn mark(
        &mut self,
        site: (VirBlockId, usize),
        retiring: Option<Pos>,
        b: &mut LogicBudget,
    ) -> Result<()> {
        // One scan of the current SSA environment, with the same vector
        // charging granularity as parallel edge substitution.
        b.charge(1 + self.objects.len() + self.env.len().div_ceil(8))?;
        let mut roots = BTreeMap::new();
        let mut tokens = BTreeMap::new();
        for (&ssa, &value) in &self.env {
            match value {
                Root(i) => {
                    roots.insert(i, ssa);
                }
                Token(i) if tokens.insert(i, ssa).is_some() => return Err(F::Authority),
                _ => (),
            }
        }
        let mut holders = BTreeMap::new();
        for (i, obj) in self.objects.iter().enumerate().filter(|(_, o)| o.live) {
            holders.insert(
                i,
                (
                    obj.id,
                    obj.access,
                    PredicateBinding {
                        pointer: *roots.get(&i).ok_or(F::Authority)?,
                        permission: *tokens.get(&i).ok_or(F::Authority)?,
                    },
                ),
            );
        }
        self.points.push(Point {
            site: VirLocation::Instruction {
                function: self.program.f.id,
                block: site.0,
                ordinal: site.1 as u64,
            },
            retiring,
            holders,
        });
        Ok(())
    }
    pub fn read(&self, v: Ssa) -> Result<Value> {
        self.env.get(&v).copied().ok_or(F::Guard)
    }
    fn word(&self, v: Ssa) -> Result<Term> {
        if let Word(w) = self.read(v)? {
            Ok(w)
        } else {
            Err(F::Guard)
        }
    }
    fn root(&self, v: Ssa) -> Result<Pos> {
        let Root(i) = self.read(v)? else {
            return Err(F::Authority);
        };
        if !self.objects[i].live {
            return Err(F::Release);
        }
        Ok(i)
    }
    fn permission(&self, v: Ssa, i: Pos) -> Result<()> {
        if self.read(v)? != Token(i) || !self.objects[i].live {
            return Err(F::Authority);
        }
        Ok(())
    }
    fn cell(&self, v: Ssa, token: Ssa) -> Result<Cell> {
        let Address(c) = self.read(v)? else {
            return Err(F::Access);
        };
        self.permission(token, c.base())?;
        Ok(c)
    }
    fn compare(&self, l: Ssa, r: Ssa, p: Cmp) -> Result<bool> {
        match (self.read(l)?, self.read(r)?, p, self.mode) {
            (Raw(a), Raw(b), Cmp::Equal | Cmp::NotEqual, _) => Ok((a == b) == (p == Cmp::Equal)),
            (Word(Cursor), Word(Width(n)), Cmp::LessThan, Some((f, _))) if n == f => Ok(true),
            (Word(Key), Word(Width(n)), Cmp::LessThan, Some((f, inside))) if n == 2 * f => {
                Ok(inside)
            }
            (Payload(_, v), Word(c), _, _) | (Word(c), Payload(_, v), _, _)
                if matches!(p, Cmp::Equal | Cmp::NotEqual) && self.program.order.is_some() =>
            {
                self.program.spec.capacity.compare(Lit(v), c, p)
            }
            (Word(a), Word(c), _, _) => self.program.spec.capacity.compare(a, c, p),
            _ => Err(F::Guard),
        }
    }
    fn allocate(
        &mut self,
        site: (VirBlockId, usize),
        binding: PredicateBinding,
        access: VirMemoryAccess,
        b: &mut LogicBudget,
    ) -> Result<()> {
        let Some(Allocate(p, length)) = self.tape.pop_front() else {
            return Err(F::Access);
        };
        self.program.schema(access, length)?;
        let id = Id::vir_allocation_site(binding.pointer);
        if self.mode.is_some() || p != self.objects.len() || self.objects.iter().any(|o| o.id == id)
        {
            return Err(F::Duplicate);
        }
        let block = self.program.cfg.block(site.0).ok_or(F::Authority)?;
        let cases = block.instruction_conditional_states()[site.1].cases();
        if cases.is_empty() {
            return Err(F::Authority);
        }
        for state in cases {
            b.charge(1)?;
            if whole::check_head_owner(state, self.program.memory, access, binding) != Ok(id) {
                return Err(F::Authority);
            }
        }
        self.objects.push(Object {
            id,
            access,
            live: true,
        });
        self.env.insert(binding.pointer, Root(p));
        self.env.insert(binding.permission, Token(p));
        Ok(())
    }
    fn release(
        &mut self,
        site: (VirBlockId, usize),
        binding: PredicateBinding,
        b: &mut LogicBudget,
    ) -> Result<()> {
        let i = self.root(binding.pointer)?;
        self.permission(binding.permission, i)?;
        if self.mode.is_some()
            || self.dropping.take() != Some(i)
            || self.tape.pop_front() != Some(Free(i))
        {
            return Err(F::Release);
        }
        let block = self.program.cfg.block(site.0).ok_or(F::Release)?;
        let states = block.instruction_conditional_states();
        let before = site
            .1
            .checked_sub(1)
            .map_or(block.entry_conditional_state(), |j| &states[j]);
        let obj = &mut self.objects[i];
        if before.cases().is_empty() || states[site.1].cases().is_empty() {
            return Err(F::Release);
        }
        for state in before.cases() {
            b.charge(1)?;
            if whole::check_head_owner(state, self.program.memory, obj.access, binding)
                != Ok(obj.id)
            {
                return Err(F::Authority);
            }
        }
        for state in states[site.1].cases() {
            b.charge(1)?;
            let dead = state.allocation(obj.id).ok_or(F::Release)?;
            let Some(AbstractValue::Permission(token)) = state.value(binding.permission) else {
                return Err(F::Release);
            };
            if dead.liveness() != LivenessState::Dead
                || dead.ownership() != OwnershipState::Unowned
                || token.availability() != PermissionAvailability::Consumed
                || token.provenance() != AbstractProvenance::Known(obj.id)
            {
                return Err(F::Release);
            }
        }
        self.released.push(obj.id);
        obj.live = false;
        Ok(())
    }
    pub fn block(
        &mut self,
        block: &VirBasicBlock,
        b: &mut LogicBudget,
    ) -> Result<Option<VirBlockId>> {
        b.charge(1 + block.instructions.len())?;
        for (i, spanned) in block.instructions.iter().enumerate() {
            let site = (block.id, i);
            if self.dropping.is_some() && !matches!(spanned.instruction, I::Free { .. }) {
                return Err(F::Release);
            }
            let (out, value) = match spanned.instruction {
                I::Constant { result, value } => (
                    result,
                    match value {
                        VirConstant::NullPointer(_) => Raw(None),
                        VirConstant::U64(v) => Word(Lit(v)),
                        VirConstant::Bool(v) => Bool(v),
                    },
                ),
                I::Allocate {
                    pointer_result,
                    permission_result,
                    element,
                    ..
                } => {
                    self.allocate(
                        site,
                        PredicateBinding {
                            pointer: pointer_result.id,
                            permission: permission_result.id,
                        },
                        element,
                        b,
                    )?;
                    continue;
                }
                I::RawAddress {
                    result,
                    base,
                    source_permission,
                    ..
                } => {
                    let p = self.root(base)?;
                    self.permission(source_permission, p)?;
                    (result, Raw(Some(p)))
                }
                I::Compare {
                    result,
                    left,
                    right,
                    predicate,
                }
                | I::PointerCompare {
                    result,
                    left,
                    right,
                    predicate,
                } => (result, Bool(self.compare(left, right, predicate)?)),
                I::WordAdd {
                    result,
                    left,
                    right,
                } => {
                    let term = match (self.word(left)?, self.word(right)?) {
                        (Width(x), Width(y)) if x == y => {
                            let f = x.checked_add(y).ok_or(F::Overflow)?;
                            self.program.spec.capacity.times(f)?;
                            self.doubled.insert(x);
                            Width(f)
                        }
                        (Cursor, Lit(1)) | (Lit(1), Cursor) => Successor,
                        (Lit(x), Lit(y)) => Lit(x.checked_add(y).ok_or(F::Overflow)?),
                        _ => return Err(F::Capacity),
                    };
                    (result, Word(term))
                }
                I::FieldAddress {
                    result,
                    base,
                    field,
                    ..
                } => (result, Address(Field(self.root(base)?, field))),
                I::IndexAddress {
                    result,
                    base,
                    index,
                    bounds: VirIndexBounds::Array { .. },
                    ..
                } => (result, Address(Head(self.root(base)?, self.word(index)?))),
                I::Load {
                    result,
                    pointer,
                    permission,
                    ..
                } => {
                    let c = self.cell(pointer, permission)?;
                    // Within one opened step there is only one index per
                    // slab, and distinct fields are disjoint. Allow prefetch
                    // across independent events, never a prior write to c.
                    // This does not commute events across an operation cut.
                    let pos = if self.mode.is_some() {
                        self.tape
                            .iter()
                            .take_while(|e| !matches!(e,Write(at,_) if *at==c))
                            .position(|e| matches!(e,Read(at,_) if *at==c))
                            .ok_or(F::Link)?
                    } else {
                        0
                    };
                    let Some(Read(cell, v)) = self.tape.remove(pos) else {
                        return Err(F::Access);
                    };
                    if cell != c {
                        return Err(F::Link);
                    }
                    (result, v)
                }
                I::Initialize {
                    pointer,
                    value,
                    permission,
                    ..
                }
                | I::Write {
                    pointer,
                    value,
                    permission,
                    ..
                }
                | I::Store {
                    pointer,
                    value,
                    permission,
                    ..
                } => {
                    let dst = self.cell(pointer, permission)?;
                    let v = self.read(value)?;
                    if let Some(Patch(cells)) = self.tape.front_mut() {
                        b.charge(cells.len())?;
                        let i = cells.iter().position(|x| *x == (dst, v)).ok_or(F::Patch)?;
                        cells.swap_remove(i);
                        if cells.is_empty() {
                            self.tape.pop_front();
                        }
                        continue;
                    }
                    match self.tape.pop_front() {
                        Some(Init(p, j)) => {
                            if dst != Head(p, Lit(j)) || v != Raw(None) {
                                return Err(F::Prefix);
                            }
                        }
                        Some(Write(c, x)) if dst == c && v == x => (),
                        _ => return Err(F::Link),
                    }
                    continue;
                }
                I::Check { condition }
                    if self.program.order.is_some() && self.read(condition)? == Bool(true) =>
                {
                    continue;
                }
                I::PermissionMove { result, source } if self.program.order.is_some() => {
                    let Some(Seal(p)) = self.tape.pop_front() else {
                        return Err(F::Boundary);
                    };
                    self.permission(source, p)?;
                    self.env.remove(&source);
                    self.env.insert(result.id, Token(p));
                    self.mark(site, None, b)?;
                    continue;
                }
                I::ObjectDrop {
                    pointer,
                    permission,
                    condition,
                    ..
                } => {
                    let p = self.root(pointer)?;
                    self.permission(permission, p)?;
                    if self.mode.is_some() || self.read(condition)? != Bool(true) {
                        return Err(F::Release);
                    }
                    if matches!(self.tape.front(), Some(Patch(_))) {
                        // The scheduled victim is still a member; an unrelated
                        // lexical cleanup instead crossed an open boundary.
                        return Err(if self.tape.get(1) == Some(&Free(p)) {
                            F::Membership
                        } else {
                            F::Boundary
                        });
                    }
                    if self.program.order.is_some()
                        && matches!(
                            self.program.memory.kind(self.objects[p].access.ty),
                            Some(VirMemoryTypeKind::Struct { .. })
                        )
                    {
                        self.mark(site, Some(p), b)?;
                    }
                    self.dropping = Some(p);
                    continue;
                }
                I::Free {
                    pointer,
                    permission,
                } => {
                    self.release(
                        site,
                        PredicateBinding {
                            pointer,
                            permission,
                        },
                        b,
                    )?;
                    continue;
                }
                I::DropOwn { .. } if self.program.order.is_some() => return Err(F::Boundary),
                _ => return Err(F::Unsupported),
            };
            self.env.insert(out.id, value);
        }
        let target = match &block.terminator.terminator {
            VirTerminator::Return { .. } => return Ok(None),
            VirTerminator::Jump { target } => target,
            VirTerminator::Branch {
                condition,
                then_target,
                else_target,
            } => match self.read(*condition)? {
                Bool(true) => then_target,
                Bool(false) => else_target,
                _ => return Err(F::Guard),
            },
        };
        let next = self.program.block(target.block)?;
        // One additional tape unit per eight parallel SSA copies (rounded
        // up per edge). This is separate from the block and instruction fee.
        b.charge(target.arguments.len().div_ceil(8))?;
        self.env = next
            .parameters
            .iter()
            .zip(&target.arguments)
            .map(|(param, arg)| Ok((param.id, self.read(*arg)?)))
            .collect::<Result<_>>()?;
        Ok(Some(next.id))
    }
}
