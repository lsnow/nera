//! Closed straight-line caller. Only constants and direct field projections
//! are transparent; every other instruction must be consumed by a rule.
use super::*;
use crate::VirIntegerType;

pub(super) struct Trace<'a> {
    f: VirFunctionId,
    local: LocalTrace<'a>,
    pub spec: &'a Spec,
    cursor: usize,
    pub partition: Partition,
    constants: BTreeMap<Ssa, VirConstant>,
    cells: BTreeMap<Ssa, (Id, Field)>,
    released: Vec<Id>,
    pub node: VirMemoryAccess,
    pub handle: VirMemoryAccess,
}
impl<'a> Trace<'a> {
    pub fn new(f: VirFunctionId, local: LocalTrace<'a>, spec: &'a Spec) -> Result<Self> {
        let m = local.memory;
        let owner = |field| {
            m.field(field)
                .and_then(|x| m.access(x.owner))
                .ok_or(F::Schema)
        };
        let node = owner(spec.count)?;
        let handle = owner(spec.slot)?;
        let fields = |access: VirMemoryAccess| match m.kind(access.ty) {
            Some(VirMemoryTypeKind::Struct { fields }) => Ok(fields),
            _ => Err(F::Schema),
        };
        let ty = |field| m.field(field).and_then(|x| m.kind(x.ty)).ok_or(F::Schema);
        if node == handle
            || fields(handle)?.as_slice() != [spec.slot]
            || !matches!(ty(spec.slot)?,VirMemoryTypeKind::Pointer{kind:VirPointerKind::Raw,pointee,..} if *pointee==node.ty)
        {
            return Err(F::Schema);
        }
        let all = fields(node)?;
        let mut used = BTreeSet::new();
        for field in [spec.count, spec.payload] {
            if !all.contains(&field)
                || !used.insert(field)
                || !matches!(ty(field)?, VirMemoryTypeKind::Integer(VirIntegerType::U64))
            {
                return Err(F::Schema);
            }
        }
        for &field in &spec.links {
            if !used.insert(field) || cell::Cell::resolve(m, node, field).is_none() {
                return Err(F::Schema);
            }
        }
        if all.len() != used.len() {
            return Err(F::Schema);
        }
        Ok(Self {
            f,
            local,
            spec,
            cursor: 0,
            partition: Partition::default(),
            constants: BTreeMap::new(),
            cells: BTreeMap::new(),
            released: vec![],
            node,
            handle,
        })
    }
    pub fn state(&self) -> &'a ResourceState {
        self.cursor
            .checked_sub(1)
            .map_or(self.local.entry, |i| &self.local.states[i])
    }
    pub fn site(&self) -> VirLocation {
        VirLocation::Instruction {
            function: self.f,
            block: self.local.block.id,
            ordinal: self.cursor as u64,
        }
    }
    pub fn last(&self) -> Result<VirLocation> {
        Ok(VirLocation::Instruction {
            function: self.f,
            block: self.local.block.id,
            ordinal: self.cursor.checked_sub(1).ok_or(F::Boundary)? as u64,
        })
    }
    pub fn field(&self, id: Id, field: Field) -> Result<(ByteRange, VirMemoryAccess)> {
        let m = self.local.memory;
        let decl = m.field(field).ok_or(F::Schema)?;
        let element = self.partition.element(id).ok_or(F::Authority)?;
        if decl.owner != element.ty {
            return Err(F::Schema);
        }
        let access = m.access(decl.ty).ok_or(F::Schema)?;
        let offset = m
            .layout(element.layout)
            .and_then(|l| l.fields.iter().find(|x| x.field == field))
            .ok_or(F::Schema)?
            .offset_bytes;
        let range = ByteRange::from_start_and_length(
            offset,
            m.object_shape(access).map_err(|_| F::Schema)?.size_bytes(),
        )
        .map_err(|_| F::Schema)?;
        Ok((range, access))
    }
    pub fn word(&self, id: Id, field: Field) -> Result<u64> {
        let (range, access) = self.field(id, field)?;
        let Some(AbstractValue::U64(v)) = self
            .state()
            .allocation(id)
            .and_then(|a| a.scalar_content(range, access))
        else {
            return Err(F::Count);
        };
        v.exact_value().ok_or(F::Count)
    }
    pub fn link(&self, id: Id, field: Field, to: Option<Id>) -> Result<()> {
        let (range, access) = self.field(id, field)?;
        let addr = self
            .state()
            .allocation(id)
            .and_then(|a| a.address_content(range, access))
            .and_then(address);
        if addr != Some(to.map_or(Address::Null, |x| Address::Location(x, 0))) {
            return Err(F::Transfer);
        }
        Ok(())
    }
    pub fn verify(&self, id: Id, claim: Claim) -> Result<()> {
        let access = self.partition.element(id).ok_or(F::Authority)?;
        if whole::check_head_owner(self.state(), self.local.memory, access, claim.binding) != Ok(id)
            || whole::check_node_initialized(self.state(), id).is_err()
        {
            return Err(F::Authority);
        }
        Ok(())
    }
    fn op(&mut self) -> Result<&'a I> {
        loop {
            let site = self.site();
            let op = &self
                .local
                .block
                .instructions
                .get(self.cursor)
                .ok_or(F::Boundary)?
                .instruction;
            let before = self.state();
            self.cursor += 1;
            match *op {
                I::Constant { result, value } => {
                    self.constants.insert(result.id, value);
                    continue;
                }
                I::FieldAddress {
                    result,
                    base,
                    field,
                    ..
                } => {
                    let id = Id::vir_allocation_site(base);
                    let (range, _) = self.field(id, field)?;
                    let Some(AbstractValue::Pointer(ptr)) = self.state().value(result.id) else {
                        return Err(F::Authority);
                    };
                    if address(*ptr) != Some(Address::Location(id, range.start())) {
                        return Err(F::Authority);
                    }
                    self.cells.insert(result.id, (id, field));
                    continue;
                }
                I::LoanBegin { .. } | I::LoanEnd { .. } => return Ok(op),
                I::Load { permission, .. } if matches!(before.value(permission),Some(AbstractValue::Permission(p)) if matches!(p.authority(),PermissionAuthority::Loan(_))) =>
                {
                    return Ok(op);
                }
                _ => (),
            }
            let event = self
                .partition
                .step(self.local.memory, site, op, before, self.state())?;
            if let Some(Event::Released { id, .. }) = event {
                self.released.push(id);
            }
            return Ok(op);
        }
    }
    pub fn alloc(&mut self, expected: VirMemoryAccess) -> Result<Id> {
        let I::Allocate {
            element,
            pointer_result,
            ..
        } = self.op()?
        else {
            return Err(F::Boundary);
        };
        if *element != expected {
            return Err(F::Schema);
        }
        Ok(Id::vir_allocation_site(pointer_result.id))
    }
    pub fn raw(&mut self, id: Id) -> Result<Ssa> {
        let I::RawAddress { result, base, .. } = self.op()? else {
            return Err(F::Transfer);
        };
        if Id::vir_allocation_site(*base) != id {
            return Err(F::Transfer);
        }
        Ok(result.id)
    }
    pub fn load(&mut self, id: Id, field: Field) -> Result<Ssa> {
        let I::Load {
            result, pointer, ..
        } = self.op()?
        else {
            return Err(F::Boundary);
        };
        if self.cells.get(pointer) != Some(&(id, field)) {
            return Err(F::Path);
        }
        Ok(result.id)
    }
    fn store(&mut self, id: Id, field: Field) -> Result<Ssa> {
        let (dst, v) = match *self.op()? {
            I::Store { pointer, value, .. }
            | I::Initialize { pointer, value, .. }
            | I::Write { pointer, value, .. } => (pointer, value),
            _ => return Err(F::Boundary),
        };
        if self.cells.get(&dst) != Some(&(id, field)) {
            return Err(if field == self.spec.count {
                F::Count
            } else {
                F::Immutable
            });
        }
        Ok(v)
    }
    pub fn write(&mut self, id: Id, field: Field, v: Ssa) -> Result<()> {
        if self.store(id, field)? != v {
            return Err(if field == self.spec.count {
                F::Count
            } else {
                F::Transfer
            });
        }
        Ok(())
    }
    pub fn clear(&mut self, id: Id, field: Field) -> Result<()> {
        let v = self.store(id, field)?;
        if !matches!(self.constants.get(&v), Some(VirConstant::NullPointer(_))) {
            return Err(F::Transfer);
        }
        self.link(id, field, None)
    }
    pub fn init(&mut self, id: Id, field: Field, x: u64) -> Result<()> {
        let v = self.store(id, field)?;
        if self.constants.get(&v) != Some(&VirConstant::U64(x)) {
            return Err(if field == self.spec.count {
                F::Count
            } else {
                F::Immutable
            });
        }
        Ok(())
    }
    pub fn free(&mut self, id: Id) -> Result<()> {
        let I::ObjectDrop {
            pointer, condition, ..
        } = self.op()?
        else {
            return Err(F::Reclaim);
        };
        if Id::vir_allocation_site(*pointer) != id
            || self.constants.get(condition) != Some(&VirConstant::Bool(true))
            || !matches!(self.op()?,I::Free{pointer,..} if Id::vir_allocation_site(*pointer)==id)
            || !symbolic::induction::dead(self.state(), id)
        {
            return Err(F::Reclaim);
        }
        Ok(())
    }
    pub fn transfer(&mut self, id: Id, seal: bool, b: &mut LogicBudget) -> Result<()> {
        let (from, to) = if seal {
            (Place::Independent, Place::Set(0))
        } else {
            (Place::Set(0), Place::Independent)
        };
        let claim = self
            .partition
            .rows()
            .find_map(|(x, _, c)| (x == id).then_some(c))
            .ok_or(F::Authority)?;
        self.partition.change(
            self.state(),
            self.local.memory,
            &Change {
                before: self.site(),
                from,
                to,
                owners: vec![claim],
            },
            b,
        )?;
        if !matches!(self.op()?,I::PermissionMove{source,..} if *source==claim.binding.permission) {
            return Err(F::Boundary);
        }
        Ok(())
    }
    fn check(&mut self, condition: Ssa) -> Result<()> {
        if !matches!(self.op()?,I::Check{condition:c} if *c==condition) {
            return Err(F::Guard);
        }
        Ok(())
    }
    pub fn points_to(&mut self, loaded: Ssa, raw: Ssa) -> Result<()> {
        let I::PointerCompare {
            result,
            left,
            right,
            predicate: Cmp::Equal,
        } = *self.op()?
        else {
            return Err(F::Path);
        };
        if (left, right) != (loaded, raw) && (right, left) != (loaded, raw) {
            return Err(F::Path);
        }
        self.check(result.id)
    }
    fn compare_zero(&mut self, v: Ssa, p: Cmp) -> Result<()> {
        let I::Compare {
            result,
            left,
            right,
            predicate,
        } = *self.op()?
        else {
            return Err(F::Guard);
        };
        if left != v || self.constants.get(&right) != Some(&VirConstant::U64(0)) || predicate != p {
            return Err(F::Guard);
        }
        self.check(result.id)
    }
    pub fn increment(&mut self, id: Id, n: u64, limit: u64, b: &mut LogicBudget) -> Result<bool> {
        let old = self.load(id, self.spec.count)?;
        let I::Call {
            arguments, results, ..
        } = self.op()?
        else {
            return Err(F::Guard);
        };
        let ([count, max], [out]) = (arguments.as_slice(), results.as_slice()) else {
            return Err(F::Guard);
        };
        if *count != old || self.constants.get(max) != Some(&VirConstant::U64(limit)) {
            return Err(F::Guard);
        }
        if n >= limit {
            self.compare_zero(out.id, Cmp::Equal)?;
            return Ok(false);
        }
        let next = Nat(n.into()).apply(Math::Add, Nat(1), b)?.word()?;
        self.compare_zero(out.id, Cmp::NotEqual)?;
        self.write(id, self.spec.count, out.id)?;
        if self.word(id, self.spec.count)? != next {
            return Err(F::Count);
        }
        Ok(true)
    }
    pub fn decrement(&mut self, id: Id, n: u64, b: &mut LogicBudget) -> Result<bool> {
        let old = self.load(id, self.spec.count)?;
        self.compare_zero(old, Cmp::GreaterThan)?;
        let I::WordAdd {
            result,
            left,
            right,
        } = *self.op()?
        else {
            return Err(F::Count);
        };
        if left != old || self.constants.get(&right) != Some(&VirConstant::U64(u64::MAX)) {
            return Err(F::Count);
        }
        let next = Nat(n.into()).apply(Math::Sub, Nat(1), b)?.word()?;
        self.write(id, self.spec.count, result.id)?;
        if self.word(id, self.spec.count)? != next {
            return Err(F::Count);
        }
        self.compare_zero(
            result.id,
            if next == 0 { Cmp::Equal } else { Cmp::NotEqual },
        )?;
        Ok(next == 0)
    }
    pub fn borrow(&mut self, id: Id, b: &mut LogicBudget) -> Result<(Ssa, ByteRange, VirLocation)> {
        let I::LoanBegin {
            effect,
            reference_result,
            permission_result,
        } = *self.op()?
        else {
            return Err(F::Loan);
        };
        let site = self.last()?;
        let (range, access) = self.field(id, self.spec.payload)?;
        let m = self.partition.member(id).ok_or(F::Loan)?;
        if effect.parent.is_some()
            || effect.kind != VirLoanKind::Shared
            || self.cells.get(&effect.source_pointer) != Some(&(id, self.spec.payload))
            || effect.source_permission != m.claim.binding.permission
        {
            return Err(F::Loan);
        }
        // Use the physical algebra's loan check, not a reference count.
        let mut footprint = algebra::ResourceFootprint::default();
        footprint
            .direct_owner(
                self.state(),
                self.local.memory,
                id,
                self.node,
                m.claim.binding,
            )
            .map_err(|_| F::Authority)?;
        footprint.loans_from(self.state(), b).map_err(|e| {
            if e == algebra::Failure::Budget {
                F::Budget
            } else {
                F::Loan
            }
        })?;
        if footprint.loans.len() != 1
            || footprint.loans.get(&effect.loan)
                != Some(&algebra::Borrow {
                    allocation: id,
                    range,
                    kind: VirLoanKind::Shared,
                })
        {
            return Err(F::Loan);
        }
        let I::Load {
            result,
            pointer,
            permission,
            access: actual,
        } = *self.op()?
        else {
            return Err(F::Loan);
        };
        if pointer != reference_result.id || permission != permission_result.id || actual != access
        {
            return Err(F::Loan);
        }
        let I::LoanEnd { effect: end } = *self.op()? else {
            return Err(F::Loan);
        };
        if end.loan != effect.loan
            || end.source_permission != permission
            || end.source_pointer != pointer
        {
            return Err(F::Loan);
        }
        self.verify(id, m.claim)?;
        Ok((result.id, range, site))
    }
    pub fn finish(self, answer: Ssa) -> Result<Vec<Id>> {
        if self.local.block.instructions[self.cursor..]
            .iter()
            .any(|x| !matches!(x.instruction, I::Constant { .. }))
        {
            return Err(F::Boundary);
        }
        if !matches!(&self.local.block.terminator.terminator,VirTerminator::Return{values} if values.as_slice()==[answer])
        {
            return Err(F::Return);
        }
        self.partition
            .finish(self.local.states.last().ok_or(F::Boundary)?)?;
        Ok(self.released)
    }
}
