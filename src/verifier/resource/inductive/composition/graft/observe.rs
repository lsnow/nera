//! Second observation of the frontier from live CFG coordinates. Do not
//! consult the proposed route, cell roles, destinations, or event list.
use super::*;

/// Frozen before any transport. In particular the two no-op executions
/// sharing a return block and the very same reads are not interchangeable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Trace {
    occupied: [bool; 2],
    pub(in crate::verifier) visits: Vec<(VirBlockId, usize)>,
    events: Vec<At>,
    returned: Option<(Delivery<2>, Delivery<2>)>,
}

impl Trace {
    pub(super) fn finish(&mut self, roots: Delivery<2>, children: Delivery<2>) -> Option<()> {
        if self.returned.is_some() {
            return None;
        }
        self.returned = Some((roots, children));
        Some(())
    }

    pub(in crate::verifier) fn roots(&self) -> Option<Delivery<2>> {
        Some(self.returned?.0)
    }

    pub(in crate::verifier) fn source(&self) -> Option<usize> {
        self.events.iter().find_map(|at| match at.event {
            Event::Take(root, _) => Some(root),
            _ => None,
        })
    }

    pub(in crate::verifier) fn matches(
        &self,
        proof: &GraftSummary,
        frontier: &Frontier,
        visits: &mut BTreeMap<VirBlockId, usize>,
    ) -> bool {
        self.occupied == frontier.occupied
            && self.events == frontier.events
            && self
                .returned
                .is_some_and(|(_, children)| children == frontier.delivery)
            && Frontier::movement(proof, &self.events) == Some(frontier.relocation())
            && self
                .visits
                .iter()
                .map(|v| v.0)
                .eq(frontier.blocks.iter().copied())
            && self.visits.iter().all(|&(block, ordinal)| {
                let next = visits.entry(block).or_default();
                *next += 1;
                ordinal == *next - 1
            })
    }
}

impl Path {
    // Read both constructor coordinates, including one whose guard may be
    // skipped. Never infer vacancy from a missing child, or vice versa.
    pub(in crate::verifier) fn trace(&self, memory: &VirMemorySchema) -> Option<Trace> {
        let mut occupied = [false; 2];
        let mut seen = BTreeSet::new();
        let owner = |(p, q): (AbstractPointer, AbstractPermission)| {
            check_node_owner(
                &self.state,
                memory,
                p.memory_access()?,
                p,
                q,
                PermissionAvailability::Available,
            )
            .ok()
        };
        for (i, present) in occupied.iter_mut().enumerate() {
            let root = owner(self.roots[i])?;
            if !seen.insert(root) {
                return None;
            }
            let (range, access) = self.cells[i];
            let link = self
                .state
                .allocation(root)?
                .address_content(range, access)?;
            if let Some(pair) = self.children[i] {
                let id = owner(pair)?;
                let (range, access) = self.cells[2];
                if !seen.insert(id)
                    || link != pair.0
                    || self.state.allocation(id)?.address_content(range, access)? != self.roots[i].0
                {
                    return None;
                }
                *present = true;
            } else if !link.is_exact_null() {
                return None;
            }
        }
        Some(Trace {
            occupied,
            returned: None,
            visits: vec![],
            events: vec![],
        })
    }

    pub(in crate::verifier) fn observe(
        &self,
        f: &VirFunction,
        block: VirBlockId,
        index: usize,
        op: &I,
        memory: &VirMemorySchema,
        out: &mut Trace,
    ) -> Option<()> {
        let ptr = |v| match *self.state.value(v)? {
            AbstractValue::Pointer(p) => Some(p),
            _ => None,
        };
        let permission = |v| match *self.state.value(v)? {
            AbstractValue::Permission(q) => Some(q),
            _ => None,
        };
        let root = |q| self.roots[..2].iter().position(|(_, token)| *token == q);
        let child = |q| {
            self.children
                .iter()
                .flatten()
                .find(|(_, token)| *token == q)
                .copied()
        };
        let cell = |pointer, token| {
            let p = ptr(pointer)?;
            let (i, base) = if let Some(i) = root(token) {
                (i, self.roots[i].0)
            } else {
                (self.children.len(), child(token)?.0)
            };
            if p.provenance() != base.provenance() || p.provenance() != token.provenance() {
                return None;
            }
            let access = base.memory_access()?;
            let VirMemoryTypeKind::Struct { fields } = memory.kind(access.ty)? else {
                return None;
            };
            let layout = memory.layout(access.layout)?;
            let offset = p.offset_bytes().exact_value()?;
            let mut observed = layout.fields.iter().filter(|field| {
                field.offset_bytes == offset
                    && memory
                        .field(field.field)
                        .is_some_and(|x| p.memory_access().is_some_and(|a| a.ty == x.ty))
            });
            let field = observed.next()?.field;
            if observed.next().is_some() {
                return None;
            }
            Some((i, fields.iter().position(|id| *id == field)? as u32))
        };
        let event = match *op {
            I::Load {
                pointer,
                permission: q,
                ..
            } => {
                let (i, field) = cell(pointer, permission(q)?)?;
                Event::Read(i, field)
            }
            I::PermissionDetachAt {
                pointer,
                parent,
                field,
                ..
            } => {
                let i = root(permission(parent)?)?;
                if self.children[i]?.0 != ptr(pointer)? {
                    return None;
                }
                Event::Take(i, field)
            }
            I::Write {
                pointer,
                permission: q,
                value,
                ..
            } => {
                let (i, field) = cell(pointer, permission(q)?)?;
                store::pair(f, block, index)?;
                let p = ptr(value)?;
                let address = if p.is_exact_null() {
                    None
                } else if let Some(k) = self.roots[..2].iter().position(|(v, _)| *v == p) {
                    Some(k)
                } else if self.children.iter().flatten().any(|(v, _)| *v == p) {
                    Some(self.children.len())
                } else {
                    return None;
                };
                Event::Store(i, field, address)
            }
            I::PermissionAttachAt {
                parent,
                field,
                child: c,
            } => {
                child(permission(c)?)?;
                Event::Put(root(permission(parent)?)?, field)
            }
            _ => return Some(()),
        };
        out.events.push(At {
            block,
            index,
            event,
        });
        Some(())
    }
}
