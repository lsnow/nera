//! Optional use-site requirements on the current finite partition. The raw
//! result of a link read can constrain a later access, never supply its token.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Member {
    pub set: u32,
    pub claim: Claim,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Read,
    Write,
}

/// Exactly one requirement for each data access to a member, in program
/// order. `via` additionally requires a still-current same-set link read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Request {
    pub site: VirLocation,
    pub member: Member,
    pub range: ByteRange,
    pub mode: Mode,
    pub via: Option<VirValueId>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    Missing,
    Extra,
    Site,
    Set,
    Revision,
    Binding,
    Range,
    Mode,
    Link,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Read {
    source: Member,
    source_id: Id,
    target: Member,
    cell: ByteRange,
    access: VirMemoryAccess,
}

pub(super) struct Audit<'a> {
    memory: &'a VirMemorySchema,
    requests: std::slice::Iter<'a, Request>,
    reads: BTreeMap<VirValueId, Read>,
}

/// Check a complete local trace, including the underlying partition proof.
/// Insertions and removals at the same site precede the real operation.
pub fn check(
    preview: &VerificationPreview,
    function: VirFunctionId,
    plan: &Plan,
    changes: &[Change],
    requests: &[Request],
    budget: &mut LogicBudget,
) -> Result<Report, E> {
    let memory = preview
        .validated_unit()
        .ok_or(E::Unsupported)?
        .runtime()
        .memory;
    let mut audit = Audit {
        memory,
        requests: requests.iter(),
        reads: BTreeMap::new(),
    };
    let report = walk(
        preview,
        function,
        plan,
        changes,
        Some(&mut audit),
        None,
        budget,
    )?;
    if let Some(extra) = audit.requests.next() {
        return Err(E::Access(extra.site, Failure::Extra));
    }
    Ok(report)
}

impl Audit<'_> {
    pub(super) fn visit(
        &mut self,
        ledger: &Partition,
        site: VirLocation,
        op: &I,
        before: &ResourceState,
        after: &ResourceState,
        budget: &mut LogicBudget,
    ) -> Result<(), E> {
        let (pointer, permission, access, result) = match *op {
            I::Load {
                pointer,
                permission,
                access,
                result,
            } => (pointer, permission, access, Some(result.id)),
            I::Store {
                pointer,
                permission,
                access,
                ..
            }
            | I::Write {
                pointer,
                permission,
                access,
                ..
            }
            | I::Initialize {
                pointer,
                permission,
                access,
                ..
            } => (pointer, permission, access, None),
            _ => return Ok(()),
        };
        let reject = |reason| E::Access(site, reason);
        let Some(AbstractValue::Pointer(p)) = before.value(pointer) else {
            return Err(reject(Failure::Binding));
        };
        let Some(Address::Location(id, offset)) = address(*p) else {
            return Err(reject(Failure::Range));
        };
        let Some(member) = ledger.member(id) else {
            return Ok(());
        };
        charge(budget, 1)?;
        let request = self.requests.next().ok_or(reject(Failure::Missing))?;
        if request.site != site {
            return Err(reject(Failure::Site));
        }
        if request.member.set != member.set {
            return Err(reject(Failure::Set));
        }
        if request.member.claim.revision != member.claim.revision {
            return Err(reject(Failure::Revision));
        }
        // Partition::step checked the exact, exclusive whole owner. The
        // accessed subobject must be in *that* member, not a sibling.
        if request.member.claim.binding != member.claim.binding
            || permission != member.claim.binding.permission
        {
            return Err(reject(Failure::Binding));
        }
        let range = ByteRange::from_start_and_length(
            offset,
            self.memory
                .object_shape(access)
                .map_err(|_| E::Unsupported)?
                .size_bytes(),
        )
        .map_err(|_| reject(Failure::Range))?;
        let mode = if result.is_some() {
            Mode::Read
        } else {
            Mode::Write
        };
        if mode != request.mode {
            return Err(reject(Failure::Mode));
        }
        if range != request.range {
            return Err(reject(Failure::Range));
        }
        if let Some(via) = request.via {
            charge(budget, 1)?;
            let read = self.reads.get(&via).ok_or(reject(Failure::Link))?;
            if read.target != member
                || ledger.member(read.source_id) != Some(read.source)
                || before
                    .allocation(read.source_id)
                    .and_then(|a| a.address_content(read.cell, read.access))
                    .and_then(address)
                    != Some(Address::Location(id, 0))
            {
                return Err(reject(Failure::Link));
            }
        }
        let Some(result) = result else {
            // A write, even one restoring the same address, ends this evidence.
            charge(budget, self.reads.len())?;
            self.reads
                .retain(|_, r| r.source_id != id || !r.cell.overlaps(range));
            return Ok(());
        };
        if let Some(VirMemoryTypeKind::Pointer {
            kind: VirPointerKind::Raw,
            pointee,
            ..
        }) = self.memory.kind(access.ty)
            && let Some(AbstractValue::Pointer(raw)) = after.value(result)
            && let Some(Address::Location(target_id, 0)) = address(*raw)
            && ledger.element(target_id).is_some_and(|a| a.ty == *pointee)
            && let Some(target) = ledger.member(target_id)
            && target.set == member.set
            && before
                .allocation(id)
                .and_then(|a| a.address_content(range, access))
                .and_then(address)
                == address(*raw)
        {
            self.reads.insert(
                result,
                Read {
                    source: member,
                    source_id: id,
                    target,
                    cell: range,
                    access,
                },
            );
        }
        Ok(())
    }
}
