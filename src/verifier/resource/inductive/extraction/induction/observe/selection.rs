//! Recover one constructor result from the physical observations, without
//! consulting the proposed case, symbolic boundary or public selector policy.
use super::*;
use Node::Root;

impl Cut {
    // The child input and the result must each be an entire owner pair.
    // The two formal names are local to this induction step, not ABI slots.
    pub(super) fn outcome(&self, input: Strict<AbstractAllocationId>) -> Option<bool> {
        let [pointer, permission] = self.owner_slots;
        let a = self.arguments.get(pointer)?.1.as_ref()?;
        let p = self.arguments.get(permission)?.1.as_ref()?;
        let [r, q] = self.results.as_slice() else {
            return None;
        };
        let pair = |a: &AbstractValue, p: &AbstractValue| {
            let (AbstractValue::Pointer(a), AbstractValue::Permission(p)) = (*a, *p) else {
                return None;
            };
            let token = AbstractPermission::new(
                a.provenance(),
                crate::AbstractByteRange::Exact(ByteRange::new(0, self.child.size).ok()?),
                AccessPermission::Write,
                FreeCapability::Yes,
            );
            if p != token || a.offset_bytes().exact_value() != Some(0) {
                return None;
            }
            id(a.provenance())
        };
        let child = pair(a, p)?;
        let result = pair(r, q)?;
        let hit = result != child;
        let ResourceName::Input {
            parameter,
            ref payload_offsets,
        } = self.child.formal
        else {
            return None;
        };
        input.reclose(&[input.parent, input.child, input.tail], result)?;
        (child == input.child
            && self.arguments.len() == 3
            && parameter == pointer
            && self.child.allocation == child
            && self.child.base == 0
            && payload_offsets.is_empty()
            && self.exposed.formal == ResourceName::InductiveChild { parameter }
            && self.exposed.base == 0
            && self.exposed.size == self.child.size
            && self.exposed.allocation == if hit { result } else { input.tail }
            && matches!(self.exposed.allocation, AbstractAllocationId::External(_))
            && self.detached == hit)
            .then_some(hit)
    }
}

impl Trace {
    pub(in crate::verifier) fn selection(&self) -> Option<Case> {
        Some(self.recovered()?.0)
    }

    pub(in crate::verifier::resource::inductive::extraction) fn recovered(
        &self,
    ) -> Option<(Case, Option<word::Cut>)> {
        self.check_transport(false)?;
        let (&carrier, held) = self.transport.split_first()?;
        if self.returned != Some(carrier) {
            return None;
        }
        let input = self.input(false)?;
        let open = !self.prefix.closed();
        let mut before = Cells::new();
        let mut after = Cells::new();
        let mut local = None;
        let mut descent = None;
        if self.cut.is_some() {
            let hit = self.outcome()?;
            descent = Some(hit);
            // The IH owns all internal changes. On a hit, the former tail
            // is no longer nameable and the direct child is opaque again.
            let binding = Strict::bind(Root, |n| self.prefix.read(n)?)?;
            let returned = if hit {
                Node::fresh(|n| input.contains(&n))?
            } else {
                binding.child
            };
            let remaining = binding.reclose(input, returned)?;
            if hit {
                if carrier != returned || held != remaining {
                    return None;
                }
            } else if self.transport != remaining {
                return None;
            }
        } else {
            word::expose(&mut before, input, true, open)?;
            if carrier == Root {
                if self.transport != input {
                    return None;
                }
                after.clone_from(&before);
            } else {
                let gap = word::Cut::recover(held, &[carrier], input)?;
                if gap.interior(input)? != &carrier {
                    return None;
                }
                word::expose(&mut after, held, true, open)?;
                word::expose(&mut after, &[carrier], false, false)?;
                local = Some(gap);
            }
        }
        if open != (local.is_some() || descent.is_some()) {
            return None;
        }
        self.check_stores(before, after)?;
        Some((
            Case::classify(self.successor(Root)?, local.is_some(), descent),
            local,
        ))
    }
}
