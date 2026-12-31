//! Recover one constructor result from the physical observations, without
//! consulting the proposed case, symbolic boundary or public selector policy.
use super::*;
use Node::*;

impl Cut {
    // The child input and the result must each be an entire owner pair.
    // The two formal names are local to this induction step, not ABI slots.
    pub(in crate::verifier) fn outcome(&self) -> Option<bool> {
        let [(_, Some(a)), (_, Some(p)), _] = self.arguments.as_slice() else {
            return None;
        };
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
        (child == CHILD
            && self.child.allocation == child
            && self.child.base == 0
            && payload_offsets.is_empty()
            && self.exposed.formal == ResourceName::InductiveChild { parameter }
            && self.exposed.base == 0
            && self.exposed.size == self.child.size
            && self.exposed.allocation == if hit { SELECTED } else { REST }
            && (!hit || self.exposed.allocation == result)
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
        if let Some(cut) = &self.cut {
            let hit = cut.outcome()?;
            descent = Some(hit);
            // The IH owns all internal changes. On a hit, the former tail
            // is no longer nameable and the direct child is opaque again.
            let binding = Strict::bind(Root, |n| self.prefix.read(n)?)?;
            let returned = if hit { Selected } else { binding.child };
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
