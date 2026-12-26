//! Snapshot the actual owner, live membership book and heap at one closed
//! boundary. Never use the proposed final list as evidence for a field value.
use super::super::super::cell::Cell;
use super::super::Failure as F;
use super::*;
use crate::verifier::resource::algebra::{self, Carrier, Group, LinkFact, Owner, Seal};

pub(super) fn capture(
    trace: &Trace<'_>,
    element: VirMemoryAccess,
    spec: &Spec,
    book: &fields::Book,
    b: &mut LogicBudget,
) -> Result<ResourceFootprint, Failure> {
    let state = trace.state();
    let mut out = ResourceFootprint::default();
    for (&id, (_, claim)) in &trace.claims {
        spend(b, 1 + spec.hooks.len() * 2)?;
        let binding = claim.binding;
        if whole::check_head_owner(state, trace.memory, element, binding) != Ok(id) {
            return Err(F::Coverage.into());
        }
        let bytes = ByteRange::new(0, state.allocation(id).ok_or(F::Coverage)?.size_bytes())
            .map_err(|_| F::Coverage)?;
        let mut groups = BTreeMap::new();
        for (&hook, h) in &spec.hooks {
            let stamp = book.get(id, hook)?;
            let mut observe = |field| {
                let cell = Cell::resolve(trace.memory, element, field).ok_or(F::Schema)?;
                let value = cell.contents(state, id).ok_or(F::Frame(trace.site(), id))?;
                if out
                    .facts
                    .insert(
                        (id, field),
                        LinkFact {
                            stamp,
                            range: cell.range,
                            value,
                        },
                    )
                    .is_some()
                {
                    return Err(F::Schema);
                }
                Ok((field, cell.range))
            };
            groups.insert(
                hook,
                Group {
                    stamp,
                    cells: vec![observe(h.prev)?, observe(h.next)?],
                },
            );
        }
        out.insert(
            id,
            Owner {
                element,
                bytes,
                carrier: Carrier::Direct(binding),
                seal: Seal::Local,
                groups,
            },
        )
        .map_err(|_| F::Coverage)?;
    }
    out.loans_from(state, b).map_err(|e| {
        if e == algebra::Failure::Budget {
            F::Budget
        } else {
            F::Unsupported
        }
    })?;
    Ok(out)
}
