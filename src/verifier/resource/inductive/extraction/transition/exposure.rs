//! Read-only product at an SSA boundary. The closed word reserves its root;
//! only the independent factor, if any, has a usable permission. Raw addresses
//! and consumed history never select an original or supply a binding.
use super::*;

type Original = (AbstractAllocationId, AbstractPointer, AbstractPermission);

fn original(node: &InductiveInstance) -> Option<Original> {
    let s = node.construction.step()?;
    (s.permission.availability() == PermissionAvailability::Available
        && s.permission.provenance() == AbstractProvenance::Known(s.allocation)
        && s.pointer.provenance() == s.permission.provenance())
    .then_some((s.allocation, s.pointer, s.permission))
}

pub(super) struct Exposure {
    pub holder: PredicateHolder,
    word: Vec<Original>,
    apart: Option<Original>,
}

impl Exposure {
    pub(super) fn read(
        state: &ResourceState,
        root: PredicateBinding,
        apart: Option<PredicateBinding>,
    ) -> Option<Self> {
        let mut roots = state.predicates.inductive.iter().filter(|(_, node)| {
            node.construction
                .step()
                .is_some_and(|s| s.binding == Some(root))
        });
        let (&holder, _) = roots.next()?;
        if roots.next().is_some() || !state.loans.is_empty() {
            return None;
        }
        let word = delivery::word(state, holder, || Ok(()))
            .ok()?
            .into_iter()
            .map(original)
            .collect::<Option<Vec<_>>>()?;
        let (_, address, token) = *word.first()?;
        let reserved = token.with_availability(PermissionAvailability::Consumed);
        if state.value(root.pointer)? != &AbstractValue::Pointer(address)
            || state.value(root.permission)? != &AbstractValue::Permission(reserved)
        {
            return None;
        }
        let member = match (delivery::separate(state).ok()?, apart) {
            (None, None) => None,
            (Some(node), Some(binding)) => {
                let item = original(node)?;
                if node.construction.step()?.binding != Some(binding)
                    || state.value(binding.pointer)? != &AbstractValue::Pointer(item.1)
                    || state.value(binding.permission)? != &AbstractValue::Permission(item.2)
                {
                    return None;
                }
                Some(item)
            }
            _ => return None,
        };
        let mut domain = BTreeSet::new();
        for &(id, _, _) in word.iter().chain(member.iter()) {
            if !domain.insert(id) {
                return None;
            }
        }
        for (&id, value) in state.values() {
            if let AbstractValue::Permission(token) = value
                && token.availability() != PermissionAvailability::Consumed
                && let AbstractProvenance::Known(owner) = token.provenance()
                && domain.contains(&owner)
                && apart.map(|b| b.permission) != Some(id)
            {
                return None;
            }
        }
        Some(Self {
            holder,
            word,
            apart: member,
        })
    }

    pub(super) fn recover(&self, steps: &[InductiveInstance]) -> Option<Delivery> {
        let input = steps.iter().map(original).collect::<Option<Vec<_>>>()?;
        Delivery::recover(&input, &[], &self.word, self.apart.as_slice())
    }

    pub(super) fn to(&self, output: &Self) -> Option<Delivery> {
        if self.holder != output.holder {
            return None;
        }
        Delivery::recover(
            &self.word,
            self.apart.as_slice(),
            &output.word,
            output.apart.as_slice(),
        )
    }
}
