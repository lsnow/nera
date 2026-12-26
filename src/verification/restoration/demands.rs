//! Infer uses from direct typed projections and the one incoming carrier.
//! A reborrow is a closed demand only if it actually flows to a matching
//! predicate interface and the returned authority is ended on this path.
use super::*;

struct Reborrow {
    start: usize,
    pointer: VirValueId,
    token: VirValueId,
    called: bool,
}

pub(super) struct Uses {
    pub needs: Vec<Need>,
    pub exit: Binding,
}

pub(super) fn scan(
    unit: &ResolvedVirUnit<'_>,
    function: VirFunctionId,
    b: &VirBasicBlock,
    protocol: Protocol,
    mut binding: Binding,
    budget: &mut LogicBudget,
) -> Result<Uses> {
    let block = b.id;
    let mut needs = vec![];
    let mut places = BTreeSet::from([binding.pointer]);
    let mut loan: Option<Reborrow> = None;
    for (i, op) in b.instructions.iter().enumerate() {
        charge(budget, 1)?;
        let site = Site::Instruction {
            function,
            block,
            ordinal: i as u64,
        };
        match &op.instruction {
            I::FieldAddress { result, base, .. } | I::IndexAddress { result, base, .. }
                if places.contains(base) =>
            {
                places.insert(result.id);
            }
            I::Load {
                pointer,
                permission,
                ..
            }
            | I::Write {
                pointer,
                permission,
                ..
            }
            | I::Store {
                pointer,
                permission,
                ..
            }
            | I::Initialize {
                pointer,
                permission,
                ..
            } => {
                if loan.is_some() {
                    return Err(Error::Loan(site));
                }
                if !places.contains(pointer) || *permission != binding.permission {
                    return Err(Error::Binding(site));
                }
                needs.push(Need::before(
                    function,
                    block,
                    i,
                    binding,
                    site,
                    Reason::Access,
                ));
            }
            I::PermissionMove { source, result }
                if protocol.owner_pointer.is_some() && loan.is_none() =>
            {
                if *source != binding.permission {
                    return Err(Error::Binding(site));
                }
                needs.push(Need::before(
                    function,
                    block,
                    i,
                    binding,
                    site,
                    Reason::Move,
                ));
                binding.permission = result.id;
            }
            I::LoanReborrowAuthority {
                effect,
                reference_result,
                permission_result,
                ..
            } => {
                if loan.is_some()
                    || effect.source_pointer != binding.pointer
                    || effect.source_permission != binding.permission
                {
                    return Err(Error::Loan(site));
                }
                loan = Some(Reborrow {
                    start: i,
                    pointer: reference_result.id,
                    token: permission_result.id,
                    called: false,
                });
            }
            I::Call {
                target,
                arguments,
                results,
            } => {
                let bad = Error::Call(site);
                let l = loan.as_mut().ok_or(bad)?;
                let callee = unit.runtime().call_target_id(target).ok_or(bad)?;
                let contract = Protocol::resolve(unit.as_unit(), callee).map_err(|_| bad)?;
                if l.called
                    || callee == function
                    || contract.predicate != protocol.predicate
                    || contract.owner_pointer.is_some()
                    || arguments.get(contract.pointer) != Some(&l.pointer)
                    || arguments.get(contract.permission) != Some(&l.token)
                {
                    return Err(bad);
                }
                needs.push(Need::before(
                    function,
                    block,
                    l.start,
                    binding,
                    site,
                    Reason::Call,
                ));
                l.token = results.get(contract.returned).ok_or(bad)?.id;
                l.called = true;
            }
            I::LoanEndAuthority { effect } => {
                let l = loan.take().ok_or(Error::Loan(site))?;
                if !l.called
                    || effect.source_pointer != l.pointer
                    || effect.source_permission != l.token
                {
                    return Err(Error::Loan(site));
                }
            }
            I::Constant { .. } | I::WordAdd { .. } | I::Compare { .. } | I::Check { .. } => {}
            _ => return Err(Error::Unsupported(site)),
        }
    }
    let site = Site::Terminator { function, block };
    if loan.is_some() {
        return Err(Error::Loan(site));
    }
    if let T::Return { values } = &b.terminator.terminator {
        if values.get(protocol.returned) != Some(&binding.permission)
            || protocol
                .owner_pointer
                .is_some_and(|i| values.get(i) != Some(&binding.pointer))
        {
            return Err(Error::Binding(site));
        }
        needs.push(Need::before(
            function,
            block,
            b.instructions.len(),
            binding,
            site,
            Reason::Return,
        ));
    }
    Ok(Uses {
        needs,
        exit: binding,
    })
}
