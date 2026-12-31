//! Atomic elimination of a single-result package. Keep the chain private
//! between the call and its first unpack: no intermediate state with a missing
//! root, or with the returned slot mistaken for an ordinary field, escapes.
use super::*;
use crate::VirBasicBlock;
use crate::verifier::inductive::boundary::caller::factory;
use decomposition::{DecompositionRequest, check_path};
use step::Node;
mod delivery;
pub(crate) use delivery::check_delivery;
mod elimination;
pub(super) use elimination::Elimination;
mod reservation;
pub(super) use reservation::Reservation;
mod insert;
mod product;
mod replace;
mod unpack;
pub(in crate::verifier) use insert::insert;

/// Issued only by rebuilding a checked imported chain. Bind every output
/// physical allocation to its actual new constructor edge, including the
/// terminal Base. This is not an alternative raw reachability predicate.
#[derive(Debug, PartialEq, Eq)]
pub(in crate::verifier::resource::inductive) struct Residual(
    Vec<(
        InductiveInstanceId,
        AbstractAllocationId,
        InductiveInstanceId,
    )>,
);
impl Residual {
    pub(in crate::verifier::resource::inductive) fn matches(
        &self,
        depth: usize,
        length: usize,
        id: InductiveInstanceId,
        step: &super::super::step::HeadTail,
    ) -> bool {
        self.0.len() == length && self.0.get(depth) == Some(&(id, step.allocation, step.tail))
    }
}

#[derive(Debug)]
pub struct ExtractionTransfer {
    /// State immediately after `sites.location`, in that block's coordinates.
    pub state: ResourceState,
    pub sites: OutputSites,
    pub instance: InductiveInstanceId,
    /// Body-wide may footprint, including strict-child calls on either outcome.
    pub effects: crate::verifier::summary::SummaryEffects,
    /// The caller still owes disposal or transfer of this original owner.
    pub detached: Option<PredicateHolder>,
    pub(super) suspended: ResourceState,
    pub(super) projected_frame: PredicateLedger,
    pub(super) comparison: (VirLocation, bool),
    pub(super) elimination: Elimination,
    pub(super) reservation: Reservation,
    pub(super) evidence: usize,
    #[cfg(test)]
    pub(super) members: Vec<AbstractPointer>,
}

fn resource(e: InductiveCheckError) -> Error {
    match e {
        InductiveCheckError::Definition(DefinitionError::Budget)
        | InductiveCheckError::Branch(BranchError::Definition(DefinitionError::Budget))
        | InductiveCheckError::Branch(BranchError::Logic(LogicError::Budget))
        | InductiveCheckError::Resource(PredicateError::Budget) => Error::Budget,
        _ => Error::Profile,
    }
}

fn step_of(record: &InductiveInstance) -> Result<&super::super::step::HeadTail, Error> {
    record.construction.step().ok_or(Error::Profile)
}

// Demand the entire constructor spine down to the original Base. A folded
// segment with separately held child tokens is not an attached segment.
fn spine<'a>(
    state: &'a ResourceState,
    mut request: DecompositionRequest,
    budget: &mut LogicBudget,
) -> Result<Vec<&'a InductiveInstance>, Error> {
    let root = state
        .inductive_predicate_instance(request.holder)
        .ok_or(Error::Profile)?;
    let imported = matches!(
        step_of(root)?.allocation,
        AbstractAllocationId::SummaryInstance { resource: 0, .. }
    );
    let mut node = root;
    let mut parent = None;
    let mut ids = BTreeSet::new();
    while let Some(head) = node.construction.step() {
        charge(budget, 1)?;
        if !ids.insert(node.id)
            || node.id.0 >= state.next_predicate_scope
            || head.attached_to != parent
            || head.retired_predecessor.is_some()
            || head.returned_root.is_some()
            || head.storage.is_some()
            || head.pointer.domain() != crate::VirPointerDomain::Allocation
            || head.pointer.slice_footprint().is_some()
            || !matches!(
                (imported, head.allocation),
                (false, AbstractAllocationId::VirAllocationSite(_))
                    | (true, AbstractAllocationId::SummaryInstance { .. })
            )
        {
            return Err(Error::Profile);
        }
        parent = Some(node.id);
        node = state
            .predicates
            .sealed_inductive
            .get(&head.tail)
            .ok_or(Error::Profile)?;
    }
    if parent.is_none()
        || node.id.0 >= state.next_predicate_scope
        || node.branch() != Some(BranchId::Base)
    {
        return Err(Error::Profile);
    }
    request.cut = node.id;
    let path = check_path(state, request, budget).map_err(resource)?;
    let shape = traversal_shape(&root.definition.body).ok_or(Error::Profile)?;
    if imported != shape.last.is_none() || shape.before.is_none() {
        return Err(Error::Profile);
    }
    let end = witness::value(&root.arguments[shape.end], budget).map_err(resource)?;
    if !matches!(end, BranchValue::Address{value,..} if value.is_exact_null()) {
        return Err(Error::Profile);
    }
    // Frozen branch arguments are addresses, not access domains. The loaded
    // coordinate used with each detached token must also be the full original
    // pointer (not a restricted or differently typed view of the same bytes).
    let constructor = root
        .definition
        .body
        .validate(&crate::vir::inductive_schema::Schema(&root.memory), budget)
        .map_err(|e| resource(InductiveCheckError::Definition(e)))?;
    let obs = Observations {
        state,
        memory: &root.memory,
        shape: &constructor,
        head: None,
        retired_back_link: None,
    };
    let (_, range, access) = obs.address_cell(shape.field).map_err(|_| Error::Profile)?;
    for (i, node) in path.prefix.iter().enumerate() {
        charge(budget, 1)?;
        let allocation = state
            .allocation(step_of(node)?.allocation)
            .ok_or(Error::Profile)?;
        let next = match path.prefix.get(i + 1) {
            Some(child) => step_of(child)?.pointer,
            None => AbstractPointer::null(),
        };
        if allocation.region() != Some(crate::VirRegionId::new(0))
            || allocation.address_content(range, access) != Some(next)
        {
            return Err(Error::Profile);
        }
    }
    Ok(path.prefix)
}

// A call may frame other fully attached segments. Each audit includes all
// ledger aliases, including Base ownership. Account for every hidden record
// exactly once, both before the call and in the projected output coordinates.
fn audited_spine<'a>(
    state: &'a ResourceState,
    request: DecompositionRequest,
    detached: Option<PredicateHolder>,
    budget: &mut LogicBudget,
) -> Result<Vec<&'a InductiveInstance>, Error> {
    let selected = spine(state, request, budget)?;
    let root = selected.first().ok_or(Error::Profile)?;
    let mut hidden = selected.len(); // each Step has one hidden tail, including Base
    for (&holder, frame) in &state.predicates.inductive {
        if holder == request.holder || Some(holder) == detached {
            continue;
        }
        if frame.memory != root.memory || frame.definition != root.definition {
            return Err(Error::Profile);
        }
        let path = spine(
            state,
            DecompositionRequest {
                holder,
                instance: frame.id,
                ..request
            },
            budget,
        )?;
        hidden = hidden.checked_add(path.len()).ok_or(Error::Budget)?;
    }
    if hidden != state.predicates.sealed_inductive.len() {
        return Err(Error::Profile);
    }
    Ok(selected)
}

/// Transfer one actual call and its mandatory result discriminator on an
/// already sealed concrete input. No summary, previous replay, length or
/// caller-supplied target position is accepted. An undecided comparison is
/// not a miss. This low-level rule does not certify the rest of the program.
pub fn transfer_segment_extraction(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    call: VirLocation,
    holder: PredicateHolder,
    instance: InductiveInstanceId,
    removed: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<ExtractionTransfer, Error> {
    // The public low-level API has no registry. Require a fresh body proof;
    // a failed published application never falls back to this path.
    let mut transfers = transfer_with(
        input,
        unit,
        call,
        holder,
        instance,
        removed,
        budget,
        None,
        |f, d, b| {
            // No published binding carries the admission check on this route.
            if !crate::vir::inductive_interface::extraction_candidate(unit.as_unit(), f) {
                return Err(Error::Profile);
            }
            replay(unit, f.id, d, b, |_, _, _, _| Ok(())).map(|(_, plan)| plan)
        },
    )?;
    transfers
        .pop()
        .filter(|_| transfers.is_empty())
        .ok_or(Error::Profile)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transfer_with(
    input: &ResourceState,
    unit: &ResolvedVirUnit<'_>,
    call: VirLocation,
    holder: PredicateHolder,
    instance: InductiveInstanceId,
    removed: PredicateHolder,
    budget: &mut LogicBudget,
    split_limit: Option<usize>,
    obtain: impl FnOnce(
        &VirFunction,
        &InductiveDefinition<VirMemoryAccess>,
        &mut LogicBudget,
    ) -> Result<Plan<Case>, Error>,
) -> Result<Vec<ExtractionTransfer>, Error> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = call
    else {
        return Err(Error::Profile);
    };
    let runtime = unit.runtime();
    let module = unit
        .as_unit()
        .source_map
        .source_span(call)
        .ok_or(Error::Profile)?
        .source
        .get();
    let root = input
        .inductive_predicate_instance(holder)
        .ok_or(Error::Profile)?;
    if input.predicates.extraction.is_some()
        || input.predicates.inductive.len() >= MAX_PREDICATE_INSTANCES
        || !input.predicates.finite.is_empty()
        || input.predicates.contains(&removed)
        || root.memory != *runtime.memory
        || !input.loans.is_empty()
    {
        return Err(Error::Profile);
    }
    charge(budget, runtime.functions.len())?;
    let f = runtime
        .functions
        .iter()
        .find(|f| f.id == function)
        .ok_or(Error::Profile)?;
    if unit.application_entry() != Some(function)
        && !crate::vir::inductive_interface::segment_computation(unit.as_unit(), f)
    {
        return Err(Error::Profile);
    }
    charge(budget, f.blocks.len())?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let b = *blocks.get(&block).ok_or(Error::Profile)?;
    let index = usize::try_from(ordinal).map_err(|_| Error::Profile)?;
    charge(budget, b.instructions.len())?;
    let I::Call {
        target,
        arguments,
        results,
    } = &b.instructions.get(index).ok_or(Error::Profile)?.instruction
    else {
        return Err(Error::Profile);
    };
    let ([address, permission, selector], [output, token]) =
        (arguments.as_slice(), results.as_slice())
    else {
        return Err(Error::Instruction(call));
    };
    let callee = runtime
        .call_target_id(target)
        .ok_or(Error::Instruction(call))?;
    let imported = matches!(
        step_of(root)?.allocation,
        AbstractAllocationId::SummaryInstance { resource: 0, .. }
    );
    // Only a complete imported construction can cross this module boundary.
    // Dispatch stays bound to the real callee and private declaration, never
    // to a caller-supplied module ID or a diagnostic resource mapping.
    let module = if imported {
        if unit.application_entry() != Some(function) {
            return Err(Error::Profile);
        }
        factory::check_frame(input).map_err(|e| resource(InductiveCheckError::Resource(e)))?;
        root.definition.module
    } else {
        module
    };
    let body = check_body(unit, root, callee, module, budget)?;
    // Keep the physical layout checks and historical cost. Only the
    // validated plan may identify the field controlling this call.
    if imported
        && layout(unit, body, &root.definition.body, budget)?
            .key
            .is_none()
    {
        return Err(Error::Profile);
    }
    let request = DecompositionRequest {
        holder,
        instance,
        cut: instance,
        module,
    };
    let path = audited_spine(input, request, None, budget)?;
    let head = step_of(root)?;
    let key = *selector;
    let selector = *input.value(key).ok_or(Error::Instruction(call))?;
    if head.binding
        != Some(PredicateBinding {
            pointer: *address,
            permission: *permission,
        })
    {
        return Err(Error::Instruction(call));
    }
    let answer = PredicateBinding {
        pointer: output.id,
        permission: token.id,
    };
    let caller::Discriminator {
        old,
        compare,
        miss,
        hit,
        forwarded,
    } = caller::discriminate(b, index, answer, function)?;
    if input.value(old) != Some(&AbstractValue::Pointer(head.pointer)) {
        return Err(Error::Instruction(compare));
    }
    let miss_arm = caller::first_use(function, &blocks, miss, forwarded, old, false, budget)?;
    let hit_arm = caller::first_use(function, &blocks, hit, forwarded, old, true, budget)?;
    check_suspension(unit, call, [&miss_arm, &hit_arm])?;
    let (miss_sites, hit_sites) = (miss_arm.0, hit_arm.0);
    let plan = obtain(body, &root.definition.body, budget)?;
    let by = plan.probe().ok_or(Error::Profile)?;
    if imported != matches!(by.operand, selector::Operand::Word(..)) {
        return Err(Error::Profile);
    }
    // The audited input, ABI, plan binding and both elimination sites are
    // common to all cells. Each physical transition has a fresh candidate,
    // but the entire application shares one budget.
    let selectors = match (selector, split_limit) {
        (AbstractValue::U64(word), Some(limit)) if word.exact_value().is_none() => by
            .cells(input, &path, word, limit, budget)?
            .into_iter()
            .map(AbstractValue::U64)
            .collect(),
        _ => vec![selector],
    };
    let mut transfers = Vec::with_capacity(selectors.len());
    for cell in selectors {
        let plan::Selection {
            evidence,
            selected,
            stores,
            local,
            start,
            ..
        } = plan.select(
            path.len(),
            |i| {
                by.accepts(input, step_of(path[i])?.pointer, cell)
                    .ok_or(Error::Instruction(call))
            },
            budget,
        )?;
        let mut out = input.transition_candidate();
        if cell != selector
            && let AbstractValue::U64(interval) = cell
        {
            out.restrict_word_case(key, interval)
                .ok_or(Error::Profile)?;
        }
        let bound = local
            .operands(
                path.get(start..).ok_or(Error::Profile)?.iter().copied(),
                None,
            )
            .ok_or(Error::Profile)?;
        apply_stores(&mut out, runtime.memory, &bound, body, stores)?;
        let (sites, branch, result) = match selected {
            Some(i) => (hit_sites.clone(), hit, step_of(path[i])?),
            None => (miss_sites.clone(), miss, head),
        };
        // Withdraw the complete package before crossing SSA edges. All returned
        // bindings are derived from these original reservations, not the raw test.
        let originals = product::Product::bind(input, &path, None)?;
        let reservation = Reservation::new(originals.withdraw(&mut out, holder)?, selected);
        let (suspended, mut out, elimination) = unpack::transfer(
            out,
            runtime.memory,
            b,
            index,
            branch,
            &blocks,
            answer,
            &sites,
            &result.carrier,
            &head.carrier,
            budget,
        )?;
        // Only the selected chain was withdrawn. Capture the actual projected
        // reservations of every other package before reinstalling this one.
        let projected_frame = out.predicates.clone();
        #[cfg(test)]
        let mut reference = out.clone();
        let instance = originals.install(
            &mut out,
            selected,
            (holder, sites.root),
            sites.removed.map(|b| (removed, b)),
            budget,
        )?;
        #[cfg(test)]
        {
            let base = originals.base().unwrap();
            assert!(
                reference
                    .predicates
                    .sealed_inductive
                    .insert(base.id, base.clone())
                    .is_none()
            );
            legacy_rebuild(
                &mut reference,
                &path,
                selected,
                &sites,
                holder,
                removed,
                &mut LogicBudget::default(),
            )
            .unwrap();
            assert_eq!(reference, out);
        }
        let current = audited_spine(
            &out,
            DecompositionRequest {
                instance,
                ..request
            },
            selected.map(|_| removed),
            budget,
        )?;
        let separate = if selected.is_some() {
            relink::check_detached_frame(&out, removed, budget).map_err(resource)?;
            Some(
                out.inductive_predicate_instance(removed)
                    .ok_or(Error::Profile)?,
            )
        } else {
            None
        };
        originals.verify(
            product::Product::bind(&out, &current, separate)?,
            selected,
            budget,
        )?;
        let T::Branch { then_target, .. } = &b.terminator.terminator else {
            return Err(Error::Profile);
        };
        transfers.push(ExtractionTransfer {
            suspended,
            projected_frame,
            comparison: (compare, then_target == branch),
            elimination,
            reservation,
            evidence,
            #[cfg(test)]
            members: path
                .iter()
                .map(|r| Ok(step_of(r)?.pointer))
                .collect::<Result<_, Error>>()?,
            state: out,
            sites,
            instance,
            detached: selected.map(|_| removed),
            effects: plan.effects().clone(),
        });
    }
    Ok(transfers)
}

// The low-level transfer skips specification actions. Exclude them from
// BOTH arms while the result is suspended, including empty forwarding blocks.
// An action on an instruction executes AFTER that instruction: ordinary
// caller rules resume at the actual elimination, not at the discriminator.
fn check_suspension(
    unit: &ResolvedVirUnit<'_>,
    call: VirLocation,
    arms: [&(OutputSites, BTreeSet<VirBlockId>); 2],
) -> Result<(), Error> {
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = call
    else {
        return Err(Error::Profile);
    };
    for a in unit
        .as_unit()
        .specs
        .predicate_actions()
        .iter()
        .filter(|a| a.location.function() == function)
    {
        let (b, after) = match a.location {
            VirLocation::BlockEntry { block, .. } => (block, None),
            VirLocation::Instruction { block, ordinal, .. } => (block, Some(ordinal)),
            _ => return Err(Error::Profile),
        };
        if b == block && after.is_some_and(|i| i >= ordinal) {
            return Err(Error::Profile);
        }
        for (site, path) in arms {
            if !path.contains(&b) {
                continue;
            }
            let VirLocation::Instruction {
                block: end,
                ordinal: unpack,
                ..
            } = site.location
            else {
                return Err(Error::Profile);
            };
            if b != end || after.is_none_or(|i| i < unpack) {
                return Err(Error::Profile);
            }
        }
    }
    Ok(())
}

fn check_body<'u>(
    unit: &'u ResolvedVirUnit<'_>,
    root: &InductiveInstance,
    callee: VirFunctionId,
    module: u32,
    budget: &mut LogicBudget,
) -> Result<&'u VirFunction, Error> {
    let vir = unit.as_unit();
    let body = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.id == callee)
        .ok_or(Error::Profile)?;
    let declaration = vir
        .specs
        .predicates()
        .get(root.declaration().get() as usize)
        .ok_or(Error::Profile)?;
    let Some(crate::PredicateBody::Inductive(definition)) = &declaration.representation else {
        return Err(Error::Profile);
    };
    charge(budget, vir.specs.predicate_actions().len())?;
    // The bound registry (or the low-level obtain callback) reserves the
    // interface. Still verify this actual argument, module and every site.
    if declaration.id != root.declaration()
        || **definition != root.definition.body
        || vir
            .source_map
            .source_span_for_origin(declaration.origin)
            .is_none_or(|s| s.source.get() != module)
        || !vir.specs.proves().is_empty()
        || !vir.specs.trust_entries().is_empty()
        || !vir.specs.helper_applications.is_empty()
        || !crate::vir::inductive_interface::isolated_extraction(vir, body)
    {
        return Err(Error::Profile);
    }
    for block in &body.blocks {
        charge(budget, 1 + block.instructions.len())?;
        for ordinal in 0..block.instructions.len() {
            let site = VirLocation::Instruction {
                function: callee,
                block: block.id,
                ordinal: ordinal as u64,
            };
            if vir
                .source_map
                .source_span(site)
                .is_none_or(|s| s.source.get() != module)
            {
                return Err(Error::Instruction(site));
            }
        }
    }
    Ok(body)
}

// The body checker established the linear token and field roles. Run each
// real FieldAddress/Write pair through ordinary memory transfer in its own
// callee coordinates, moving back only that original allocation's new facts.
fn apply_stores(
    state: &mut ResourceState,
    memory: &VirMemorySchema,
    bound: &BTreeMap<Node, &InductiveInstance>,
    body: &VirFunction,
    stores: &[plan::Store],
) -> Result<(), Error> {
    for store in stores {
        let pair = store::pair(body, store.block, store.index).ok_or(Error::Profile)?;
        let owner = |n| step_of(bound.get(&n).ok_or(Error::Profile)?);
        let h = owner(store.owner)?;
        let address = match store.address {
            Some(n) => owner(n)?.pointer,
            None => AbstractPointer::null(),
        };
        store::apply(state, memory, pair, h.pointer, h.permission, address)
            .ok_or(Error::Profile)?;
    }
    Ok(())
}

// Reissue the prefix through the right neighbour. Below it keep the old
// suffix identities and Base. Its first edge now belongs to a fresh parent.
#[cfg(test)]
fn legacy_rebuild(
    out: &mut ResourceState,
    path: &[&InductiveInstance],
    selected: Option<usize>,
    sites: &OutputSites,
    holder: PredicateHolder,
    removed: PredicateHolder,
    budget: &mut LogicBudget,
) -> Result<(), Error> {
    let profile = traversal_shape(&path[0].definition.body).ok_or(Error::Profile)?;
    let before = profile.before.ok_or(Error::Profile)?;
    let mut parent = None;
    let mut previous = None;
    let mut chain = Vec::new();
    for (i, old) in path.iter().enumerate() {
        charge(budget, 1)?;
        let mut record = (*old).clone();
        if let Some(x) = selected {
            if i == x {
                let h = record.construction.step_mut().ok_or(Error::Profile)?;
                h.attached_to = None;
                h.binding = Some(sites.removed.ok_or(Error::Profile)?);
                record.folded = false;
                relink::record_reassignment(out, removed, record).map_err(resource)?;
                continue;
            }
            if i <= x + 1 {
                record.id = out.fresh_inductive_id().map_err(resource)?;
            }
            if i == x - 1 && !record.witnesses.is_empty() {
                let [w] = record.witnesses.as_mut_slice() else {
                    return Err(Error::Profile);
                };
                *w = path[x + 1].arguments[profile.root].clone();
            }
            if i == x + 1 {
                record.arguments[before] = path[x - 1].arguments[profile.root].clone();
            }
        }
        let h = record.construction.step_mut().ok_or(Error::Profile)?;
        h.attached_to = parent;
        h.binding = parent.is_none().then_some(sites.root);
        parent = Some(record.id);
        if let Some(mut p) = previous.replace(record) {
            p.construction.step_mut().ok_or(Error::Profile)?.tail = parent.ok_or(Error::Profile)?;
            chain.push(p);
        }
    }
    chain.push(previous.ok_or(Error::Profile)?);
    if let Some(index) = selected
        && matches!(
            step_of(path[0])?.allocation,
            AbstractAllocationId::SummaryInstance { .. }
        )
    {
        // Issue the residual order from the authenticated *old* spine minus
        // exactly the selected item. No fresh or reassigned physical IDs.
        if chain.len() + 1 != path.len() {
            return Err(Error::Profile);
        }
        let order = path
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != index)
            .zip(&chain)
            .map(|((_, r), new)| {
                let old = step_of(r)?;
                let actual = step_of(new)?;
                if old.allocation != actual.allocation
                    || old.pointer != actual.pointer
                    || old.permission != actual.permission
                {
                    return Err(Error::Profile);
                }
                Ok((new.id, old.allocation, actual.tail))
            })
            .collect::<Result<Vec<_>, Error>>()?;
        chain[0]
            .construction
            .step_mut()
            .ok_or(Error::Profile)?
            .residual = Some(std::sync::Arc::new(Residual(order)));
    }
    for (i, record) in chain.into_iter().enumerate() {
        let existing = if i == 0 {
            out.predicates.inductive.insert(holder, record)
        } else {
            out.predicates.sealed_inductive.insert(record.id, record)
        };
        if existing.is_some() {
            return Err(Error::Profile);
        }
    }
    Ok(())
}
