//! Check the private IH at its physical cut. The two continuations share
//! one journal site, not one path. Reconstruct the site's substitutions
//! from the actual pre/post observations, never from its reported worlds.
use super::*;
use crate::{AbstractValue, VirBasicBlock, VirInstruction, VirTerminator, VirValueId};
use std::collections::BTreeMap;

// The selector is Copy. Equal abstract words (or equal unknown pointers)
// cannot show it is the original argument. Trace every edge backwards.
fn forwarded(
    blocks: &BTreeMap<VirBlockId, &VirBasicBlock>,
    prefix: &[(VirBlockId, usize)],
    mut selector: VirValueId,
) -> Option<VirValueId> {
    for pair in prefix.windows(2).rev() {
        let from = blocks.get(&pair[0].0)?;
        let to = blocks.get(&pair[1].0)?;
        let edge = match &from.terminator.terminator {
            VirTerminator::Jump { target } => target,
            VirTerminator::Branch {
                then_target,
                else_target,
                ..
            } if then_target.block != else_target.block => {
                if then_target.block == to.id {
                    then_target
                } else {
                    else_target
                }
            }
            _ => return None,
        };
        if edge.block != to.id {
            return None;
        }
        let index = to.parameters.iter().position(|v| v.id == selector)?;
        selector = *edge.arguments.get(index)?;
    }
    Some(selector)
}

pub(super) fn check(s: &FunctionSummary, e: &ExtractionSummary) -> Option<()> {
    let ([call], [dep]) = (s.call_uses.as_slice(), s.dependencies.as_slice()) else {
        return None;
    };
    let o = &call.observation;
    let traces = &s.extraction_shape.as_ref()?.segment_traces;
    let unit = &s.binding.unit.implementation;
    let rt = unit.runtime();
    let f = rt.functions.iter().find(|f| f.id == s.binding.function)?;
    let blocks: BTreeMap<_, _> = f.blocks.iter().map(|b| (b.id, b)).collect();
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = e.descent
    else {
        return None;
    };
    let index = usize::try_from(ordinal).ok()?;
    let op = blocks.get(&block)?.instructions.get(index)?;
    let VirInstruction::Call {
        target,
        arguments,
        results,
    } = &op.instruction
    else {
        return None;
    };
    let abi = &rt.abis.function(f.id)?.signature;
    let [owner, key] = abi.parameters() else {
        return None;
    };
    let (&[pointer, permission], &[slot]) = (owner.parameter_slots(), key.parameter_slots()) else {
        return None;
    };
    let crate::VirAbiValue::Pointer { pointee, .. } = owner.value() else {
        return None;
    };
    let layout = rt.memory.layout(pointee.layout)?;
    if owner.interface().transfer != crate::VirInterfaceTransfer::Move
        || key.interface().transfer != crate::VirInterfaceTransfer::Copy
        || arguments.len() != 3
        || pointer == permission
        || [pointer, permission].contains(&slot)
    {
        return None;
    }
    let selector = arguments.get(slot as usize)?;
    let source = blocks.get(&f.entry)?.parameters.get(slot as usize)?.id;
    let site = blocks.range(..block).try_fold(ordinal, |n, (_, b)| {
        n.checked_add(b.instructions.len() as u64)
    })?;
    let origin = unit.as_unit().source_map.origin_at(e.descent)?.id;
    let finding = o.finding?;
    if !e.plan.covers_cases(&e.exits)
        || traces.len() != e.exits.len()
        || function != f.id
        || call.symbol != f.name
        || target.symbol != f.name
        || dep.binding != s.binding
        || call.outcome != CallSummaryOutcome::Inductive
        || o.dependency.as_ref() != Some(&s.binding)
        || o.mapping_loss.is_some()
        || o.concatenation.is_some()
        || finding.site() != crate::VerifierFindingSite::Runtime(e.descent)
        || finding.origin() != origin
        || finding.source_position() != unit.as_unit().source_map.source_span_for_origin(origin)?
        || finding.source_span() != op.source_span
        || o.instance_site != site
        || o.arguments
            .iter()
            .map(|pair| pair.0)
            .ne(arguments.iter().copied())
        || results.iter().map(|v| v.ty).ne(s.results.iter().copied())
    {
        return None;
    }
    let mut outcomes = BTreeMap::new();
    let mut input = None;
    for (trace, (parent, _)) in traces.iter().zip(&e.exits) {
        if trace.selection()? != *parent {
            return None;
        }
        let position = trace.visits.iter().position(|&(id, _)| id == block);
        let Some(cut) = &trace.cut else {
            if position.is_some() {
                return None;
            }
            continue;
        };
        let i = position?;
        let hit = trace.outcome()?;
        let strict = trace.strict_input()?;
        // The two continuations must describe the same original cut,
        // including the suffix hidden by a successful recursive call.
        let pair = [
            cut.arguments.get(pointer as usize)?.1?,
            *cut.results.first()?,
        ];
        if *input.get_or_insert(strict) != strict
            || cut.child.size != layout.size_bytes
            || pair.iter().any(
                |v| !matches!(v, AbstractValue::Pointer(p) if p.memory_access() == Some(*pointee)),
            )
            || trace.visits[i].1 != outcomes.len()
            || (outcomes.is_empty() && o.case_ordinal != trace.visits[i].1)
            || forwarded(&blocks, &trace.visits[..=i], *selector)? != source
            || cut.site != e.descent
            || cut.guard != o.guard
            || cut.arguments != o.arguments
            || cut.results.len() != results.len()
            || cut.child.allocation == cut.exposed.allocation
            || outcomes.insert(hit, cut).is_some()
        {
            return None;
        }
    }
    // A nonempty suffix rules out the singleton. At each remaining child
    // exit exactly one of the two observed continuations must apply. Do not
    // use the parent's child_evidence generator as the admission test.
    let mut worlds = o.worlds.iter();
    for (evidence, trace) in traces.iter().enumerate() {
        if !trace.occupied() {
            continue;
        }
        let envelope = trace.envelope(abi)?;
        let hit = matches!(envelope.first()?, ResourceName::InductiveChild { .. });
        let cut = outcomes.get(&hit)?;
        let world = worlds.next()?;
        if world.return_evidence != evidence
            || world.alternative != 0
            || !world.guard.is_empty()
            || !world.entry_links.is_empty()
            || !world.exit_links.is_empty()
            || world.effects != e.effects
            || world.results != cut.results
            || world.resources.iter().ne([&cut.child, &cut.exposed])
        {
            return None;
        }
    }
    worlds.next().is_none().then_some(())
}
