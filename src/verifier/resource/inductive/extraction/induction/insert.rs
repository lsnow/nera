//! Inverse of a removal, with two independent inputs. The original
//! successor, if present, keeps its opaque suffix. Both constructors use
//! the same path checker as the recursive step, but have no IH.
use super::super::step::Node::{Child, Rest, Root};
use super::*;
use crate::VirBasicBlock;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::verifier) struct Insertion {
    pub predicate: crate::VirPredicateId,
    pub effects: SummaryEffects,
    pub exits: [(bool, VirBlockId); 2],
    pub plan: Plan<bool>,
}

impl Insertion {
    pub(in crate::verifier) fn covers_suffix(&self) -> bool {
        crate::predicate_logic::delivery::cover::product(
            [self.predicate],
            self.exits.map(|e| [e.0]),
        )
    }
}

struct Split {
    layout: Layout,
    forward: ByteRange,
    backward: ByteRange,
    proof: Insertion,
}

fn split(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    visit: impl FnMut(bool, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Split, Error> {
    let guards = crate::predicate_logic::delivery::cover::propose::<1>(2).ok_or(Error::Profile)?;
    check_cases(unit, f, guards, budget, visit)
}

fn check_cases(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    guards: Vec<[bool; 1]>,
    budget: &mut LogicBudget,
    visit: impl FnMut(bool, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Split, Error> {
    let initial = budget.remaining();
    let vir = unit.as_unit();
    let predicate =
        crate::vir::inductive_interface::insertion_predicate(vir, f).ok_or(Error::Profile)?;
    let [decl] = vir.specs.predicates() else {
        return Err(Error::Profile);
    };
    let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
        return Err(Error::Profile);
    };
    if !vir.specs.proves().is_empty()
        || !vir.specs.helper_applications.is_empty()
        || !vir.specs.trust_entries().is_empty()
    {
        return Err(Error::Profile);
    }
    let source = vir
        .source_map
        .source_span_for_origin(decl.origin)
        .ok_or(Error::Profile)?
        .source;
    let layout = link_layout(unit, d, budget)?;
    let (forward, backward) = ranges(unit, &layout).ok_or(Error::Profile)?;
    let abi = &unit
        .runtime()
        .abis
        .function(f.id)
        .ok_or(Error::Profile)?
        .signature;
    let [root, item] = owners(abi).ok_or(Error::Profile)?;
    let mut args = BTreeMap::new();
    for (role, [a, p]) in [(Root, root), (Child, item)] {
        args.insert(a, Term::Address(role));
        args.insert(p, Term::Owner(role));
    }
    if args.keys().copied().ne(0..f.signature.parameters.len()) {
        return Err(Error::Profile);
    }
    if !crate::predicate_logic::delivery::cover::product([predicate], guards.iter().copied()) {
        return Err(Error::Profile);
    }
    let traversal = walk::prove(
        unit,
        f,
        &layout,
        guards.into_iter().map(|[suffix]| {
            (
                suffix,
                Frame::insertion(suffix),
                args.values().copied().collect(),
            )
        }),
        budget,
        |site| {
            vir.source_map
                .source_span(site)
                .is_some_and(|s| s.source == source)
        },
        visit,
    )?;
    let exits: [_; 2] = traversal
        .routes
        .iter()
        .map(|r| (r.guard, r.exit))
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| Error::Profile)?;
    // The two permission paths may converge at the same return. Their
    // physical evidence and case ordinals must still remain distinct.
    if traversal.descent.is_some() {
        return Err(Error::Profile);
    }
    let mut reads = vec![];
    let mut writes = vec![];
    for &(write, role, field) in traversal.routes.iter().flat_map(|r| &r.accesses) {
        let resource = match role {
            Root | Child => ResourceName::Input {
                parameter: if role == Root { root[0] } else { item[0] },
                payload_offsets: vec![],
            },
            Rest => ResourceName::InductiveChild { parameter: root[0] },
            _ => return Err(Error::Profile),
        };
        let range = if field == layout.forward {
            forward
        } else if field == layout.backward {
            backward
        } else {
            return Err(Error::Profile);
        };
        let event = SummaryFootprint {
            resource,
            range: SummaryRange::Exact(range),
        };
        let events = if write { &mut writes } else { &mut reads };
        if !events.contains(&event) {
            events.push(event);
        }
    }
    // Frame::finish discharged the entire incidence delta on both paths.
    // Each path must read the actual guard before its first write. The
    // inverse step has no other readable cell, including on the empty arm.
    let guard = (false, Root, layout.forward);
    if traversal.routes.iter().any(|r| {
        r.accesses.first() != Some(&guard) || r.accesses.iter().any(|a| !a.0 && *a != guard)
    }) {
        return Err(Error::Profile);
    }
    let effects = SummaryEffects {
        may_read: Knowledge::Known(reads),
        may_write: Knowledge::Known(writes),
        may_free: Knowledge::Known(vec![]),
    };
    let proof = Insertion {
        plan: Plan::new(f, traversal.routes, &effects, initial - budget.remaining()),
        predicate,
        effects,
        exits,
    };
    if !proof.covers_suffix() {
        return Err(Error::Profile);
    }
    Ok(Split {
        layout,
        forward,
        backward,
        proof,
    })
}

#[cfg(test)]
#[test]
fn explicit_suffix_premises_require_both_physical_paths_even_in_reverse_order() {
    let v = frontier::tests::preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| crate::vir::inductive_interface::insertion_predicate(unit.as_unit(), f).is_some())
        .unwrap();
    let mut budget = LogicBudget::default();
    let run = |guards, b: &mut LogicBudget| check_cases(&unit, f, guards, b, |_, _, _, _| Ok(()));
    let proof = run(vec![[true], [false]], &mut budget).unwrap().proof;
    assert_eq!(proof.exits.map(|x| x.0), [true, false]);
    assert_eq!(proof.plan.route(true).unwrap().1.stores.len(), 4);
    assert_eq!(proof.plan.route(false).unwrap().1.stores.len(), 2);
    for guards in [
        vec![],
        vec![[true]],
        vec![[false], [false]],
        vec![[false], [true], [false]],
    ] {
        assert!(matches!(
            run(guards, &mut LogicBudget::default()),
            Err(Error::Profile)
        ));
    }
    let mut short = LogicBudget::default();
    short.charge(budget.remaining() + 1).unwrap();
    assert!(matches!(
        run(vec![[true], [false]], &mut short),
        Err(Error::Budget)
    ));
}

pub(in crate::verifier) fn insertion_paths(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
) -> Option<(Insertion, Vec<Path>)> {
    let split = split(unit, f, &mut LogicBudget::default(), |_, _, _, _| Ok(())).ok()?;
    let [(root, token), (item, _)] = operands(unit, f, entry, &split.layout)?;
    let mut paths = vec![];
    for (evidence, (suffix, blocks)) in split.proof.plan.paths().enumerate() {
        let mut path = Path {
            case: None,
            boundary: step::Boundary::insertion(
                suffix,
                split.proof.plan.placement(evidence, suffix)?,
            )?,
            member: item,
            blocks: blocks.to_vec(),
            state: entry.clone(),
            slots: BTreeMap::new(),
            root,
            prototype: entry.allocation(root)?.clone(),
            backward: split.backward,
            forward: split.forward,
            layout: split.layout,
        };
        path.expose(token)?;
        paths.push(path);
    }
    Some((split.proof, paths))
}

pub(in crate::verifier::resource::inductive::extraction) fn observe_insertion(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    visit: impl FnMut(bool, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Insertion, Error> {
    Ok(split(unit, f, budget, visit)?.proof)
}
