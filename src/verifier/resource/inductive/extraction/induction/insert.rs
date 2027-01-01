//! Inverse of a removal, with two independent inputs. The original
//! successor, if present, keeps its opaque suffix. Both constructors use
//! the same path checker as the recursive step, but have no IH.
use super::super::step::{ITEM, Node::Root};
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
        self.plan.covers_suffix(&self.exits)
    }
}

struct Split {
    layout: Layout,
    proof: Insertion,
}

fn split(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    visit: impl FnMut(&step::Questions, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Split, Error> {
    check_cases(unit, f, walk::propose(), budget, visit)
}

fn check_cases(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    choices: impl walk::Choices,
    budget: &mut LogicBudget,
    visit: impl FnMut(&step::Questions, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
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
    for (role, [a, p]) in [(Root, root), (ITEM, item)] {
        args.insert(a, Term::Address(role));
        args.insert(p, Term::Owner(role));
    }
    if args.keys().copied().ne(0..f.signature.parameters.len()) {
        return Err(Error::Profile);
    }
    let traversal = walk::prove::<bool>(
        unit,
        f,
        (&layout, d),
        (args.into_values().collect(), choices),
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
    for (route, &(write, role, field)) in traversal
        .routes
        .iter()
        .flat_map(|r| r.accesses.iter().map(move |event| (r, event)))
    {
        let resource = match role {
            Root | ITEM => ResourceName::Input {
                parameter: if role == Root { root[0] } else { item[0] },
                payload_offsets: vec![],
            },
            n if route.spine.child(Root) == Some(n) => {
                ResourceName::InductiveChild { parameter: root[0] }
            }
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
    Ok(Split { layout, proof })
}

#[cfg(test)]
#[test]
fn bound_rows_bind_the_independent_receipt_outside_the_opaque_suffix() {
    let v = frontier::tests::preview();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| crate::vir::inductive_interface::insertion_predicate(unit.as_unit(), f).is_some())
        .unwrap();
    for first in [true, false] {
        let plan = check_cases(
            &unit,
            f,
            walk::supplied([vec![first], vec![!first]]),
            &mut LogicBudget::default(),
            |_, _, _, _| Ok(()),
        )
        .unwrap()
        .proof
        .plan;
        for width in 1..=32 {
            let occupied = width > 1;
            let (index, route, premise) = plan.insertion(occupied).unwrap();
            assert_eq!(index, usize::from(first != occupied));
            let bound = premise.operands(0..width, Some(90)).unwrap();
            assert_eq!(bound[&ITEM], 90);
            assert_eq!(bound.get(&step::SUFFIX).copied(), occupied.then_some(1));
            assert_eq!(bound[&Root], 0);
            assert!(route.stores.iter().all(|s| bound.contains_key(&s.owner)
                && s.address.is_none_or(|a| bound.contains_key(&a))));
            assert!(premise.operands(0..width, None).is_none());
            assert!(plan.expand(1 - index, width).is_none());
            for swap in [true, false] {
                let mut changed = plan.clone();
                if swap {
                    changed.exchange_guards(0, 1);
                } else {
                    changed.exchange_questions(0, 1);
                }
                assert!(changed.insertion(occupied).is_none());
            }
        }
    }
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
    let run = |guards: Vec<[bool; 1]>, b: &mut LogicBudget| {
        check_cases(
            &unit,
            f,
            walk::supplied(guards.into_iter().map(Vec::from)),
            b,
            |_, _, _, _| Ok(()),
        )
    };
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
    let mut budget = LogicBudget::default();
    let split = split(unit, f, &mut budget, |_, _, _, _| Ok(())).ok()?;
    let paths = open(unit, f, entry, &split.proof.plan, split.layout, &mut budget)?;
    Some((split.proof, paths))
}

impl Insertion {
    // Audit the submitted rows in their original order. No call to split,
    // no new search, and no state or token from an opened CFG case.
    pub(in crate::verifier) fn reopen(
        &self,
        unit: &ResolvedVirUnit<'_>,
        f: &VirFunction,
        entry: &ResourceState,
        budget: &mut LogicBudget,
    ) -> Option<Vec<Path>> {
        let [decl] = unit.as_unit().specs.predicates() else {
            return None;
        };
        let Some(crate::PredicateBody::Inductive(d)) = &decl.representation else {
            return None;
        };
        let layout = link_layout(unit, d, budget).ok()?;
        open(unit, f, entry, &self.plan, layout, budget)
    }
}

fn open(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    entry: &ResourceState,
    plan: &Plan<bool>,
    layout: Layout,
    budget: &mut LogicBudget,
) -> Option<Vec<Path>> {
    let [(root, token), (item, _)] = operands(unit, f, entry, &layout)?;
    let (forward, backward) = ranges(unit, &layout)?;
    let mut paths = vec![];
    for row in plan.insertions() {
        let (route, boundary) = row?;
        let mut path = Path {
            inverse: true,
            #[cfg(test)]
            case: None,
            boundary,
            bindings: bindings(
                entry,
                layout,
                forward,
                backward,
                &route.spine,
                Some(item),
                root,
            )?,
            spine: route.spine.clone(),
            direct: None,
            blocks: route.blocks.clone(),
            state: entry.clone(),
            slots: BTreeMap::new(),
            root,
            prototype: entry.allocation(root)?.clone(),
            backward,
            forward,
            layout,
        };
        path.expose(unit, &route.questions, token, budget)?;
        paths.push(path);
    }
    Some(paths)
}

pub(in crate::verifier::resource::inductive::extraction) fn observe_insertion(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    budget: &mut LogicBudget,
    plan: &Plan<bool>,
    visit: impl FnMut(&step::Questions, &Frame, &VirBasicBlock, &Layout) -> Result<(), Error>,
) -> Result<Insertion, Error> {
    Ok(check_cases(unit, f, walk::supplied(plan.answers()), budget, visit)?.proof)
}
