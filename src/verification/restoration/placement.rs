//! The graph carries a single exact SSA pair. Cut only validated loop edges;
//! every cut must deliver a closed resource, including the zero-iteration entry.
use super::*;

fn edges(b: &VirBasicBlock) -> impl Iterator<Item = &VirBlockTarget> {
    match &b.terminator.terminator {
        T::Branch {
            then_target,
            else_target,
            ..
        } => [Some(then_target), Some(else_target)],
        T::Jump { target } => [Some(target), None],
        T::Return { .. } => [None, None],
    }
    .into_iter()
    .flatten()
}
fn project(binding: Binding, edge: &VirBlockTarget, target: &VirBasicBlock) -> Option<Binding> {
    let rename = |id| {
        let mut matches = edge
            .arguments
            .iter()
            .zip(&target.parameters)
            .filter(|(a, _)| **a == id);
        let (_, p) = matches.next()?;
        matches.next().is_none().then_some(p.id)
    };
    Some(Binding {
        pointer: rename(binding.pointer)?,
        permission: rename(binding.permission)?,
    })
}

struct Node<'a> {
    block: &'a VirBasicBlock,
    uses: demands::Uses,
    cut: Option<Reason>,
    incoming: Vec<Block>,
}
impl Node<'_> {
    fn end(&self, function: VirFunctionId, reason: Reason) -> Result<Need> {
        // One effect at a terminator would run on *both* arms. Do not
        // speculate a repair for one of them on an unsplit critical edge.
        if !matches!(self.block.terminator.terminator, T::Jump { .. }) {
            return Err(Error::ControlFlow);
        }
        let block = self.block.id;
        Ok(Need::before(
            function,
            block,
            self.block.instructions.len(),
            self.uses.exit,
            Site::Terminator { function, block },
            reason,
        ))
    }
}

pub(super) fn plan(
    unit: &ResolvedVirUnit<'_>,
    f: &VirFunction,
    protocol: Protocol,
    budget: &mut LogicBudget,
) -> Result<Vec<Need>> {
    charge(budget, f.blocks.len())?;
    let blocks = f
        .blocks
        .iter()
        .map(|b| (b.id, b))
        .collect::<BTreeMap<_, _>>();
    let mut cuts = BTreeMap::new();
    for inv in unit
        .as_unit()
        .specs
        .loop_invariants()
        .iter()
        .filter(|i| i.function == f.id)
    {
        let Some(boundary) = &inv.boundary else {
            continue;
        };
        for (edges, reason) in [
            (&boundary.entries, Reason::LoopEntry),
            (&boundary.back_edges, Reason::BackEdge),
        ] {
            charge(budget, edges.len())?;
            for edge in edges {
                if edge.target != Some(boundary.header)
                    || cuts
                        .insert((edge.source, boundary.header), reason)
                        .is_some_and(|old| old != reason)
                {
                    return Err(Error::ControlFlow);
                }
            }
        }
    }
    let mut incoming = BTreeMap::<Block, Vec<Block>>::new();
    for b in &f.blocks {
        for edge in edges(b) {
            if cuts.get(&(b.id, edge.block)) != Some(&Reason::BackEdge) {
                incoming.entry(edge.block).or_default().push(b.id);
            }
        }
    }
    let mut remaining = incoming
        .iter()
        .map(|(&id, p)| (id, p.len()))
        .collect::<BTreeMap<_, _>>();
    if remaining.contains_key(&f.entry) {
        return Err(Error::ControlFlow);
    }
    let params = &blocks[&f.entry].parameters;
    let entry = Binding {
        pointer: params[protocol.pointer].id,
        permission: params[protocol.permission].id,
    };
    let mut bindings = BTreeMap::from([(f.entry, entry)]);
    let mut ready = vec![f.entry];
    let mut order = vec![];
    let mut nodes = BTreeMap::new();
    while let Some(id) = ready.pop() {
        let block = blocks[&id];
        let uses = demands::scan(unit, f.id, block, protocol, bindings[&id], budget)?;
        let mut cut = None;
        for edge in edges(block) {
            charge(budget, edge.arguments.len() + 1)?;
            let bad = Error::Binding(Site::Terminator {
                function: f.id,
                block: id,
            });
            let actual = project(uses.exit, edge, blocks[&edge.block]).ok_or(bad)?;
            if bindings
                .insert(edge.block, actual)
                .is_some_and(|old| old != actual)
            {
                return Err(bad);
            }
            if let Some(&kind) = cuts.get(&(id, edge.block)) {
                cut = Some(kind);
                if kind == Reason::BackEdge {
                    continue;
                }
            }
            let count = remaining.get_mut(&edge.block).ok_or(Error::ControlFlow)?;
            *count -= 1;
            if *count == 0 {
                ready.push(edge.block)
            }
        }
        order.push(id);
        nodes.insert(
            id,
            Node {
                block,
                uses,
                cut,
                incoming: incoming.remove(&id).unwrap_or_default(),
            },
        );
    }
    if order.len() != blocks.len() {
        return Err(Error::ControlFlow);
    }
    // At a mixed join, open only the closed predecessors if the very next
    // demand on *every* continuation is concrete. Otherwise close open ones.
    let mut concrete = BTreeSet::new();
    for &id in order.iter().rev() {
        let node = &nodes[&id];
        let first = node.uses.needs.first().map_or_else(
            || node.cut.is_none() && edges(node.block).all(|e| concrete.contains(&e.block)),
            |n| n.open,
        );
        if first {
            concrete.insert(id);
        }
    }
    let mut opened = BTreeSet::new();
    let mut actions = vec![];
    for id in order {
        let node = &nodes[&id];
        let any = node.incoming.iter().any(|p| opened.contains(p));
        let all = node.incoming.iter().all(|p| opened.contains(p));
        let mut open = any && (all || concrete.contains(&id));
        for p in &node.incoming {
            if opened.contains(p) != open {
                let mut need = nodes[p].end(f.id, Reason::Join)?;
                need.open = open;
                actions.push(need);
            }
        }
        for &need in &node.uses.needs {
            if need.open != open {
                actions.push(need);
                open = need.open;
            }
        }
        if open {
            if let Some(reason) = node.cut {
                actions.push(node.end(f.id, reason)?);
            } else {
                opened.insert(id);
            }
        }
    }
    Ok(actions)
}
