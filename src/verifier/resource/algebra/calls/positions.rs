//! Compare the actual closed coordinates of a committed application with the
//! selected formal world. The raw edges cannot stand in for attached tokens.
use super::*;
use crate::predicate_logic::delivery::slots::Move;
use boundary::Role;

type Coordinate = (Id, u32);
fn generation(f: &ResourceFootprint, id: Id) -> Check<InductiveInstanceId> {
    match f.owners.get(&id).map(|o| o.seal) {
        Some(Seal::Recursive { generation, .. }) => Ok(generation),
        _ => Err(E::Generation),
    }
}
fn edges(f: &ResourceFootprint, b: &mut LogicBudget) -> Check<BTreeMap<Coordinate, Id>> {
    charge(b, f.owners.len())?;
    let mut map = BTreeMap::new();
    for (&id, row) in &f.owners {
        if let Carrier::Attached {
            parent,
            generation: stamp,
            field,
        } = row.carrier
            && (stamp != generation(f, parent)? || map.insert((parent, field), id).is_some())
        {
            return Err(E::Generation);
        }
    }
    Ok(map)
}
pub(super) fn check(
    t: &boundary::Transition<'_>,
    actuals: &BTreeMap<&Name, Id>,
    o: &Outcome<'_>,
    input: &ResourceFootprint,
    output: &ResourceFootprint,
    b: &mut LogicBudget,
) -> Check<()> {
    let Partition::Positions {
        positions,
        occupied,
        ..
    } = o.partition
    else {
        return Err(E::Unsupported);
    };
    let old = edges(input, b)?;
    let new = edges(output, b)?;
    let mut coordinates = Vec::new();
    for (i, field) in positions.into_iter().enumerate() {
        let formal = t
            .inputs
            .iter()
            .find_map(|(name, role)| (*role == Role::Owner(i)).then_some(*name))
            .ok_or(E::Storage)?;
        let root = *actuals.get(formal).ok_or(E::Storage)?;
        if old.contains_key(&(root, field)) != occupied[i] {
            return Err(E::Source(root));
        }
        coordinates.push((root, field));
    }
    let mut changes = Vec::new();
    if let Some((from, to)) = o.relocation {
        let pos = |p: boundary::Position<'_>| {
            actuals
                .get(p.root)
                .map(|id| (*id, p.field))
                .ok_or(E::Storage)
        };
        let (src, dst) = (pos(from)?, pos(to)?);
        if src == dst || !coordinates.contains(&src) || !coordinates.contains(&dst) {
            return Err(E::Storage);
        }
        old.get(&src).ok_or(E::Source(src.0))?;
        changes.push(Move { from: src, to: dst });
    }
    if Move::substitute(&changes, old).as_ref() != Some(&new)
        || !input.owners.keys().eq(output.owners.keys())
    {
        return Err(E::Generation);
    }
    charge(b, input.owners.len())?;
    // Invert the real carriers independently of the builder's forward
    // edge diff. Root-to-buffer transport and parent stamps alone do not
    // change the incoming position of an original.
    let incoming = |c: &Carrier| match *c {
        Carrier::Attached { parent, field, .. } => Some((parent, field)),
        _ => None,
    };
    let mut reopened = BTreeSet::new();
    for (&id, row) in &input.owners {
        let before = incoming(&row.carrier);
        let after = incoming(&output.owners[&id].carrier);
        if before != after {
            reopened.insert(id);
            reopened.extend(before.into_iter().chain(after).map(|(parent, _)| parent));
        }
    }
    let mut old_stamps = BTreeSet::new();
    let mut new_stamps = BTreeSet::new();
    for (&id, row) in &input.owners {
        if let Seal::Recursive {
            generation: prior, ..
        } = row.seal
        {
            let current = generation(output, id)?;
            let mut expected = row.seal;
            if let Seal::Recursive { generation, .. } = &mut expected {
                *generation = current;
            }
            if output.owners[&id].seal != expected
                || !old_stamps.insert(prior)
                || !new_stamps.insert(current)
                || (current != prior) != reopened.contains(&id)
            {
                return Err(E::Generation);
            }
        }
    }
    for id in reopened {
        if old_stamps.contains(&generation(output, id)?) {
            return Err(E::Generation);
        }
    }
    Ok(())
}

#[test]
fn dropping_a_hidden_descendant_or_reusing_a_slot_generation_changes_the_world() {
    use crate::{
        SourceFile,
        session::CompilerSession,
        source::{SourceDatabase, SourceInput},
    };
    let files = [
        (
            "nursery",
            include_str!("../../../../../spec/cases/modules/intrusive/nursery.nera"),
        ),
        (
            "garden",
            include_str!("../../../../../spec/cases/modules/intrusive/garden.nera"),
        ),
    ]
    .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
    let v = CompilerSession::modules(
        SourceDatabase::new(files.into()).unwrap(),
        Default::default(),
        "garden::main",
    )
    .unwrap()
    .verify("garden")
    .unwrap();
    let unit = v.validated_unit().unwrap().runtime();
    let target = unit
        .functions
        .iter()
        .find(|f| f.name == "nursery::graft")
        .unwrap()
        .id;
    let t = boundary::observe(&v, target).unwrap();
    let a = &t.applications[0];
    let outcome = t
        .outcomes
        .iter()
        .find(|o| {
            o.world.return_evidence == a.instance.return_evidence
                && o.alternative == a.instance.alternative
        })
        .unwrap();
    let VirLocation::Instruction {
        function,
        block,
        ordinal,
    } = a.site
    else {
        panic!()
    };
    let cfg = v.verification().unwrap().functions()[&function].cfg();
    let states = cfg.block(block).unwrap().instruction_states().unwrap();
    let snapshot = |i| capture(&states[i], unit.memory, &mut LogicBudget::default()).unwrap();
    let input = snapshot(ordinal as usize - 1);
    let output = snapshot(ordinal as usize);
    let verify = |post: &ResourceFootprint| {
        check(
            &t,
            &a.actuals,
            outcome,
            &input,
            post,
            &mut LogicBudget::default(),
        )
    };
    verify(&output).unwrap();
    let mut changed = 0;
    for &id in input.owners.keys() {
        let Ok(prior) = generation(&input, id) else {
            continue;
        };
        let current = generation(&output, id).unwrap();
        if current == prior {
            continue;
        }
        changed += 1;
        // Repair every adjacent attachment as well: this remains a
        // walkable forest, but incorrectly retains a changed constructor.
        let mut bad = output.clone();
        let Seal::Recursive {
            generation: stamp, ..
        } = &mut bad.owners.get_mut(&id).unwrap().seal
        else {
            panic!()
        };
        *stamp = prior;
        for row in bad.owners.values_mut() {
            if let Carrier::Attached {
                parent, generation, ..
            } = &mut row.carrier
                && *parent == id
            {
                *generation = prior;
            }
        }
        assert_eq!(
            edges(&bad, &mut LogicBudget::default()),
            edges(&output, &mut LogicBudget::default())
        );
        assert_eq!(verify(&bad), Err(E::Generation));
    }
    assert_eq!(changed, 3);
    let id = output
        .owners
        .iter()
        .find_map(|(&id, r)| matches!(r.carrier, Carrier::Attached { .. }).then_some(id))
        .unwrap();
    let mut bad = output.clone();
    bad.owners.remove(&id);
    assert_eq!(verify(&bad), Err(E::Generation));
    let mut stale = output.clone();
    let Carrier::Attached {
        generation: stamp, ..
    } = &mut stale.owners.get_mut(&id).unwrap().carrier
    else {
        panic!()
    };
    *stamp = generation(&output, id).unwrap();
    assert_eq!(verify(&stale), Err(E::Generation));
}
