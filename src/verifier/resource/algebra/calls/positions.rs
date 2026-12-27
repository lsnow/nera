//! Compare the actual closed coordinates of a committed application with the
//! selected formal world. The raw edges cannot stand in for attached tokens.
use super::*;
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
    a: &Application<'_>,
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
    let mut old = edges(input, b)?;
    let new = edges(output, b)?;
    let mut coordinates = Vec::new();
    for (i, field) in positions.into_iter().enumerate() {
        let formal = t
            .inputs
            .iter()
            .find_map(|(name, role)| (*role == Role::Owner(i)).then_some(*name))
            .ok_or(E::Storage)?;
        let root = *a.actuals.get(formal).ok_or(E::Storage)?;
        if old.contains_key(&(root, field)) != occupied[i] {
            return Err(E::Source(root));
        }
        coordinates.push((root, field));
    }
    let mut reopened = BTreeSet::new();
    if let Some((from, to)) = o.relocation {
        let pos = |p: boundary::Position<'_>| {
            a.actuals
                .get(p.root)
                .map(|id| (*id, p.field))
                .ok_or(E::Storage)
        };
        let (src, dst) = (pos(from)?, pos(to)?);
        if coordinates != [src, dst] {
            return Err(E::Storage);
        }
        let member = old.remove(&src).ok_or(E::Source(src.0))?;
        if old.insert(dst, member).is_some() {
            return Err(E::Destination(dst.0));
        }
        reopened.extend([src.0, dst.0, member]);
    }
    if old != new {
        return Err(E::Generation);
    }
    charge(b, input.owners.len())?;
    for (&id, row) in &input.owners {
        if let Seal::Recursive {
            generation: prior, ..
        } = row.seal
            && (generation(output, id)? != prior) != reopened.contains(&id)
        {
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
    let verify = |post| check(&t, a, outcome, &input, post, &mut LogicBudget::default());
    verify(&output).unwrap();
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
