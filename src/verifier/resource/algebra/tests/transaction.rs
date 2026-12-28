//! The old and proposed paths see the same two complete physical states.
//! Keep budgets outside the verifier transaction even when the last check fails.
use super::*;
use physical::Premise;

#[test]
fn last_binding_or_charge_cannot_publish_a_checked_prefix_or_a_new_heap() {
    for tree in [false, true] {
        fixture(tree, |step, output, before, after| {
            let p = Premise {
                at: step.at,
                input: step.input.clone(),
                output: output.clone(),
                required: step.delta.clone(),
                released: BTreeSet::new(),
            };
            let mut old = p.input.clone();
            old.commit(
                &step.delta,
                &output,
                &p.released,
                &mut LogicBudget::default(),
            )
            .unwrap();
            let mut next = p.input.clone();
            let mut b = LogicBudget::default();
            p.apply(&mut next, &step.delta, &mut b).unwrap();
            assert_eq!(old, next);
            assert_eq!(next, output);
            let units = MAX_SUBSTITUTION_NODES - b.remaining();
            let original = (before.clone(), p.input.clone());
            let run = |premise: &Premise, delta: &ResourceDelta, b: &mut LogicBudget| {
                let mut both = original.clone();
                let result = transition::publish(&mut both, |(_, fp)| {
                    let mut candidate = fp.clone();
                    premise.apply(&mut candidate, delta, b)?;
                    Ok((after.clone(), candidate))
                });
                if result.is_err() {
                    assert_eq!(both, original);
                } else {
                    assert_eq!(both, (after.clone(), output.clone()));
                }
                result
            };
            assert_eq!(run(&p, &step.delta, &mut limited(units)), Ok(()));
            let mut short = limited(units - 1);
            assert_eq!(run(&p, &step.delta, &mut short), Err(E::Budget));
            assert_eq!(short.remaining(), 0);
            let mut wrong = p.clone();
            let last = wrong.required.flows.last_mut().unwrap();
            let id = last.source;
            last.destination = None;
            // All separation checks could pass: only the final independently
            // required destination disagrees. Not even the projection changes.
            let mut fp = p.input.clone();
            assert_eq!(
                wrong.apply(&mut fp, &step.delta, &mut limited(units)),
                Err(E::Destination(id))
            );
            assert_eq!(fp, p.input);
            assert_eq!(
                run(&wrong, &step.delta, &mut limited(units)),
                Err(E::Destination(id))
            );
            let mut missing = step.delta.clone();
            missing.flows.pop();
            let legacy = reject(&step, &missing, &p.output);
            assert_eq!(legacy, E::Source(id));
            assert_eq!(run(&p, &missing, &mut limited(units)), Err(legacy));
        });
    }
}

#[test]
fn a_consistent_but_stale_parent_coordinate_still_fails_separation() {
    fixture(true, |step, output, _, _| {
        let mut p = Premise {
            at: step.at,
            input: step.input,
            output,
            required: step.delta,
            released: BTreeSet::new(),
        };
        let moved = p
            .required
            .flows
            .iter_mut()
            .find(|f| {
                matches!(
                    f.destination.as_ref().unwrap().carrier,
                    Carrier::Attached { .. }
                ) && p.input.owners[&f.source].carrier != f.destination.as_ref().unwrap().carrier
            })
            .unwrap();
        let new = moved.destination.as_mut().unwrap();
        new.carrier = p.input.owners[&moved.source].carrier;
        p.output.owners.insert(moved.source, new.clone());
        let mut fp = p.input.clone();
        assert_eq!(
            p.apply(&mut fp, &p.required, &mut LogicBudget::default()),
            Err(E::Generation)
        );
        assert_eq!(fp, p.input);
    });
}
