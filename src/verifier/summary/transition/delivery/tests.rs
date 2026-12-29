//! Old per-operation judgments exist only here as a differential oracle.
mod admission;
use super::super::tests::preview;
use super::*;

fn legacy(s: &FunctionSummary) -> bool {
    extraction::profile(s) || s.insertion_worlds() || s.graft_worlds()
}

// Exercise the real publication boundary with a fresh private registry.
// In particular an unchanged SCC candidate cannot authorize a final recheck
// whose only difference is the frozen case identity.
fn publish(name: &str, original: &FunctionSummary, observed: &FunctionSummary) -> bool {
    let mut registry = SummaryRegistry::new(original.binding.clone());
    let mut trial = observed.clone();
    trial.state = SummaryState::Candidate;
    trial.projected_state = SummaryState::Candidate;
    trial.closed = false;
    if original.recursion.is_some() {
        let hypothesis = recursive::seed(original).unwrap();
        let mut component = BTreeMap::from([(name.to_owned(), trial)]);
        let ok = registry.publish_component(
            &mut component,
            &BTreeMap::from([(name.to_owned(), hypothesis)]),
        );
        assert_eq!(ok, component[name].closed);
        ok
    } else {
        registry.close(name, &mut trial);
        trial.closed
    }
}

#[test]
fn strict_descent_binds_both_continuations_to_the_actual_child_and_selector() {
    let v = preview(
        "relocate",
        include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera"),
        "rehome",
        include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let name = "relocate::take";
    let f = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap();
    let s = v.verification().unwrap().functions()[&f.id].summary();
    let proof = s.extraction.as_ref().unwrap();
    assert!(extraction::legacy_descent(s, proof) && s.delivery_profile());
    let traces = &s.extraction_shape.as_ref().unwrap().segment_traces;
    let crate::VirLocation::Instruction { block, .. } = proof.descent else {
        panic!()
    };
    let cuts = traces
        .iter()
        .filter_map(|t| {
            t.cut
                .as_ref()
                .map(|cut| (t.visits.iter().find(|v| v.0 == block).unwrap().1, cut))
        })
        .collect::<Vec<_>>();
    assert_eq!(cuts.len(), 2);
    assert_eq!((cuts[0].0, cuts[1].0), (0, 1));
    assert_eq!(cuts[0].1.arguments, cuts[1].1.arguments);
    assert_eq!(cuts[0].1.child, cuts[1].1.child);
    assert_ne!(cuts[0].1.exposed, cuts[1].1.exposed);
    let worlds = &s.call_uses[0].observation.worlds;
    assert_eq!(worlds.len(), 4);
    for (i, w) in worlds.iter().enumerate() {
        let other = worlds.iter().find(|x| x.results != w.results).unwrap();
        for fault in 0..6 {
            let mut bad = s.clone();
            let o = &mut bad.call_uses[0].observation;
            let x = &mut o.worlds[i];
            match fault {
                0 => x.resources.swap(0, 1),
                1 => x.resources[1].allocation = x.resources[0].allocation,
                2 => x.resources[0].base += 1,
                3 => x.resources[1].size += 1,
                4 => x.results.clone_from(&other.results),
                _ => {
                    x.results.clone_from(&other.results);
                    x.resources.clone_from(&other.resources);
                }
            }
            // Mutate the redundant snapshot too. A count and the same
            // return-evidence sequence still satisfy the old admission.
            bad.extraction_shape.as_mut().unwrap().calls = bad.call_uses.clone();
            assert!(extraction::legacy_descent(&bad, proof));
            assert!(!bad.delivery_profile() && !publish(name, s, &bad));
            assert!(recursive::seed(&bad).is_none() && !recursive::covers(s, &bad));
            assert!(bad.validate_structure(&unit, f.id, v.config()).is_err());
        }
    }
    for fault in 0..8 {
        let mut bad = s.clone();
        let o = &mut bad.call_uses[0].observation;
        let shape = bad.extraction_shape.as_mut().unwrap();
        let t = shape.segment_traces.last_mut().unwrap();
        match fault {
            0 => o.case_ordinal += 1,
            1 => o.instance_site += 1,
            2 => o.arguments[2].0 = o.arguments[0].0,
            3 => o.arguments[1].1 = None,
            4 => t.cut = None,
            5 => t.cut.as_mut().unwrap().detached = false,
            6 => t.visits.iter_mut().find(|v| v.0 == block).unwrap().1 = 0,
            _ => t
                .cut
                .as_mut()
                .unwrap()
                .results
                .clone_from(&cuts[0].1.results),
        }
        shape.calls = bad.call_uses.clone();
        assert!(extraction::legacy_descent(&bad, proof));
        assert!(!bad.delivery_profile() && !publish(name, s, &bad));
        assert!(bad.validate_structure(&unit, f.id, v.config()).is_err());
    }
}

#[test]
fn insertion_publication_requires_a_matching_cut_carrier_and_incidence_delta() {
    let v = preview(
        "relocate",
        include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera"),
        "rehome",
        include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
    );
    let name = "relocate::insert";
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id;
    let s = v.verification().unwrap().functions()[&id].summary();
    assert!(publish(name, s, s));
    for i in 0..2 {
        for fault in 0..8 {
            let mut bad = s.clone();
            let shape = bad.insertion_shape.as_mut().unwrap();
            let proof = bad.insertion.as_mut().unwrap();
            proof
                .plan
                .corrupt_join(i, &mut shape.segment_traces[i], fault);
            shape.proof = proof.clone();
            assert!(proof.plan.observed(&shape.segment_traces));
            assert!(
                !bad.delivery_profile() && !publish(name, s, &bad),
                "{i} {fault}"
            );
            assert!(bad.validate_structure(&unit, id, v.config()).is_err());
        }
    }
}

#[test]
fn ordered_comparisons_and_returned_roles_are_not_interchangeable_at_publication() {
    let src = include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera");
    let [ordered, equal] = ["key<=item.key", "item.key==key"].map(|guard| {
        preview(
            "relocate",
            &src.replace("item.key==key", guard),
            "rehome",
            include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
        )
    });
    let name = "relocate::take";
    for (v, other) in [(&ordered, &equal), (&equal, &ordered)] {
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let id = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id;
        let s = v.verification().unwrap().functions()[&id].summary();
        let alt = other.verification().unwrap().functions()[&id].summary();
        assert_eq!(s.effects, alt.effects);
        assert_eq!(
            s.extraction.as_ref().unwrap().exits,
            alt.extraction.as_ref().unwrap().exits
        );
        assert!(publish(name, s, s));
        let n = s.return_count;
        for i in 0..=2 * n {
            let mut bad = s.clone();
            let shape = bad.extraction_shape.as_mut().unwrap();
            let proof = bad.extraction.as_mut().unwrap();
            if i == 2 * n {
                proof.plan.replace_probe(
                    &alt.extraction.as_ref().unwrap().plan,
                    &mut shape.segment_traces,
                    false,
                );
            } else {
                proof
                    .plan
                    .corrupt_return(i % n, &mut shape.segment_traces, i >= n);
            }
            shape.proof = proof.clone();
            assert_eq!(proof.plan.observed(&shape.segment_traces), i >= n);
            assert!(!bad.delivery_profile() && !publish(name, s, &bad));
            assert!(recursive::seed(&bad).is_none() && !recursive::covers(s, &bad));
            assert!(bad.validate_structure(&unit, id, v.config()).is_err());
        }
    }
}

#[test]
fn simultaneous_probe_and_load_swaps_do_not_rewrite_the_controlling_comparison() {
    let src = include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera");
    let mut src = src.replace("key:u64, }", "key:u64, rank:u64, }");
    for node in ["head", "first", "second", "tail"] {
        src = src.replace(
            &format!("{node}.key="),
            &format!("{node}.rank=42; {node}.key="),
        );
    }
    let [key, rank] = ["k", "r"].map(|word| {
        preview(
            "relocate",
            &src.replace(
                "if item.key==key {",
                &format!("let k=item.key; let r=item.rank; if {word}==key {{"),
            ),
            "rehome",
            include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
        )
    });
    for (v, other) in [(&key, &rank), (&rank, &key)] {
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let name = "relocate::take";
        let id = unit
            .runtime()
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .id;
        let s = v.verification().unwrap().functions()[&id].summary();
        let alt = other.verification().unwrap().functions()[&id].summary();
        assert_eq!(s.effects, alt.effects);
        for reads in [false, true] {
            let mut bad = s.clone();
            let p = bad.extraction.as_mut().unwrap();
            let shape = bad.extraction_shape.as_mut().unwrap();
            p.plan.replace_probe(
                &alt.extraction.as_ref().unwrap().plan,
                &mut shape.segment_traces,
                reads,
            );
            shape.proof = p.clone();
            assert!(p.plan.observed(&shape.segment_traces));
            assert!(!bad.delivery_profile() && !publish(name, s, &bad));
            assert!(recursive::seed(&bad).is_none());
            assert!(bad.validate_structure(&unit, id, v.config()).is_err());
        }
    }
}

#[test]
fn position_tags_require_physical_occupancy_even_when_the_reads_and_blocks_coincide() {
    let v = preview(
        "nursery",
        include_str!("../../../../../spec/cases/modules/intrusive/nursery.nera"),
        "garden",
        include_str!("../../../../../spec/cases/modules/intrusive/garden.nera"),
    );
    let name = "nursery::graft";
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap()
        .id;
    let s = v.verification().unwrap().functions()[&id].summary();
    let reject = |bad: &FunctionSummary| {
        assert!(!bad.delivery_profile() && !publish(name, s, bad));
        assert!(bad.validate_structure(&unit, id, v.config()).is_err());
    };
    for (i, j) in [(0, 2), (0, 3), (2, 3)] {
        // Do not swap evidence numbers, traces, or any transport. Even the
        // new no-op destination map is consistent with the proposed labels.
        let mut bad = s.clone();
        let proof = bad.graft.as_mut().unwrap();
        proof.exits.swap(i, j);
        for k in [i, j] {
            proof.frontiers[k].relabel_unchanged(proof.exits[k].0);
        }
        assert!(proof.covers_positions());
        let shape = bad.graft_shape.as_mut().unwrap();
        shape.proof = proof.clone();
        reject(&bad);
        // Swapping the physical traces as well loses their actual visits.
        bad.graft_shape.as_mut().unwrap().position_traces.swap(i, j);
        reject(&bad);
    }
    for read in [false, true] {
        for extra in [false, true] {
            let mut bad = s.clone();
            let items = if read {
                &mut bad.effects.may_read
            } else {
                &mut bad.effects.may_write
            };
            let Knowledge::Known(items) = items else {
                panic!()
            };
            let child = items
                .iter_mut()
                .find(|item| matches!(item.resource, ResourceName::InductiveChild { .. }))
                .unwrap();
            let original = child.clone();
            child.resource = ResourceName::InductiveChild { parameter: 2 };
            if extra {
                items.push(original);
            }
            bad.effects_shape = bad.effects.clone();
            for w in &mut bad.world_shapes {
                w.effects = bad.effects.clone();
            }
            let Knowledge::Known(alts) = &mut bad.normal_returns else {
                panic!()
            };
            alts[0].worlds.clone_from(&bad.world_shapes);
            reject(&bad);
        }
    }
}

#[test]
fn delivery_products_replace_the_three_legacy_world_judgments() {
    for (v, names) in [
        (
            preview(
                "relocate",
                include_str!("../../../../../spec/cases/modules/intrusive/relocate.nera"),
                "rehome",
                include_str!("../../../../../spec/cases/modules/intrusive/rehome.nera"),
            ),
            vec!["relocate::take", "relocate::insert"],
        ),
        (
            preview(
                "nursery",
                include_str!("../../../../../spec/cases/modules/intrusive/nursery.nera"),
                "garden",
                include_str!("../../../../../spec/cases/modules/intrusive/garden.nera"),
            ),
            vec!["nursery::graft"],
        ),
    ] {
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        for name in names {
            let f = unit
                .runtime()
                .functions
                .iter()
                .find(|f| f.name == name)
                .unwrap();
            let s = v.verification().unwrap().functions()[&f.id].summary();
            assert!(
                legacy(s) && s.delivery_profile() && publish(name, s, s),
                "{name}"
            );
            let mut wrong = s.clone();
            let exits = if let Some(shape) = &mut wrong.insertion_shape {
                &mut shape.exits
            } else if let Some(shape) = &mut wrong.extraction_shape {
                &mut shape.exits
            } else {
                &mut wrong.graft_shape.as_mut().unwrap().exits
            };
            // Change only the last frozen case, not the constructor proof,
            // return_evidence, alternative or world. Legacy checked blocks
            // at best and cannot distinguish this mutation.
            exits.last_mut().unwrap().1 += 1;
            assert!(legacy(&wrong) && !wrong.delivery_profile());
            assert!(!publish(name, s, &wrong));
            if s.extraction.is_some() {
                assert!(recursive::seed(&wrong).is_none());
                assert!(!recursive::covers(s, &wrong));
            }
            assert!(wrong.validate_structure(&unit, f.id, v.config()).is_err());
            if s.graft.is_none() {
                let observed = if let Some(shape) = &s.extraction_shape {
                    &shape.segment_traces
                } else {
                    &s.insertion_shape.as_ref().unwrap().segment_traces
                };
                let widths = observed.iter().map(|t| t.stores.len()).collect::<Vec<_>>();
                if s.extraction.is_some() {
                    assert_eq!(widths, [0, 0, 4, 0, 0]);
                } else {
                    assert_eq!(widths, [2, 4]);
                }
                // Swap labels only, not the route, in the plan, exit list
                // and private proof copy. Coverage and all writes survive.
                for i in 0..s.return_count {
                    for j in i + 1..s.return_count {
                        let mut changed = s.clone();
                        if let Some(p) = &mut changed.extraction {
                            let (a, b) = (p.exits[i].0, p.exits[j].0);
                            p.exits[i].0 = b;
                            p.exits[j].0 = a;
                            p.plan.exchange_guards(i, j);
                            assert!(crate::verifier::inductive::extraction::Case::covers(
                                p.exits.iter().map(|x| x.0)
                            ));
                            changed.extraction_shape.as_mut().unwrap().proof = p.clone();
                        } else {
                            let p = changed.insertion.as_mut().unwrap();
                            let (a, b) = (p.exits[i].0, p.exits[j].0);
                            p.exits[i].0 = b;
                            p.exits[j].0 = a;
                            p.plan.exchange_guards(i, j);
                            assert!(p.covers_suffix());
                            changed.insertion_shape.as_mut().unwrap().proof = p.clone();
                        }
                        assert!(!changed.delivery_profile() && !publish(name, s, &changed));
                        assert!(changed.validate_structure(&unit, f.id, v.config()).is_err());
                    }
                }
                // Keep the edited plan and its redundant copy in agreement.
                // The independent physical observations must reject the pair.
                for fault in 0..12 {
                    let mut changed = s.clone();
                    if let Some(p) = &mut changed.extraction {
                        if fault < 6 {
                            p.plan.corrupt_stores(fault);
                        } else {
                            p.plan.corrupt_path(fault - 6);
                        }
                        changed.extraction_shape.as_mut().unwrap().proof = p.clone();
                    } else {
                        let p = changed.insertion.as_mut().unwrap();
                        if fault < 6 {
                            p.plan.corrupt_stores(fault);
                        } else {
                            p.plan.corrupt_path(fault - 6);
                        }
                        changed.insertion_shape.as_mut().unwrap().proof = p.clone();
                    }
                    assert!(!changed.delivery_profile());
                    assert!(!publish(name, s, &changed));
                    assert!(changed.validate_structure(&unit, f.id, v.config()).is_err());
                }
            }
            if s.graft.is_some() {
                // Even a complete proof copy cannot supply CFG observations.
                for fault in 0..10 {
                    let mut changed = s.clone();
                    let p = changed.graft.as_mut().unwrap();
                    match fault {
                        7 => p.cells.swap(0, 2),
                        8 => p.keys.swap(0, 1),
                        9 => std::sync::Arc::make_mut(&mut p.body).blocks.reverse(),
                        _ => p
                            .frontiers
                            .iter_mut()
                            .find(|f| f.relocation().is_some())
                            .unwrap()
                            .corrupt(fault),
                    }
                    changed.graft_shape.as_mut().unwrap().proof = p.clone();
                    assert!(!changed.delivery_profile());
                    assert!(!publish(name, s, &changed));
                    assert!(changed.validate_structure(&unit, f.id, v.config()).is_err());
                }
                // Even swapping the conditions with their event traces and
                // editing the private snapshot must not rename two bb3 cases.
                for i in 0..s.return_count {
                    for j in i + 1..s.return_count {
                        for tags in [false, true] {
                            let mut changed = s.clone();
                            let p = changed.graft.as_mut().unwrap();
                            p.frontiers.swap(i, j);
                            if tags {
                                p.exits.swap(i, j);
                            }
                            changed.graft_shape.as_mut().unwrap().proof = p.clone();
                            assert!(!changed.delivery_profile());
                            assert!(!publish(name, s, &changed));
                            assert!(changed.validate_structure(&unit, f.id, v.config()).is_err());
                        }
                    }
                }
            }
            for i in 0..s.return_count {
                // Preserve every block, ordinal, return, and the total count.
                // Change the constructor tag in BOTH the proof and its copy.
                // Only a check of the domain can find the missing clause.
                let mut duplicate = s.clone();
                let other = (i + 1) % s.return_count;
                if let Some(p) = &mut duplicate.extraction {
                    p.exits[i].0 = p.exits[other].0;
                    duplicate.extraction_shape.as_mut().unwrap().proof = p.clone();
                } else if let Some(p) = &mut duplicate.insertion {
                    p.exits[i].0 = p.exits[other].0;
                    duplicate.insertion_shape.as_mut().unwrap().proof = p.clone();
                } else {
                    let p = duplicate.graft.as_mut().unwrap();
                    p.exits[i].0 = p.exits[other].0;
                    duplicate.graft_shape.as_mut().unwrap().proof = p.clone();
                }
                assert!(!duplicate.delivery_profile());
                assert!(!publish(name, s, &duplicate));
                assert!(
                    duplicate
                        .validate_structure(&unit, f.id, v.config())
                        .is_err()
                );
                for fault in 0..8 {
                    let mut bad = s.clone();
                    let Knowledge::Known(alts) = &mut bad.normal_returns else {
                        panic!()
                    };
                    let w = &mut alts[0].worlds[i];
                    match fault {
                        0 => w.return_evidence = (i + 1) % s.return_count,
                        1 => w.resources[0].liveness = LivenessState::Dead,
                        2 => w.resources[0].size += 1,
                        3 => w.resources[0].storage = ResourceStorage::Heap,
                        4 => w.effects.may_write = Knowledge::Unknown,
                        5 => {
                            w.resources.pop();
                        }
                        6 => {
                            let SummaryValue::Permission(p) =
                                &mut w.values.last_mut().unwrap().value
                            else {
                                panic!()
                            };
                            p.free = if p.free == FreeCapability::Yes {
                                FreeCapability::No
                            } else {
                                FreeCapability::Yes
                            };
                        }
                        // Keep the typed pointer and its permission together.
                        // A wrong destination is not a type or size error.
                        _ => match w.values.as_mut_slice() {
                            [ptr, perm] => {
                                let SummaryValue::Pointer(p) = &mut ptr.value else {
                                    panic!()
                                };
                                let SummaryValue::Permission(t) = &mut perm.value else {
                                    panic!()
                                };
                                let other = w
                                    .resources
                                    .iter()
                                    .find(|r| p.resource != Knowledge::Known(r.name.clone()))
                                    .map_or(ResourceName::InductiveChild { parameter: 0 }, |r| {
                                        r.name.clone()
                                    });
                                p.resource = Knowledge::Known(other);
                                t.resource = p.resource.clone();
                            }
                            [_] => {
                                let [a, b] = w.resources[2].payloads.as_mut_slice() else {
                                    panic!()
                                };
                                std::mem::swap(&mut a.state, &mut b.state);
                            }
                            _ => panic!(),
                        },
                    }
                    // Corrupt the redundant snapshot too: rejecting a changed
                    // Debug DTO by equality alone is not a product proof.
                    bad.world_shapes[i] = w.clone();
                    assert!(
                        !legacy(&bad) && !bad.delivery_profile(),
                        "{name} {i} {fault}"
                    );
                    assert!(!publish(name, s, &bad));
                    assert!(bad.validate_structure(&unit, f.id, v.config()).is_err());
                }
            }
        }
    }
}
