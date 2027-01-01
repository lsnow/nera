use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

#[test]
fn two_by_two_delivery_uses_real_groups_before_v4_rejects_the_arity() {
    let lib = concat!(
        include_str!("../../../../../spec/cases/modules/intrusive/splice.nera"),
        "\n",
        include_str!("../../../../../tests/support/cross-packages.nera")
    );
    let app = include_str!("../../../../../spec/cases/modules/intrusive/exchange.nera")
        .replace(
            "use splice::Parts;",
            "use splice::Parts; use splice::Both; use splice::cross;",
        )
        .replace(
            "let other=y.rest;",
            "let pair=cross(x.rest,y.rest); let other=pair.right;",
        )
        .replace("let rest=x.rest;", "let rest=pair.left;");
    let file = |name: &str, src: &str| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), src))
    };
    let c = CompilerSession::modules(
        SourceDatabase::new(vec![file("splice", lib), file("exchange", &app)]).unwrap(),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    let a = c.analyze("exchange").unwrap();
    let hir = a.frontend().hir().unwrap();
    let v = c.verify("exchange").unwrap();
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    let unit = v.validated_unit().unwrap();
    let runtime = unit.runtime();
    let id = runtime
        .functions
        .iter()
        .find(|f| f.name == "splice::cross")
        .unwrap()
        .id;
    let f = &hir.functions()[id.get() as usize];
    let abi = &runtime.abis.function(id).unwrap().signature;
    let proof = &v.verification().unwrap().functions()[&id];
    let product = crate::verifier::summary::transition::product_abi(
        proof.summary(),
        unit,
        id,
        proof.cfg(),
        &mut LogicBudget::default(),
    )
    .unwrap();
    let short = hir.layout_of(f.signature.parameters[0]).unwrap();
    let both = hir.layout_of(f.signature.return_type).unwrap();
    let parts = [short, short];
    let rows = offsets(both, &parts).unwrap();
    let binding = &abi.results()[0];
    assert!(product.agrees(binding, &rows).is_some());
    let [a, b, c, d] = rows.iter().flatten().copied().collect::<Vec<_>>()[..] else {
        panic!()
    };
    for wrong in [
        vec![vec![a, b, c, d]],
        vec![vec![a], vec![b, c, d]],
        vec![vec![a, c], vec![b, d]],
        vec![vec![b, a], vec![c, d]],
        vec![vec![a, b], vec![a, b]],
    ] {
        assert!(product.agrees(binding, &wrong).is_none());
    }
    let check = |eq: Option<&Equation>| {
        prove(
            proof.summary(),
            (abi, &product),
            &parts,
            Some(both),
            &parts,
            eq,
            &mut LogicBudget::default(),
        )
    };
    let eq = &hir.specs().deliveries[&f.id];
    assert_eq!(eq.sources, [(0, 0), (1, 1), (1, 0), (0, 1)]);
    let checked = check(Some(eq)).unwrap();
    assert!(checked.v4().is_none());
    assert!(check(None).is_none());
    for mut rank in 1..24 {
        let mut wrong = eq.clone();
        for i in (1..4).rev() {
            wrong.sources.swap(i, i - rank % (i + 1));
            rank /= i + 1;
        }
        assert!(check(Some(&wrong)).is_none());
    }
    let report = crate::verifier::algebra::calls(&v, id, &mut LogicBudget::default()).unwrap();
    assert_eq!(report.steps.len(), 1);
    let delta = &report.steps[0].delta;
    assert_eq!(delta.flows.len(), 4);
    assert_eq!(delta.returned_buffers.len(), 3);
    assert_eq!(delta.frame.len(), 2);
    assert!(
        v.verification()
            .unwrap()
            .trust_report()
            .entries()
            .is_empty()
    );
    assert_eq!(
        crate::interpret(unit.resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [crate::VirRuntimeValue::U64(42)]
    );
    let issuer = CompilerSession::new(
        SourceDatabase::new(vec![file("splice", lib)]).unwrap(),
        Default::default(),
    )
    .unwrap();
    assert!(matches!(
        issuer.verify_provider("splice"),
        Err(crate::session::ProviderError::Interface(
            crate::InterfaceArtifactError::Inconsistent("unsupported by-value package signature")
        ))
    ));
}

#[test]
fn split_and_merge_require_each_actual_slot_and_footprint_in_every_world() {
    let file = |name: &str, src: &str| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), src))
    };
    let c = CompilerSession::modules(
        SourceDatabase::new(vec![
            file(
                "splice",
                include_str!("../../../../../spec/cases/modules/intrusive/splice.nera"),
            ),
            file(
                "exchange",
                include_str!("../../../../../spec/cases/modules/intrusive/exchange.nera"),
            ),
        ])
        .unwrap(),
        Default::default(),
        "exchange::main",
    )
    .unwrap();
    let a = c.analyze("exchange").unwrap();
    let hir = a.frontend().hir().unwrap();
    let preview = c.verify("exchange").unwrap();
    let runtime = &preview.validated_unit().unwrap().as_unit().runtime;
    for (op, exit) in [
        ("splice::remove", SealedExit::PackageSplit),
        ("splice::insert", SealedExit::PackageMerged),
    ] {
        let id = runtime.functions.iter().find(|f| f.name == op).unwrap().id;
        let sig = &hir.functions()[id.get() as usize].signature;
        let abi = &runtime.abis.function(id).unwrap().signature;
        let inputs = sig
            .parameters
            .iter()
            .map(|&t| hir.layout_of(t).unwrap())
            .collect::<Vec<_>>();
        let output = hir.layout_of(sig.return_type).unwrap();
        let mut parts = vec![];
        if exit == SealedExit::PackageSplit {
            for field in &output.fields {
                parts.push(hir.layout_of(hir.field(field.field).unwrap().ty).unwrap());
            }
        }
        let declaration = &hir.specs().deliveries[&hir.functions()[id.get() as usize].id];
        let expected = if exit == SealedExit::PackageSplit {
            [(0, 0), (0, 2), (0, 1)]
        } else {
            [(0, 0), (1, 0), (0, 1)]
        };
        assert_eq!(declaration.sources, expected);
        let s = preview.verification().unwrap().functions()[&id].summary();
        let cfg = preview.verification().unwrap().functions()[&id].cfg();
        let product = crate::verifier::summary::transition::product_abi(
            s,
            preview.validated_unit().unwrap(),
            id,
            cfg,
            &mut Default::default(),
        )
        .unwrap();
        let check = |s: &FunctionSummary| {
            prove(
                s,
                (abi, &product),
                &inputs,
                Some(output),
                &parts,
                Some(declaration),
                &mut Default::default(),
            )?
            .v4()
        };
        assert_eq!(check(s).unwrap().0, exit);
        let valid = |summary: &FunctionSummary| {
            crate::verifier::summary::transition::product_abi(
                summary,
                preview.validated_unit().unwrap(),
                id,
                cfg,
                &mut Default::default(),
            )
            .is_some()
        };
        assert!(valid(s));
        for change in 0..4 {
            let mut bad = s.clone();
            let Knowledge::Known(alts) = &mut bad.normal_returns else {
                panic!()
            };
            let world = &mut alts[0].worlds[0];
            match change {
                0 => world.return_evidence += 1,
                1 => world.values.swap(0, 1),
                2 => {
                    world.values.pop();
                }
                _ => {
                    world.values[0].value = world.values[1].value.clone();
                }
            }
            assert!(!valid(&bad));
        }
        use crate::predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES};
        let run = |n| {
            let mut budget = LogicBudget::default();
            budget.charge(MAX_SUBSTITUTION_NODES - n).unwrap();
            let result = prove(
                s,
                (abi, &product),
                &inputs,
                Some(output),
                &parts,
                Some(declaration),
                &mut budget,
            )
            .and_then(Checked::v4);
            (result, n - budget.remaining())
        };
        let (_, cost) = run(MAX_SUBSTITUTION_NODES);
        assert_eq!(run(cost).0, check(s));
        assert!(run(cost - 1).0.is_none());
        let out = buffer(&abi.results()[0]).unwrap();
        let last = buffer(abi.parameters().last().unwrap()).unwrap();
        // A different private permutation can be internally consistent.
        // Repair both halves (pointer and token) and the declared sources:
        // only the separate V4 compatibility requirement should reject it.
        let mut other = s.clone();
        let mut permuted = declaration.clone();
        permuted.sources.swap(1, 2);
        let Knowledge::Known(alternatives) = &mut other.normal_returns else {
            panic!()
        };
        for w in alternatives.iter_mut().flat_map(|a| &mut a.worlds) {
            let payloads = &mut w
                .resources
                .iter_mut()
                .find(|r| r.name == out)
                .unwrap()
                .payloads;
            let (head, tail) = payloads.split_at_mut(2);
            std::mem::swap(&mut head[1].state, &mut tail[0].state);
        }
        let mut b = LogicBudget::default();
        let physical = prove(
            &other,
            (abi, &product),
            &inputs,
            Some(output),
            &parts,
            Some(&permuted),
            &mut b,
        )
        .unwrap();
        assert!(physical.v4().is_none());
        assert!(check(&other).is_none());
        assert!(
            prove(
                s,
                (abi, &product),
                &inputs,
                Some(output),
                &parts,
                None,
                &mut LogicBudget::default()
            )
            .is_none()
        );
        let mut partial = s.clone();
        let Knowledge::Known(writes) = &mut partial.effects.may_write else {
            panic!()
        };
        let i=writes.iter().position(|w|matches!(&w.resource,ResourceName::Input{payload_offsets,..} if !payload_offsets.is_empty())).unwrap();
        writes.remove(i);
        assert!(check(&partial).is_none());
        for case in 0..6 {
            let mut bad = s.clone();
            let Knowledge::Known(alts) = &mut bad.normal_returns else {
                panic!()
            };
            let worlds = &mut alts[0].worlds;
            let mut w = worlds[0].clone();
            let payloads = &mut w
                .resources
                .iter_mut()
                .find(|r| r.name == out)
                .unwrap()
                .payloads;
            match case {
                0 => {
                    // Same union of owners, but wrong group or position.
                    let (head, tail) = payloads.split_at_mut(2);
                    std::mem::swap(&mut head[1].state, &mut tail[0].state);
                }
                1 => payloads[2].state = payloads[1].state.clone(),
                2 => {
                    let SummaryMovePath::Available { pointer, .. } = &mut payloads[2].state else {
                        panic!()
                    };
                    pointer.domain = SummaryDomain::Unknown;
                }
                3 => {
                    w.resources
                        .iter_mut()
                        .find(|r| r.name == last)
                        .unwrap()
                        .payloads[0]
                        .state = SummaryMovePath::Unknown
                }
                4 => w.effects.may_write = Knowledge::Unknown,
                _ => w.effects.may_free = Knowledge::Known(vec![last.clone()]),
            }
            worlds.push(w);
            assert!(check(&bad).is_none(), "{op} {case}");
        }
    }
}

#[test]
fn a_second_bad_world_cannot_hide_behind_a_complete_package_or_a_may_free_union() {
    let file = |name: &str, source: &str| {
        SourceInput::new(name, SourceFile::from_text(format!("{name}.nera"), source))
    };
    let compiler = CompilerSession::modules(
        SourceDatabase::new(vec![
            file(
                "chain",
                include_str!("../../../../../spec/cases/modules/intrusive/chain.nera"),
            ),
            file(
                "client",
                include_str!("../../../../../spec/cases/modules/intrusive/client.nera"),
            ),
        ])
        .unwrap(),
        Default::default(),
        "client::main",
    )
    .unwrap();
    let analysis = compiler.analyze("client").unwrap();
    let hir = analysis.frontend().hir().unwrap();
    let preview = compiler.verify("client").unwrap();
    let runtime = &preview.validated_unit().unwrap().as_unit().runtime;
    for (op, expected) in [
        ("chain::take_front", SealedExit::PackageReturned),
        ("chain::destroy", SealedExit::PackageReleased),
    ] {
        let id = runtime.functions.iter().find(|f| f.name == op).unwrap().id;
        let f = &hir.functions()[id.get() as usize];
        let abi = &runtime.abis.function(id).unwrap().signature;
        let before = hir.layout_of(f.signature.parameters[0]);
        let after = if expected == SealedExit::PackageReturned {
            hir.layout_of(f.signature.return_type)
        } else {
            None
        };
        let summary = preview.verification().unwrap().functions()[&id].summary();
        let product = crate::verifier::summary::transition::product_abi(
            summary,
            preview.validated_unit().unwrap(),
            id,
            preview.verification().unwrap().functions()[&id].cfg(),
            &mut Default::default(),
        )
        .unwrap();
        let check = |body: &FunctionSummary| {
            prove(
                body,
                (abi, &product),
                &[before.unwrap()],
                after,
                &[],
                None,
                &mut Default::default(),
            )?
            .v4()
        };
        assert_eq!(check(summary).unwrap().0, expected);
        let root = buffer(&abi.parameters()[0]).unwrap();
        let mut partial = summary.clone();
        partial.effects.may_free = Knowledge::Unknown;
        assert!(check(&partial).is_none());
        for case in 0..5 {
            let mut changed = summary.clone();
            let Knowledge::Known(alts) = &mut changed.normal_returns else {
                panic!()
            };
            let worlds = &mut alts[0].worlds;
            let mut bad = worlds[0].clone();
            match case {
                0 => bad.effects.may_read = Knowledge::Unknown,
                1 => {
                    bad.resources
                        .iter_mut()
                        .find(|r| r.name == root)
                        .unwrap()
                        .payloads[0]
                        .state = SummaryMovePath::Unknown
                }
                _ if after.is_some() => {
                    let out = buffer(&abi.results()[0]).unwrap();
                    let cells = &mut bad
                        .resources
                        .iter_mut()
                        .find(|r| r.name == out)
                        .unwrap()
                        .payloads;
                    let other = cells[1].state.clone();
                    let SummaryMovePath::Available { permission, .. } = &mut cells[0].state else {
                        panic!()
                    };
                    match case {
                        2 => permission.free = FreeCapability::No,
                        3 => permission.availability = PermissionAvailability::Consumed,
                        _ => cells[0].state = other,
                    }
                }
                _ => {
                    let Knowledge::Known(frees) = &mut bad.effects.may_free else {
                        panic!()
                    };
                    let member = bad
                        .resources
                        .iter_mut()
                        .find(|r| r.name == frees[0])
                        .unwrap();
                    match case {
                        2 => member.liveness = LivenessState::Live,
                        3 => member.ownership = OwnershipState::Owned,
                        _ => {
                            frees.pop();
                        }
                    }
                }
            }
            worlds.push(bad);
            assert!(check(&changed).is_none(), "{op} {case}");
        }
    }
}
