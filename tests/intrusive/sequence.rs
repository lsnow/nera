//! Optional node-order proofs on the exact same immutable preview as safety.
use super::{stream_tests::owners, *};
use Atom::*;
use Part::*;
use nera::{
    predicate_logic::{LogicBudget, MAX_SUBSTITUTION_NODES},
    verification::VerificationPreview,
    verifier::inductive::extraction::{Case, ExtractionFailure, sequence::*},
};

fn id(v: &VerificationPreview, name: &str) -> VirFunctionId {
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    v.validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name.rsplit("::").next() == Some(name))
        .unwrap()
        .id
}
fn key(v: &VerificationPreview) -> Selector {
    let memory = v.validated_unit().unwrap().runtime().memory;
    let keys = memory
        .fields
        .iter()
        .filter(|f| {
            matches!(
                memory.kind(f.ty),
                Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(keys.len(), 1);
    Selector::Field(keys[0].id)
}
fn prove(v: &VerificationPreview, name: &str, spec: &SequenceSpec) -> SequenceReport {
    let proof = verify(v, id(v, name), spec, &mut LogicBudget::default()).unwrap();
    eprintln!(
        "{name}: {} equations, {} block visits, {} steps",
        proof.equations.len(),
        proof.block_visits,
        proof.logic_steps
    );
    proof
}
fn extraction(v: &VerificationPreview, name: &str, by: Selector) -> SequenceReport {
    let proof = prove(v, name, &SequenceSpec::first_internal(by));
    let summary = v.verification().unwrap().functions()[&id(v, name)].summary();
    let exits = &summary.extraction.as_ref().unwrap().exits;
    assert_eq!(proof.equations.len(), 5);
    for (i, (case, word, member)) in [
        (Case::Singleton, vec![Head], None),
        (Case::LastChild, vec![Head, Next], None),
        (Case::Here, vec![Head, Suffix], Some(Item)),
        (Case::ThereMiss, vec![Head, Next, Suffix], None),
        (Case::ThereHit, vec![Head, Next, Prefix, Suffix], Some(Item)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_eq!(case, exits[i].0);
        assert_eq!(
            proof.equations[i],
            Equation {
                branch: Branch::Extract(case),
                site: VirLocation::Terminator {
                    function: id(v, name),
                    block: exits[i].1
                },
                remaining: word,
                detached: member
            }
        );
    }
    proof
}

#[test]
fn real_ssa_exits_prove_the_first_internal_match_and_insert_after_root() {
    for (library, app) in [
        (RELOCATE, REHOME_MATCH),
        (RELOCATE_EXPLICIT, REHOME),
        (RELOCATE, &same_match()),
        (&singleton_destination(), REHOME_MATCH),
    ] {
        let v = rehome(library, app).verify("rehome").unwrap();
        extraction(&v, "take", key(&v));
        let p = prove(&v, "insert", &SequenceSpec::after_root());
        assert_eq!(p.equations.len(), 2);
        for (e, (suffix, word)) in p
            .equations
            .iter()
            .zip([(false, vec![Head, Item]), (true, vec![Head, Item, Suffix])])
        {
            assert_eq!(e.branch, Branch::Insert { suffix });
            assert_eq!(e.remaining, word);
            assert_eq!(e.detached, None);
        }
    }
}

#[test]
fn converged_insert_retains_two_sequence_equations_at_one_site() {
    let v = rehome(&shared_insert(RELOCATE), REHOME_MATCH)
        .verify("rehome")
        .unwrap();
    let report = prove(&v, "insert", &SequenceSpec::after_root());
    let [empty, full] = report.equations.as_slice() else {
        panic!()
    };
    assert_eq!(empty.site, full.site);
    assert_eq!(empty.branch, Branch::Insert { suffix: false });
    assert_eq!(full.branch, Branch::Insert { suffix: true });
    assert_eq!(empty.remaining, [Head, Item]);
    assert_eq!(full.remaining, [Head, Item, Suffix]);
}

#[test]
fn the_address_selector_and_an_opaque_word_selector_are_distinct() {
    let v = enclosed(ENCLOSED, PROBE).verify("probe").unwrap();
    extraction(&v, "take", Selector::Address);
    for text in [
        extraction_sealed::SOURCE.to_string(),
        extraction_sealed::at(13, Some(9)),
        extraction_sealed::foreign(),
    ] {
        let preview = verification::verify_source(
            &SourceFile::from_text("local.nera", &text),
            Default::default(),
        );
        extraction(&preview, "take", Selector::Address);
    }
    let lib = SEARCH
        .replace(
            "key:u64, prev:ptr<List>, next:ptr<List>",
            "next:ptr<List>, prev:ptr<List>, code:u64",
        )
        .replace("take(", "remove(")
        .replace(".key", ".code");
    let app = FOUND_MATCH.replace("take", "remove");
    let v = search(&lib, &app).verify("found").unwrap();
    extraction(&v, "remove", key(&v));
}

#[test]
fn standalone_provider_checks_source_field_names_without_strengthening_the_interface() {
    let session =
        |src: &str| CompilerSession::new(db(&[("relocate", src)]), Default::default()).unwrap();
    let original = session(RELOCATE);
    let signed = original.verify_provider("relocate").unwrap();
    let public = signed.root().summary().clone();
    let spec = SequenceSpec::first_internal(Selector::Field("key"));
    let mut budget = LogicBudget::default();
    let take = original
        .verify_provider_sequence(&signed, "take", spec.clone(), &mut budget)
        .unwrap();
    let insert = original
        .verify_provider_sequence(&signed, "insert", SequenceSpec::after_root(), &mut budget)
        .unwrap();
    assert_eq!((take.equations.len(), insert.equations.len()), (5, 2));
    assert_eq!((take.logic_steps, insert.logic_steps), (1113, 249));
    eprintln!(
        "standalone take/insert: {}/{} steps",
        take.logic_steps, insert.logic_steps
    );
    assert_eq!(
        original.verify_provider_sequence(
            &signed,
            "take",
            SequenceSpec::first_internal(Selector::Field("unknown")),
            &mut budget
        ),
        Err(SequenceError::Unsupported)
    );
    let changed = session(
        &RELOCATE
            .replace(
                "prev:ptr<List>, next:ptr<List>, key:u64",
                "code:u64, next:ptr<List>, prev:ptr<List>",
            )
            .replace(".key", ".code"),
    );
    assert_eq!(
        changed.verify_provider_sequence(&signed, "take", spec.clone(), &mut budget),
        Err(SequenceError::Input)
    );
    let other = changed.verify_provider("relocate").unwrap();
    assert_eq!(
        changed.verify_provider_sequence(&other, "take", spec, &mut budget),
        Err(SequenceError::Unsupported)
    );
    let by_code = SequenceSpec::first_internal(Selector::Field("code"));
    assert_eq!(
        changed
            .verify_provider_sequence(&other, "take", by_code, &mut budget)
            .unwrap()
            .equations,
        take.equations
    );
    assert_eq!(signed.root().summary(), &public);
    let enclosed = CompilerSession::new(db(&[("enclosed", ENCLOSED)]), Default::default()).unwrap();
    let private = enclosed.verify_provider("enclosed").unwrap();
    let by_address = SequenceSpec::first_internal(Selector::Address);
    assert_eq!(
        enclosed
            .verify_provider_sequence(&private, "take", by_address, &mut budget)
            .unwrap()
            .equations
            .len(),
        5
    );
}

#[test]
fn observed_prefix_preserves_each_original_context_at_shared_take_and_insert_returns() {
    let lib = shared_insert(&returned_edge(&reread_frame(&shared_take(RELOCATE))));
    let provider = CompilerSession::new(db(&[("relocate", &lib)]), Default::default()).unwrap();
    let signed = provider.verify_provider("relocate").unwrap();
    let v = rehome(&lib, REHOME_MATCH).verify("rehome").unwrap();
    for (name, public, local) in [
        (
            "take",
            SequenceSpec::first_internal(Selector::Field("key")),
            SequenceSpec::first_internal(key(&v)),
        ),
        (
            "insert",
            SequenceSpec::after_root(),
            SequenceSpec::after_root(),
        ),
    ] {
        let report = provider
            .verify_provider_sequence(&signed, name, public.clone(), &mut LogicBudget::default())
            .unwrap();
        let full = prove(&v, name, &local);
        assert!(
            report
                .equations
                .iter()
                .all(|e| e.site == report.equations[0].site)
        );
        assert_eq!(report.decompositions, full.decompositions);
        for i in 0..report.equations.len() {
            for j in 0..i {
                assert_ne!(report.decompositions[i], report.decompositions[j]);
            }
        }
        let mut short = LogicBudget::default();
        short
            .charge(MAX_SUBSTITUTION_NODES - report.logic_steps + 1)
            .unwrap();
        assert_eq!(
            provider.verify_provider_sequence(&signed, name, public, &mut short),
            Err(SequenceError::Replay(ExtractionFailure::Budget))
        );
    }
}

#[test]
fn returned_edge_round_trip_is_not_an_extra_link_in_either_sequence() {
    for src in [
        returned_edge(RELOCATE),
        returned_edge(&reread_frame(&shared_take(RELOCATE))),
    ] {
        let v = rehome(&src, REHOME_MATCH).verify("rehome").unwrap();
        assert!(v.is_checked());
        extraction(&v, "take", key(&v));
    }
    let lib = returned_edge(ENCLOSED);
    let s = CompilerSession::new(db(&[("enclosed", &lib)]), Default::default()).unwrap();
    let p = s.verify_provider("enclosed").unwrap();
    let r = s
        .verify_provider_sequence(
            &p,
            "take",
            SequenceSpec::first_internal(Selector::Address),
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(r.equations.len(), 5);
}

#[test]
fn strict_frame_checks_the_same_word_and_address_sequences_after_recursion() {
    for src in [
        reread_frame(RELOCATE),
        reread_frame(&read_predecessor(&shared_take(RELOCATE))),
    ] {
        let v = rehome(&src, REHOME_MATCH).verify("rehome").unwrap();
        assert!(v.is_checked());
        extraction(&v, "take", key(&v));
    }
    let lib = reread_frame(ENCLOSED);
    let session = CompilerSession::new(db(&[("enclosed", &lib)]), Default::default()).unwrap();
    let p = session.verify_provider("enclosed").unwrap();
    let spec = SequenceSpec::first_internal(Selector::Address);
    let r = session
        .verify_provider_sequence(&p, "take", spec, &mut LogicBudget::default())
        .unwrap();
    assert_eq!(r.equations.len(), 5);
}

#[test]
fn demanded_inputs_preserve_both_sequence_policies_with_an_observed_predecessor() {
    let lib = read_predecessor(RELOCATE);
    for src in [
        lib.clone(),
        lib.replace("let a=item.prev;", "let saved=root.next; let a=item.prev;"),
        lib.replace("let a=item.prev;", "")
            .replace("if item.key==key {", "if item.key==key { let a=item.prev;"),
        lib.replace(
            "let next=detach_owner(item,right);",
            "let next=detach_owner(item,right); let original=next.prev;",
        ),
    ] {
        let v = rehome(&src, REHOME_MATCH).verify("rehome").unwrap();
        assert!(v.is_checked());
        extraction(&v, "take", key(&v));
    }
    let lib = read_predecessor(ENCLOSED);
    let s = CompilerSession::new(db(&[("enclosed", &lib)]), Default::default()).unwrap();
    let p = s.verify_provider("enclosed").unwrap();
    let report = s
        .verify_provider_sequence(
            &p,
            "take",
            SequenceSpec::first_internal(Selector::Address),
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(report.equations.len(), 5);
}

#[test]
fn demanded_branches_preserve_first_internal_only_for_the_real_comparison() {
    for lib in [
        early_comparison(RELOCATE),
        early_comparison(&shared_take(RELOCATE)),
    ] {
        let v = rehome(&lib, REHOME_MATCH).verify("rehome").unwrap();
        extraction(&v, "take", key(&v));
        let ordered = lib.replace("item.key==key", "key<=item.key");
        let v = rehome(&ordered, REHOME_MATCH).verify("rehome").unwrap();
        assert_eq!(
            verify(
                &v,
                id(&v, "take"),
                &SequenceSpec::first_internal(key(&v)),
                &mut LogicBudget::default()
            ),
            Err(SequenceError::Unsupported)
        );
    }
    let lib = ENCLOSED
        .replace(
            "let right=item.next;",
            "let hit=target==middle; let right=item.next;",
        )
        .replace("if middle==target {", "if hit {");
    let s = CompilerSession::new(db(&[("enclosed", &lib)]), Default::default()).unwrap();
    let p = s.verify_provider("enclosed").unwrap();
    let report = s
        .verify_provider_sequence(
            &p,
            "take",
            SequenceSpec::first_internal(Selector::Address),
            &mut LogicBudget::default(),
        )
        .unwrap();
    assert_eq!(report.equations.len(), 5);
}

#[test]
fn ordered_word_selection_does_not_prove_first_equal_even_on_a_coincident_hit() {
    for test in ["item.key<key", "item.key>=key"] {
        let lib = RELOCATE.replace("item.key==key", test);
        let v = rehome(&lib, REHOME_MATCH).verify("rehome").unwrap();
        assert_eq!(
            verify(
                &v,
                id(&v, "take"),
                &SequenceSpec::first_internal(key(&v)),
                &mut LogicBudget::default()
            ),
            Err(SequenceError::Unsupported)
        );
    }
}

#[test]
fn consumed_comparison_alone_justifies_the_sequence_even_with_an_ordered_decoy() {
    for (bit, op, actual, unused) in [
        ("by_rank", "==", "rank", "key"),
        ("by_key", "==", "key", "rank"),
        ("by_key", ">=", "key", "rank"),
    ] {
        let lib = two_comparisons(bit, op);
        let s = CompilerSession::new(db(&[("relocate", &lib)]), Default::default()).unwrap();
        let signed = s.verify_provider("relocate").unwrap();
        for field in [actual, unused] {
            let result = s.verify_provider_sequence(
                &signed,
                "take",
                SequenceSpec::first_internal(Selector::Field(field)),
                &mut LogicBudget::default(),
            );
            if field == actual {
                assert_eq!(result.unwrap().equations.len(), 5);
            } else {
                assert!(matches!(result, Err(SequenceError::Selector { .. })));
            }
        }
    }
}

#[test]
fn a_second_read_is_not_a_second_selector_or_a_sequence_guarantee() {
    for (chosen, ignored) in [("key", "rank"), ("rank", "key")] {
        let lib = two_words(chosen);
        let s = CompilerSession::new(db(&[("relocate", &lib)]), Default::default()).unwrap();
        let signed = s.verify_provider("relocate").unwrap();
        let prove = |field| {
            s.verify_provider_sequence(
                &signed,
                "take",
                SequenceSpec::first_internal(Selector::Field(field)),
                &mut LogicBudget::default(),
            )
        };
        assert_eq!(prove(chosen).unwrap().equations.len(), 5);
        assert!(matches!(
            prove(ignored),
            Err(SequenceError::Selector { .. })
        ));
    }
}

#[test]
fn a_different_initialized_word_is_safe_but_not_the_requested_selector() {
    let mut lib = SEARCH.replace("{ key:u64,", "{ key:u64, alternative:u64,");
    for node in ["head", "first", "second", "tail"] {
        lib = lib.replace(
            &format!("{node}.key="),
            &format!("{node}.alternative=7; {node}.key="),
        );
    }
    let v = search(&lib, FOUND_MATCH).verify("found").unwrap();
    let other = lib.replace("item.key==key", "item.alternative==key");
    let changed = search(&other, FOUND_MATCH).verify("found").unwrap();
    let f = id(&changed, "take");
    let memory = changed.validated_unit().unwrap().runtime().memory;
    let fields = memory
        .fields
        .iter()
        .filter(|f| {
            matches!(
                memory.kind(f.ty),
                Some(VirMemoryTypeKind::Integer(VirIntegerType::U64))
            )
        })
        .map(|f| Selector::Field(f.id))
        .collect::<Vec<_>>();
    let [original, alternative] = fields.as_slice() else {
        panic!()
    };
    extraction(&v, "take", *original);
    extraction(&changed, "take", *alternative);
    let Err(SequenceError::Selector { site, actual }) = verify(
        &changed,
        f,
        &SequenceSpec::first_internal(*original),
        &mut Default::default(),
    ) else {
        panic!()
    };
    assert_eq!(actual, *alternative);
    let span = changed
        .validated_unit()
        .unwrap()
        .as_unit()
        .source_map
        .source_span(site)
        .unwrap();
    assert_eq!(
        span.span.start(),
        other.find("item.alternative==key").unwrap() + "item.alternative".len()
    );
}

#[test]
fn false_equations_fail_even_when_the_actual_client_never_selects_that_world() {
    let app = REHOME_MATCH.replace("left,42", "left,0");
    let v = rehome(RELOCATE, &app).verify("rehome").unwrap();
    let take = id(&v, "take");
    let by = key(&v);
    let baseline = v.verification().unwrap().clone();
    let entry = &baseline.functions()[&id(&v, "main")];
    assert!(
        !entry
            .summary()
            .call_uses
            .iter()
            .any(|call| call.symbol.ends_with("insert"))
    );
    for (miss, hit, detached, case) in [
        (
            vec![Root],
            vec![Root, Skipped, Tail],
            Member,
            Case::LastChild,
        ),
        (
            vec![Root, Tail],
            vec![Root, Skipped, Tail],
            Root,
            Case::Here,
        ),
        (
            vec![Root, Tail],
            vec![Root, Skipped, Member, Tail],
            Member,
            Case::Here,
        ),
        (
            vec![Root, Tail],
            vec![Root, Tail, Skipped],
            Member,
            Case::ThereHit,
        ),
        (vec![Root, Tail], vec![Root, Tail], Member, Case::ThereHit),
    ] {
        let spec = SequenceSpec::Extract {
            by,
            miss,
            hit,
            detached,
        };
        let Err(SequenceError::Mismatch { actual, expected }) =
            verify(&v, take, &spec, &mut Default::default())
        else {
            panic!("{spec:?}")
        };
        assert_ne!(actual, expected);
        assert_eq!(actual.branch, Branch::Extract(case));
        let span = v
            .validated_unit()
            .unwrap()
            .as_unit()
            .source_map
            .source_span(actual.site)
            .unwrap();
        assert!(
            RELOCATE[span.span.start()..span.span.end()].contains("return"),
            "{span:?}"
        );
    }
    let append = SequenceSpec::Insert {
        output: vec![Root, Tail, Member],
    };
    let Err(SequenceError::Mismatch { actual, expected }) =
        verify(&v, id(&v, "insert"), &append, &mut Default::default())
    else {
        panic!()
    };
    assert_eq!(actual.branch, Branch::Insert { suffix: true });
    assert_eq!(actual.remaining, [Head, Item, Suffix]);
    assert_eq!(expected.remaining, [Head, Suffix, Item]);
    assert!(v.is_checked());
    assert_eq!(v.verification().unwrap(), &baseline);
}

#[test]
fn the_optional_pass_has_a_separate_bounded_budget_and_never_uses_an_unchecked_body() {
    let v = rehome(RELOCATE, REHOME_MATCH).verify("rehome").unwrap();
    for (name, spec) in [
        ("take", SequenceSpec::first_internal(key(&v))),
        ("insert", SequenceSpec::after_root()),
    ] {
        let proof = prove(&v, name, &spec);
        assert_eq!(
            (proof.logic_steps, proof.block_visits),
            if name == "take" { (1115, 29) } else { (250, 5) }
        );
        let mut budget = LogicBudget::default();
        budget
            .charge(MAX_SUBSTITUTION_NODES - proof.logic_steps + 1)
            .unwrap();
        assert_eq!(
            verify(&v, id(&v, name), &spec, &mut budget),
            Err(SequenceError::Replay(ExtractionFailure::Budget))
        );
        let mut exact = LogicBudget::default();
        exact
            .charge(MAX_SUBSTITUTION_NODES - proof.logic_steps)
            .unwrap();
        assert_eq!(verify(&v, id(&v, name), &spec, &mut exact), Ok(proof));
        assert_eq!(
            verify(&v, id(&v, "create"), &spec, &mut Default::default()),
            Err(SequenceError::Unsupported)
        );
    }
    let broken = rehome(
        &RELOCATE.replace("item.key==key", "item.key!=key"),
        REHOME_MATCH,
    )
    .verify("rehome")
    .unwrap();
    assert!(!broken.is_checked());
    assert_eq!(
        verify(
            &broken,
            id(&v, "take"),
            &SequenceSpec::first_internal(key(&v)),
            &mut Default::default()
        ),
        Err(SequenceError::Unchecked)
    );
}

#[test]
fn insertion_precedes_an_existing_match_and_restores_the_entire_target_suffix() {
    let lib = matching_destination();
    let v = rehome(&lib, REHOME_MATCH).verify("rehome").unwrap();
    use std::collections::BTreeMap;
    let removed = extraction(&v, "take", key(&v));
    let inserted = prove(&v, "insert", &SequenceSpec::after_root());
    let entry = &v.verification().unwrap().functions()[&id(&v, "main")];
    let [left, right, take, insert, miss, old, repeated, rest] =
        entry.summary().call_uses.as_slice()
    else {
        panic!()
    };
    let mut source = owners(left, true);
    let destination = owners(right, true);
    assert_eq!(owners(take, false), source);
    let original = source.clone();
    let moved = source.remove(2);
    let b = &mut LogicBudget::default();
    let deeper = &removed.decompositions[4];
    let bindings = BTreeMap::from([(Head, original[0]), (Next, original[1]), (Item, moved)]);
    let spans = BTreeMap::from([(Prefix, vec![]), (Suffix, original[3..].to_vec())]);
    deeper
        .compare(
            &bindings,
            &spans,
            SequenceExample {
                input: &original,
                separate: None,
                remaining: &source,
                detached: Some(moved),
            },
            b,
        )
        .unwrap();
    assert_eq!(owners(miss, false), source);
    assert_eq!(owners(old, false), source);
    assert_eq!(destination.len(), 4);
    let mut joined = destination.clone();
    joined.insert(1, moved);
    let world = &insert.observation.worlds[0];
    assert_eq!(world.resources.last().unwrap().allocation, moved);
    assert_eq!(owners(repeated, false), joined);
    let after_root = &inserted.decompositions[1];
    let nodes = BTreeMap::from([(Head, destination[0]), (Item, moved)]);
    let tail = BTreeMap::from([(Suffix, destination[1..].to_vec())]);
    let observed = SequenceExample {
        input: &destination,
        separate: Some(moved),
        remaining: &joined,
        detached: None,
    };
    after_root.compare(&nodes, &tail, observed, b).unwrap();
    let mut wrong = joined.clone();
    wrong.swap(1, 3);
    assert!(
        after_root
            .compare(
                &nodes,
                &tail,
                SequenceExample {
                    remaining: &wrong,
                    ..observed
                },
                b
            )
            .is_err()
    );
    for call in [take, repeated] {
        let [w] = call.observation.worlds.as_slice() else {
            panic!()
        };
        let AbstractValue::Pointer(p) = w.results[0] else {
            panic!()
        };
        assert_eq!(p.provenance(), AbstractProvenance::Known(moved));
    }
    assert_eq!(owners(rest, false), destination);
    assert_eq!(run(v.validated_unit().unwrap()), 42);
}

#[test]
fn duplicate_keys_remove_distinct_original_members_in_sequence_order() {
    let src = SEARCH
        .replace("first.key=11", "first.key=42")
        .replace("head.key=0", "head.key=42")
        .replace("tail.key=0", "tail.key=42");
    let app = again(42);
    let issuer = CompilerSession::new(db(&[("search", &src)]), Default::default())
        .unwrap()
        .verify_provider("search")
        .unwrap();
    let caller =
        CompilerSession::modules(db(&[("found", &app)]), Default::default(), "found::main")
            .unwrap();
    let proof = caller.verify_caller("found", &[issuer.root()]).unwrap();
    let full = search(&src, &app);
    let link = full.link_application(&proof, &[], &[&issuer]).unwrap();
    link.replay(&full).unwrap();
    let v = link.preview();
    let model = extraction(v, "take", key(v));
    let entry = &v.verification().unwrap().functions()[&id(v, "main")];
    let [left, right, first, walk, next, rest, other] = entry.summary().call_uses.as_slice() else {
        panic!()
    };
    let here = &model.decompositions[2];
    assert_eq!(here.detached, Some(Item));
    let mut seq = owners(left, true);
    for (call, remaining) in [(first, walk), (next, rest)] {
        use std::collections::BTreeMap;
        let b = &mut LogicBudget::default();
        let single = BTreeMap::from([(Head, seq[0]), (Item, seq[1])]);
        let words = BTreeMap::from([(Suffix, seq[2..].to_vec())]);
        let input = here.input.instantiate(&single, &words, b).unwrap();
        assert_eq!(input.elements(), seq);
        assert_eq!(input.identities(b).unwrap().len(), seq.len());
        // All keys match. A substitution interchanging equal-key objects
        // preserves the set but not the original ordered input.
        let swapped = BTreeMap::from([(Head, seq[1]), (Item, seq[0])]);
        let bad = here.input.instantiate(&swapped, &words, b).unwrap();
        assert_eq!(input.identities(b), bad.identities(b));
        assert_ne!(bad, input);
        let actual = owners(remaining, false);
        let observed = SequenceExample {
            input: &seq,
            separate: None,
            remaining: &actual,
            detached: Some(seq[1]),
        };
        assert_eq!(here.compare(&single, &words, observed, b), Ok(()));
        assert_eq!(
            here.compare(&swapped, &words, observed, b),
            Err(nera::predicate_logic::LogicError::Unproved)
        );
        assert_eq!(
            here.compare(&single, &BTreeMap::from([(Suffix, vec![])]), observed, b),
            Err(nera::predicate_logic::LogicError::MissingWitness)
        );
        let output = here.remaining.instantiate(&single, &words, b).unwrap();
        assert_eq!(output.elements(), owners(remaining, false));
        assert_eq!(owners(call, false), seq);
        let removed = seq.remove(1);
        let [w] = call.observation.worlds.as_slice() else {
            panic!()
        };
        let AbstractValue::Pointer(p) = w.results[0] else {
            panic!()
        };
        assert_eq!(p.provenance(), AbstractProvenance::Known(removed));
        assert_eq!(owners(remaining, false), seq);
    }
    assert_eq!(owners(other, false), owners(right, true));
    assert_eq!(run(link.validated_unit()), 44);
}
