use super::*;
use crate::{
    SourceFile,
    session::CompilerSession,
    source::{SourceDatabase, SourceInput},
};

fn transport(
    before: &ResourceState,
    after: &ResourceState,
    frame: &PredicateLedger,
    pairs: &[(VirValueId, VirValueId)],
) -> Option<()> {
    check_bindings(
        before,
        after,
        frame,
        &Coordinates::new(pairs.iter().copied()),
    )
}

// Right is a two-node list. Its root token is consumed, its successor is
// attached and its Base has no token. None belongs to the result of take.
fn with_frame(
    spare: bool,
    mut check: impl FnMut(&ResourceState, &VirBasicBlock, &VirBasicBlock, VirFunctionId),
) {
    let library = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/modules/intrusive/relocate.nera"
    ));
    let client = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/spec/cases/modules/intrusive/rehome.nera"
    ));
    let client = if spare {
        client
            .replace(
                "let right=empty();",
                "let right=empty(); let spare=empty();",
            )
            .replace(
                "let entire=",
                "let paid=destroy(spare,null<List>(),null<List>()); let entire=",
            )
            .replace(
                "match take(rest,42)",
                "let paid=destroy(spare,null<List>(),null<List>()); match take(rest,42)",
            )
    } else {
        client.to_owned()
    };
    for key in [42, 43] {
        let source = client.replace("take(left,42)", &format!("take(left,{key})"));
        let files = [("relocate", library), ("rehome", &source)]
            .map(|(n, s)| SourceInput::new(n, SourceFile::from_text(format!("{n}.nera"), s)));
        let session = CompilerSession::modules(
            SourceDatabase::new(files.into()).unwrap(),
            Default::default(),
            "rehome::main",
        )
        .unwrap();
        let v = session.verify("rehome").unwrap();
        assert!(v.is_checked());
        let unit = v.validated_unit().unwrap().resolve().unwrap();
        let rt = unit.runtime();
        let main = rt.functions.iter().find(|f| f.id == rt.entry).unwrap();
        let cfg = v.verification().unwrap().functions()[&rt.entry].cfg();
        let b = main.blocks.iter().find(|b| b.id == main.entry).unwrap();
        let block = cfg.block(b.id).unwrap();
        let before = block.exit_state().unwrap();
        let T::Branch {
            condition,
            then_target,
            else_target,
        } = &b.terminator.terminator
        else {
            panic!()
        };
        let yes = before.value(*condition) == Some(&AbstractValue::Bool(AbstractBool::True));
        let target = if yes { then_target } else { else_target };
        let dest = main.blocks.iter().find(|d| d.id == target.block).unwrap();
        let n = 1 + usize::from(spare);
        assert_eq!(before.predicates.inductive.len(), n);
        assert_eq!(before.predicates.sealed_inductive.len(), 2 * n);
        check(before, b, dest, main.id);
    }
}

#[test]
fn framed_edges_preserve_two_identical_factory_results_by_holder() {
    with_frame(true, |state, _, _, _| {
        let frame = &state.predicates;
        let mut pairs = Vec::new();
        for (index, node) in frame.inductive.values().enumerate() {
            let b = node.construction.step().unwrap().binding.unwrap();
            let dest = 8000 + 2 * index as u32;
            pairs.push((b.permission, VirValueId::new(dest)));
            pairs.push((b.pointer, VirValueId::new(dest + 1)));
        }
        pairs.reverse();
        let mut post = state.project_cfg_case(&pairs).unwrap();
        assert!(transport(state, &post, frame, &pairs).is_some());
        let mut swapped = pairs.clone();
        swapped[0].1 = pairs[2].1;
        swapped[2].1 = pairs[0].1;
        assert!(transport(state, &post, frame, &swapped).is_none());
        let mut roots = post.predicates.inductive.values_mut();
        std::mem::swap(roots.next().unwrap(), roots.next().unwrap());
        assert!(transport(state, &post, frame, &pairs).is_none());
    });
}

#[test]
fn framed_edges_keep_the_exact_closed_root_and_all_hidden_records() {
    with_frame(false, |before, b, dest, function| {
        let T::Branch {
            condition,
            then_target,
            else_target,
        } = &b.terminator.terminator
        else {
            panic!()
        };
        let yes = then_target.block == dest.id;
        let target = if yes { then_target } else { else_target };
        let args: Vec<_> = target
            .arguments
            .iter()
            .copied()
            .zip(dest.parameters.iter().map(|p| p.id))
            .collect();
        let check = |pre: &ResourceState, post: &mut ResourceState| {
            pre.forward_result_edge(
                post,
                VirLocation::Terminator {
                    function,
                    block: b.id,
                },
                Some((*condition, yes)),
                target,
                dest,
                &args,
            )
        };
        let projected = before.project_cfg_case(&args).unwrap();
        assert!(check(before, &mut projected.clone()).is_some());
        for source in [false, true] {
            for fault in 0..9 {
                let mut pre = before.clone();
                let mut post = projected.clone();
                let damaged = if source { &mut pre } else { &mut post };
                let ledger = &mut damaged.predicates;
                let (&holder, root) = ledger.inductive.first_key_value().unwrap();
                let step = root.construction.step().unwrap();
                let tail = step.tail;
                let binding = step.binding.unwrap();
                let base = ledger.sealed_inductive[&tail]
                    .construction
                    .step()
                    .unwrap()
                    .tail;
                match fault {
                    0 => {
                        ledger
                            .inductive
                            .get_mut(&holder)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .binding = None
                    }
                    1 => ledger.inductive.get_mut(&holder).unwrap().stale = true,
                    2 => ledger.inductive.get_mut(&holder).unwrap().id = tail,
                    3 => {
                        ledger
                            .sealed_inductive
                            .get_mut(&tail)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .binding = Some(binding)
                    }
                    4 => {
                        ledger
                            .sealed_inductive
                            .get_mut(&tail)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .attached_to = None
                    }
                    5 => {
                        ledger.sealed_inductive.remove(&base);
                    }
                    6 => ledger
                        .sealed_inductive
                        .get_mut(&base)
                        .unwrap()
                        .arguments
                        .clear(),
                    7 => {
                        let node = ledger.inductive.remove(&holder).unwrap();
                        ledger.inductive.insert(PredicateHolder(98000), node);
                    }
                    _ => {
                        ledger
                            .inductive
                            .get_mut(&holder)
                            .unwrap()
                            .construction
                            .step_mut()
                            .unwrap()
                            .returned_root = Some(binding.pointer)
                    }
                }
                let snapshot = post.clone();
                assert!(check(&pre, &mut post).is_none(), "{source} {fault}");
                assert_eq!(post, snapshot);
            }
        }
    });
}

#[test]
fn framed_edges_distinguish_reserved_coordinates_from_identical_spent_history() {
    with_frame(false, |s, _, _, _| {
        let (&holder, root) = s.predicates.inductive.first_key_value().unwrap();
        let head = root.construction.step().unwrap();
        let binding = head.binding.unwrap();
        let child = s.predicates.sealed_inductive[&head.tail]
            .construction
            .step()
            .unwrap();
        for permission in [head.permission, child.permission] {
            let mut source = s.clone();
            let history = VirValueId::new(9000);
            source
                .define_value(history, AbstractValue::Permission(permission))
                .unwrap();
            let pairs = [
                (binding.permission, VirValueId::new(9100)),
                (binding.pointer, VirValueId::new(9200)),
            ];
            let post = source.project_cfg_case(&pairs).unwrap();
            assert!(transport(&source, &post, &s.predicates, &pairs).is_none());
            let AbstractValue::Permission(p) = source.value_mut(history).unwrap() else {
                panic!()
            };
            p.mark_consumed();
            assert!(transport(&source, &post, &s.predicates, &pairs).is_some());
            let mut alias = pairs;
            alias[0].0 = history;
            assert!(transport(&source, &post, &s.predicates, &alias).is_none());
            let mut duplicate = pairs.to_vec();
            duplicate.push((binding.pointer, VirValueId::new(9300)));
            assert!(transport(&source, &post, &s.predicates, &duplicate).is_none());
            let mut wrong = post.clone();
            let mut reservation = wrong.predicates.inductive[&holder]
                .construction
                .step()
                .unwrap()
                .binding
                .unwrap();
            wrong
                .define_value(history, *wrong.value(reservation.permission).unwrap())
                .unwrap();
            reservation.permission = history;
            wrong
                .predicates
                .inductive
                .get_mut(&holder)
                .unwrap()
                .construction
                .step_mut()
                .unwrap()
                .binding = Some(reservation);
            assert!(transport(&source, &wrong, &s.predicates, &pairs).is_none());
        }
    });
}
