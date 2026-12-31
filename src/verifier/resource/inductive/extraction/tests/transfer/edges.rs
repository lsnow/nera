use super::*;
use crate::{VirBasicBlock, VirBlockTarget};

struct Edge<'a> {
    site: VirLocation,
    branch: Option<(VirValueId, bool)>,
    target: &'a VirBlockTarget,
    destination: &'a VirBasicBlock,
    before: &'a ResourceState,
    after: &'a ResourceState,
}

impl Edge<'_> {
    fn renames(&self) -> Vec<(VirValueId, VirValueId)> {
        self.target
            .arguments
            .iter()
            .copied()
            .zip(self.destination.parameters.iter().map(|p| p.id))
            .collect()
    }

    fn check(&self, post: &mut ResourceState) -> bool {
        self.before
            .forward_result_edge(
                post,
                self.site,
                self.branch,
                self.target,
                self.destination,
                &self.renames(),
            )
            .is_some()
    }
}

// Use actual reachable successors. In the straight-line hit fixture an
// empty forwarding block lies between the discriminator and the detach.
fn visit(mut check: impl FnMut(&Edge<'_>)) {
    let mut counts = [0; 3];
    for hit in [false, true] {
        let src = fixtures::at(5, hit.then_some(2));
        let output = crate::analyze(&crate::SourceFile::from_text("edges.nera", &src));
        let unit = output.vir().unwrap().resolve().unwrap();
        let (_, site, _, report) = input(&unit);
        assert!(report.is_memory_checked_core0());
        let cfg = report.functions()[&site.function()].cfg();
        let f = &unit.runtime().functions[0];
        for b in &f.blocks {
            let before = cfg.block(b.id).unwrap().exit_state().unwrap();
            if before.pending_result().is_none() {
                continue;
            }
            let (branch, target) = match &b.terminator.terminator {
                T::Branch {
                    condition,
                    then_target,
                    else_target,
                } => {
                    counts[usize::from(hit)] += 1;
                    (
                        Some((*condition, !hit)),
                        if hit { else_target } else { then_target },
                    )
                }
                T::Jump { target } => {
                    assert!(hit && b.instructions.is_empty());
                    counts[2] += 1;
                    (None, target)
                }
                _ => panic!(),
            };
            let destination = f
                .blocks
                .iter()
                .find(|block| block.id == target.block)
                .unwrap();
            let after = cfg.block(target.block).unwrap().entry_state().unwrap();
            let edge = Edge {
                site: VirLocation::Terminator {
                    function: f.id,
                    block: b.id,
                },
                branch,
                target,
                destination,
                before,
                after,
            };
            check(&edge);
        }
    }
    assert_eq!(counts, [1, 1, 1]);
}

#[test]
fn suspended_edges_require_each_jump_once_even_without_instructions() {
    visit(|edge| {
        let mut projected = edge.before.project_cfg_case(&edge.renames()).unwrap();
        assert_eq!(
            projected.predicates.extraction,
            edge.before.predicates.extraction
        );
        assert_ne!(
            projected.predicates.extraction,
            edge.after.predicates.extraction
        );
        let mut skipped = edge.after.clone();
        skipped.predicates.extraction = projected.predicates.extraction.clone();
        if let Some(first) = edge.destination.instructions.first() {
            let site = VirLocation::Instruction {
                function: edge.site.function(),
                block: edge.destination.id,
                ordinal: 0,
            };
            assert!(skipped.unpack_result(site, &first.instruction).is_none());
            assert!(edge.after.unpack_result(site, &first.instruction).is_some());
        } else {
            let T::Jump { target } = &edge.destination.terminator.terminator else {
                panic!()
            };
            assert_ne!(target.block, edge.destination.id);
        }
        assert!(edge.check(&mut projected));
        assert_eq!(
            projected.predicates.extraction,
            edge.after.predicates.extraction
        );
        let snapshot = projected.clone();
        assert!(!edge.check(&mut projected));
        assert_eq!(projected, snapshot);
    });
}

#[test]
fn suspended_edges_bind_exact_terminators_and_arguments_even_for_equal_values() {
    visit(|edge| {
        let pairs = edge.renames();
        let projected = edge.before.project_cfg_case(&pairs).unwrap();
        for change in 0..6 {
            let mut bad = projected.clone();
            let mut site = edge.site;
            let mut branch = edge.branch;
            let mut target = edge.target.clone();
            let mut destination = edge.destination.clone();
            let mut args = pairs.clone();
            match change {
                0 => {
                    site = VirLocation::Terminator {
                        function: site.function(),
                        block: edge.destination.id,
                    }
                }
                1 => branch = Some(branch.map_or((VirValueId::new(1000), true), |(c, v)| (c, !v))),
                2 => {
                    target.block = VirBlockId::new(900);
                    destination.id = target.block;
                }
                3 => destination.parameters[0].id = VirValueId::new(1000),
                4 => {
                    args.reverse();
                }
                _ => {
                    target.arguments.swap(0, 1);
                }
            }
            assert!(
                edge.before
                    .forward_result_edge(&mut bad, site, branch, &target, &destination, &args)
                    .is_none()
            );
            assert_eq!(bad, projected);
        }
        // The saved root or the returned pointer may have an equal alias.
        // Neither the address nor identical projected values certify the edge.
        let mut source = edge.before.clone();
        let i = pairs
            .iter()
            .position(|(id, _)| matches!(source.value(*id), Some(AbstractValue::Pointer(_))))
            .unwrap();
        let alias = VirValueId::new(1000);
        source
            .define_value(alias, *source.value(pairs[i].0).unwrap())
            .unwrap();
        let mut target = edge.target.clone();
        target.arguments[i] = alias;
        let mut args = pairs;
        args[i].0 = alias;
        let mut post = source.project_cfg_case(&args).unwrap();
        assert_eq!(post.values(), projected.values());
        let snapshot = post.clone();
        assert!(
            source
                .forward_result_edge(
                    &mut post,
                    edge.site,
                    edge.branch,
                    &target,
                    edge.destination,
                    &args
                )
                .is_none()
        );
        assert_eq!(post, snapshot);
    });
}

#[test]
fn suspended_edges_recheck_actual_owner_and_frame_before_committing() {
    visit(|edge| {
        let args = edge.renames();
        let (source,dest)=args.iter().copied().find(|(id,_)|matches!(edge.before.value(*id),Some(AbstractValue::Permission(p)) if p.availability()==PermissionAvailability::Available)).unwrap();
        let extra = VirValueId::new(1000);
        for damage in 0..8 {
            let mut pre = edge.before.clone();
            let mut post = pre.project_cfg_case(&args).unwrap();
            let token = *pre.value(source).unwrap();
            match damage {
                0 => {
                    let AbstractValue::Permission(q) = pre.value_mut(source).unwrap() else {
                        panic!()
                    };
                    q.mark_consumed();
                }
                1 => {
                    let AbstractValue::Permission(q) = post.value_mut(dest).unwrap() else {
                        panic!()
                    };
                    q.mark_consumed();
                }
                2 => {
                    pre.define_value(extra, token).unwrap();
                }
                3 => {
                    post.define_value(extra, token).unwrap();
                }
                4 => post.next_predicate_scope += 1,
                5 => post.predicates.extraction = None,
                6 => {
                    let Some(Obligation::Pending(_, n)) = &mut pre.predicates.extraction else {
                        panic!()
                    };
                    *n -= 1;
                }
                _ => {
                    let Some(Obligation::Pending(_, n)) = &mut post.predicates.extraction else {
                        panic!()
                    };
                    *n += 1;
                }
            }
            let snapshot = post.clone();
            assert!(
                pre.forward_result_edge(
                    &mut post,
                    edge.site,
                    edge.branch,
                    edge.target,
                    edge.destination,
                    &args
                )
                .is_none()
            );
            assert_eq!(post, snapshot);
        }
    });
}
