use nera::*;

/// Runtime-only VIR experiment (no inductive contracts). The construction
/// prefix varies with n; destroy always has one entry owner and a real back
/// edge. The static verifier must not publish this as a checked destructor.
pub fn runtime_loop(n: usize) -> ValidatedVirUnit {
    use VirInstruction as I;
    let mut src = String::from(
        "struct Node { value:u64,prev:ptr<Node>,next:ptr<Node>, }\nfn main()->u64 {\n",
    );
    src += if n == 0 {
        "let p0=alloc<Node>(1); let end=&raw mut *p0;\n"
    } else {
        "let end=null<Node>();\n"
    };
    for i in 0..n {
        src += &format!("let p{i}=alloc<Node>(1); let a{i}=&raw mut *p{i};\n");
    }
    for i in 0..n {
        let prev = if i == 0 {
            "end".to_owned()
        } else {
            format!("a{}", i - 1)
        };
        let next = if i + 1 == n {
            "end".to_owned()
        } else {
            format!("a{}", i + 1)
        };
        src += &format!("p{i}.value=1; p{i}.prev={prev}; p{i}.next={next};\n");
    }
    src += "return destroy(p0,end); }
        fn destroy(root:Own<Node>,end:ptr<Node>)->u64 {
            let address=&raw mut *root;
            if address==end { free(root); return 42; }
            let saved=root.next;
            if saved!=end { free(root); return 0; } else { free(root); return 42; }
        }";
    let len = src.len();
    let output = analyze(&SourceFile::from_text("runtime-loop.nera", src));
    let mut unit = output.vir().unwrap().as_unit().clone();
    let [main, destroy] = unit.runtime.functions.as_mut_slice() else {
        panic!()
    };
    let block = &mut main.blocks[0];
    let ops = &mut block.instructions;
    let owners = ops
        .iter()
        .filter_map(|op| {
            if let I::Allocate {
                permission_result, ..
            } = op.instruction
            {
                Some(permission_result.id)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(owners.len(), n.max(1));
    // Main transfers every child, so it no longer has locals to drop after
    // the call. Use just the construction prefix and the one-owner ABI call.
    let call = ops
        .iter()
        .position(|op| matches!(op.instruction, I::Call { .. }))
        .unwrap();
    assert!(ops[call + 1..].iter().all(|op| matches!(
        op.instruction,
        I::ObjectDrop { .. } | I::DropOwn { .. } | I::Constant { .. }
    )));
    ops.truncate(call + 1);
    let position = ops
        .iter()
        .position(|op| matches!(op.instruction, I::PermissionMove { .. }))
        .unwrap();
    ops.splice(
        position..position,
        owners.windows(2).rev().map(|p| SpannedVirInstruction {
            instruction: I::PermissionAttach {
                parent: p[0],
                child: p[1],
            },
            source_span: block.source_span,
        }),
    );
    let header = destroy
        .blocks
        .iter_mut()
        .find(|b| {
            b.instructions
                .iter()
                .any(|op| matches!(op.instruction, I::Load { .. }))
        })
        .unwrap();
    let pointer_type = header.parameters[0].ty;
    let end = header
        .instructions
        .iter()
        .find_map(|op| match op.instruction {
            I::PointerCompare {
                predicate: VirIntegerPredicate::NotEqual,
                right,
                ..
            } => Some(right),
            _ => None,
        })
        .unwrap();
    let link = header
        .instructions
        .iter()
        .find_map(|op| {
            if let I::Load { result, .. } = op.instruction {
                Some(result)
            } else {
                None
            }
        })
        .unwrap();
    let VirTerminator::Branch { then_target, .. } = &mut header.terminator.terminator else {
        panic!()
    };
    then_target.arguments.extend([link.id, end]);
    let body_id = then_target.block;
    let body = destroy.blocks.iter_mut().find(|b| b.id == body_id).unwrap();
    let next = VirValue {
        id: VirValueId::new(100),
        ty: pointer_type,
    };
    let stop = VirValue {
        id: VirValueId::new(101),
        ty: pointer_type,
    };
    let token = VirValue {
        id: VirValueId::new(102),
        ty: VirType::Permission,
    };
    body.parameters.extend([next, stop]);
    body.instructions.insert(
        0,
        SpannedVirInstruction {
            instruction: I::PermissionDetach {
                result: token,
                parent: body.parameters[1].id,
                pointer: next.id,
            },
            source_span: body.source_span,
        },
    );
    body.terminator.terminator = VirTerminator::Jump {
        target: VirBlockTarget {
            block: destroy.entry,
            arguments: vec![next.id, token.id, stop.id],
        },
    };
    unit.rebuild_source_map_from_runtime("runtime-loop.nera", len);
    unit.into_validated().unwrap()
}

/// Reserve instruction locations in a real checked source program. No spec
/// action, call, load, assertion, drop or free is removed. Only the unused
/// constants are replaced and later uses of the transported owners rebound.
pub fn attached() -> ValidatedVirUnit {
    use VirInstruction as I;
    let source = include_str!("../../spec/cases/verify/intrusive-drain.nera")
        .replacen(
            "fold Segment(end,end,c,c);",
            "let ab=first.next; let bc=middle.next; fold Segment(end,end,c,c);",
            1,
        )
        .replace(
            "let needle=12;",
            "let pack_bc=901; let pack_ab=902; let needle=12;",
        )
        .replace(
            "unfold Segment(first,end,end,c);",
            "let take_b=903; unfold Segment(first,end,end,c);",
        )
        .replace(
            "unfold Segment(rest,end,a,c);",
            "let take_c=904; unfold Segment(rest,end,a,c);",
        );
    let output = analyze(&SourceFile::from_text("attached.nera", source));
    let mut unit = output.vir().unwrap().as_unit().clone();
    let ops = &mut unit.runtime.functions[0].blocks[0].instructions;
    let mut owners = vec![];
    let mut links = vec![];
    let mut calls = 0;
    let mut previous = None;
    let mut moved = std::collections::BTreeMap::new();
    for op in ops {
        match &mut op.instruction {
            I::Allocate {
                permission_result, ..
            } => owners.push(permission_result.id),
            I::Load { result, .. } if calls == 0 => links.push(result.id),
            I::Constant {
                value: VirConstant::U64(tag @ (901 | 902)),
                ..
            } => {
                let i = usize::from(*tag == 901);
                op.instruction = I::PermissionAttach {
                    parent: owners[i],
                    child: owners[i + 1],
                };
            }
            I::Constant {
                value: VirConstant::U64(tag @ (903 | 904)),
                result,
            } => {
                let i = usize::from(*tag == 904);
                let result = VirValue {
                    id: result.id,
                    ty: VirType::Permission,
                };
                moved.insert(owners[i + 1], result.id);
                op.instruction = I::PermissionDetach {
                    result,
                    parent: previous.unwrap(),
                    pointer: links[i],
                };
            }
            I::PermissionMove { source, .. } => {
                if let Some(new) = moved.remove(source) {
                    *source = new;
                }
            }
            I::Call {
                arguments, results, ..
            } => {
                if calls > 0 {
                    arguments[0] = links[calls - 1];
                }
                previous = Some(results[1].id);
                calls += 1;
            }
            _ => {}
        }
    }
    assert_eq!((calls, links.len(), owners.len()), (3, 2, 3));
    assert!(moved.is_empty());
    unit.into_validated().unwrap()
}
