// Hand-authored VIR over real allocation, field writes and cleanup. No source
// extension: replace only unused constants with transport or located requests.
use VirInstruction as I;
use nera::predicate_logic::{LogicType, inductive::*};
use nera::*;

#[derive(Clone, Copy)]
enum Event {
    Fold(usize),
    Open(usize),
    Attach(usize),
    Detach(usize),
}

/// Nodes are allocated in parent-before-child order. A pair identifies the
/// parent and the child field (field 0 stores the non-owning backlink).
pub fn program(width: usize, parents: &[(usize, usize)]) -> VirUnit {
    use Event::*;
    let n = parents.len() + 1;
    let mut children = vec![vec![None; width]; n];
    for (i, &(p, f)) in parents.iter().enumerate() {
        assert!(p <= i && children[p][f - 1].replace(i + 1).is_none());
    }
    let mut src = String::from("struct Cell { up:ptr<Cell>,");
    for j in 1..=width {
        src += &format!(" f{j}:ptr<Cell>,");
    }
    src += " }\nfn main()->u64 {\n    let nil=null<Cell>();\n";
    for i in 0..n {
        src += &format!("    let p{i}=alloc<Cell>(1); let a{i}=&raw mut *p{i};\n");
    }
    let address = |i: Option<usize>| i.map_or_else(|| "nil".to_string(), |i| format!("a{i}"));
    for (i, row) in children.iter().enumerate() {
        let prior = address(i.checked_sub(1).map(|j| parents[j].0));
        src += &format!("    p{i}.up={prior};\n");
        for (j, child) in row.iter().enumerate() {
            src += &format!("    p{i}.f{}={};\n", j + 1, address(*child));
        }
    }
    let mut events = Vec::new();
    for (i, row) in children.iter().enumerate().rev() {
        events.push(Fold(i));
        events.extend(row.iter().flatten().rev().copied().map(Attach));
    }
    // Recover each direct child independently, without disturbing siblings.
    for &i in children[0].iter().flatten() {
        events.extend([Detach(i), Attach(i)]);
    }
    // Retire the original root constructor; recompose the same original
    // children under a new generation before taking the whole group apart.
    events.extend(children[0].iter().flatten().copied().map(Detach));
    events.extend([Open(0), Fold(0)]);
    events.extend(children[0].iter().flatten().copied().map(Attach));
    for (i, row) in children.iter().enumerate() {
        events.extend(row.iter().flatten().copied().map(Detach));
        events.push(Open(i));
    }
    for i in 0..events.len() {
        src += &format!("    let request{i}={};\n", 1000 + i);
    }
    for i in (0..n).rev() {
        src += &format!("    free(p{i});\n");
    }
    src += "    return 42;\n}\n";
    let output = analyze(&SourceFile::from_text("composition.nera", src));
    let mut unit = output
        .vir()
        .unwrap_or_else(|| panic!("{:?}", output.issues()))
        .as_unit()
        .clone();
    let f = &mut unit.runtime.functions[0];
    let block = &mut f.blocks[0];
    let mut owners = Vec::new();
    let mut nil = None;
    let mut access = None;
    let predicate = VirPredicateId::new(0);
    let mut actions = Vec::new();
    for (index, op) in block.instructions.iter_mut().enumerate() {
        match &mut op.instruction {
            I::Constant {
                value: VirConstant::NullPointer(ty),
                result,
            } => {
                nil = Some(result.id);
                access = Some(*ty);
            }
            I::Allocate {
                pointer_result,
                permission_result,
                ..
            } => owners.push(VirPredicateBinding {
                pointer: pointer_result.id,
                permission: permission_result.id,
            }),
            I::Constant {
                value: VirConstant::U64(tag),
                result,
            } if *tag >= 1000 => {
                let location = VirLocation::Instruction {
                    function: f.id,
                    block: block.id,
                    ordinal: index as u64,
                };
                let event = events[*tag as usize - 1000];
                match event {
                    Fold(i) | Open(i) => {
                        let head = owners[i];
                        let nil = nil.unwrap();
                        let prior = if i == 0 {
                            nil
                        } else {
                            owners[parents[i - 1].0].pointer
                        };
                        actions.push(VirPredicateAction {
                            id: actions.len() as u32,
                            predicate,
                            location,
                            origin: unit.source_map.origin_at(location).unwrap().id,
                            kind: VirPredicateActionKind::Compose {
                                open: matches!(event, Open(_)),
                                holder: i as u32,
                                head,
                                arguments: vec![head.pointer, nil, prior],
                                children: children[i].iter().map(|x| x.map(|i| i as u32)).collect(),
                            },
                            witnesses: Default::default(),
                        });
                    }
                    Attach(i) | Detach(i) => {
                        let (p, field) = parents[i - 1];
                        let parent = owners[p].permission;
                        let field = field as u32;
                        op.instruction = if matches!(event, Attach(_)) {
                            I::PermissionAttachAt {
                                parent,
                                field,
                                child: owners[i].permission,
                            }
                        } else {
                            let result = VirValue {
                                id: result.id,
                                ty: VirType::Permission,
                            };
                            owners[i].permission = result.id;
                            I::PermissionDetachAt {
                                parent,
                                field,
                                pointer: owners[i].pointer,
                                result,
                            }
                        };
                    }
                }
            }
            I::ObjectDrop {
                pointer,
                permission,
                ..
            }
            | I::Free {
                pointer,
                permission,
            } => {
                *permission = owners
                    .iter()
                    .find(|b| b.pointer == *pointer)
                    .unwrap()
                    .permission;
            }
            _ => {}
        }
    }
    assert_eq!(actions.len(), 2 * n + 2);
    use InductiveTerm::{Field, Parameter as P};
    let binder = |name: String| InductiveBinder {
        name,
        ty: LogicType::Address(access.unwrap()),
    };
    let mut step = InductiveBranch {
        owns: vec![P(0)],
        initialized: vec![P(0)],
        relations: vec![AddressRelation {
            left: Field { root: 0, field: 0 },
            right: P(2),
            equal: true,
        }],
        ..Default::default()
    };
    for i in 0..width as u32 {
        step.witnesses.push(InductiveWitness {
            binder: binder(format!("link{i}")),
            default: Some(Field {
                root: 0,
                field: i + 1,
            }),
        });
        step.children.push(vec![
            InductiveTerm::Witness {
                branch: BranchId::Step,
                index: i,
            },
            P(1),
            P(0),
        ]);
    }
    let body = InductiveDefinition {
        parameters: ["root", "end", "prior"].map(|s| binder(s.into())).to_vec(),
        guard: AddressRelation {
            left: P(0),
            right: P(1),
            equal: true,
        },
        base: Default::default(),
        step,
    };
    unit.specs.predicates_mut().push(VirPredicate {
        id: predicate,
        name: "Group".into(),
        origin: actions[0].origin,
        binders: vec![],
        body: None,
        representation: Some(PredicateBody::Inductive(Box::new(body))),
    });
    *unit.specs.predicate_actions_mut() = actions;
    unit
}
