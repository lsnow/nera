use super::*;

#[test]
fn membership_requires_the_real_binding_place_and_revision_even_after_a_round_trip() {
    let ex = Example::new(FLAT);
    let good = ex.changes();
    let at = good[2].before;
    let left = ex.id(3);
    let raw = ex
        .instructions()
        .find_map(|op| match op {
            I::RawAddress { base, result, .. } if *base == ex.owners[3].pointer => Some(result.id),
            _ => None,
        })
        .unwrap();
    let reject = |expected, edit: fn(&mut Vec<Change>, &Example, VirValueId)| {
        let mut bad = good.clone();
        edit(&mut bad, &ex, raw);
        assert_eq!(ex.check(&bad), Err(expected));
    };
    reject(E::Binding(at, Id::vir_allocation_site(raw)), |p, _, r| {
        p[2].owners[1].binding.pointer = r
    });
    reject(E::Binding(at, left), |p, s, _| {
        p[2].owners[1].binding.permission = s.owners[1].permission
    });
    reject(E::Duplicate(at, left), |p, s, _| {
        p[2].owners.push(s.claim(3, 1))
    });
    reject(E::Source(at, ex.id(1)), |p, _, _| p[2].from = Loose);
    reject(E::InvalidChange(at), |p, _, _| p[2].owners.clear());
    reject(E::InvalidChange(at), |p, _, _| p[2].to = A);
    reject(E::Site(good[1].before), |p, _, _| p.swap(1, 2));
    reject(E::NotIndependent(ex.drop_site(3), left), |p, _, _| {
        p.remove(5);
    });
    reject(E::Stale(at, ex.id(2)), |p, _, _| {
        p[4].owners[0].revision = 0
    });
    reject(E::Stale(at, left), |p, _, _| {
        let replay = p[2].clone();
        let mut back = replay.clone();
        back.from = B;
        back.to = A;
        for x in &mut back.owners {
            x.revision = 2;
        }
        let mut old = replay;
        old.owners[0].revision = 3;
        p.splice(3..3, [back, old]);
    });
    let mut early = good.clone();
    early[0].before = ex.first(|op| matches!(op, I::Initialize { .. }));
    assert!(matches!(
        ex.check(&early),
        Err(E::Owner(
            _,
            _,
            nera::verifier::PredicateError::UnprovedRepresentation
        ))
    ));
    let mut late = good.clone();
    late.push(Change {
        before: *ex.sites.last().unwrap(),
        from: Loose,
        to: A,
        owners: vec![ex.claim(3, 3)],
    });
    assert_eq!(
        ex.check(&late),
        Err(E::Binding(*ex.sites.last().unwrap(), left))
    );
    let mut altered = ex.plan.clone();
    let end = altered.steps.pop().unwrap();
    assert_eq!(
        check(&ex.v, ex.f, &altered, &good, &mut LogicBudget::default()),
        Err(E::Replay(ReplayError::Missing(end.site)))
    );
    assert!(ex.v.is_checked());
    ex.check(&good).unwrap();
}

#[test]
fn a_token_rename_is_not_an_extraction_and_an_empty_set_keeps_its_type() {
    let ex = Example::new(
        "struct Ticket { n:u64, } struct Node { n:u64, }
        fn main()->u64 {
            let a=alloc<Ticket>(1); let b=alloc<Node>(1);
            a.n=10; b.n=32;
            let other=a;
            let value=other.n+b.n;
            free(other); free(b); return value;
        }",
    );
    let at = ex.first(|op| matches!(op, I::PermissionMove { .. }));
    let next = ex.first(|op| matches!(op, I::Load { .. }));
    let free = ex.first(|op| matches!(op, I::Free { .. }));
    let token = ex
        .instructions()
        .find_map(|op| {
            if let I::PermissionMove { result, .. } = op {
                Some(result.id)
            } else {
                None
            }
        })
        .unwrap();
    let put = Change {
        before: at,
        from: Loose,
        to: A,
        owners: vec![ex.claim(0, 0)],
    };
    let mut pop = Change {
        before: next,
        from: A,
        to: Loose,
        owners: vec![ex.claim(0, 1)],
    };
    assert_eq!(
        ex.check(&[put.clone(), pop.clone()]),
        Err(E::Binding(next, ex.id(0)))
    );
    pop.owners[0].binding.permission = token;
    let mut other = Change {
        before: next,
        from: Loose,
        to: A,
        owners: vec![ex.claim(1, 0)],
    };
    assert_eq!(
        ex.check(&[put.clone(), pop.clone(), other.clone()]),
        Err(E::Element(next, ex.id(1)))
    );
    other.to = B;
    let take = Change {
        before: free,
        from: B,
        to: Loose,
        owners: vec![ex.claim(1, 1)],
    };
    let r = ex.check(&[put.clone(), pop, other, take]).unwrap();
    assert!(r.events.contains(&(
        at,
        Event::Rebound {
            id: ex.id(0),
            binding: PredicateBinding {
                pointer: ex.owners[0].pointer,
                permission: token
            }
        }
    )));
    assert_eq!(ex.check(&[put]), Err(E::NotIndependent(free, ex.id(0))));
    assert_eq!(ex.run(), [0, 1]);
}

#[test]
fn a_valid_return_to_the_caller_is_not_a_local_release() {
    let v = verify_source(
        &SourceFile::from_text(
            "factory.nera",
            "struct Item { data:u64, }
        fn main()->u64 { let item=make(); let n=item.data; free(item); return n; }
        fn make()->Own<Item> { let x=alloc<Item>(1); x.data=42; return x; }",
        ),
        Default::default(),
    );
    assert!(v.is_checked(), "{:?}", v.diagnostics());
    let f = v
        .validated_unit()
        .unwrap()
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == "make")
        .unwrap();
    let plan = propose(&v, f.id, &mut LogicBudget::default()).unwrap();
    let id = f.blocks[0]
        .instructions
        .iter()
        .find_map(|op| match op.instruction {
            I::Allocate { pointer_result, .. } => Some(Id::vir_allocation_site(pointer_result.id)),
            _ => None,
        })
        .unwrap();
    assert_eq!(
        check(&v, f.id, &plan, &[], &mut LogicBudget::default()),
        Err(E::Outstanding(id))
    );
    assert_eq!(
        interpret(v.validated_unit().unwrap().resolve().unwrap().runtime())
            .unwrap()
            .values(),
        [VirRuntimeValue::U64(42)]
    );
}

#[test]
fn rewiring_and_physical_cleanup_order_do_not_define_the_partition() {
    // Swap the independent writes and reverse the order of leaf deletion.
    let text = FLAT
        .replace("head.left=b; head.right=a;", "head.right=a; head.left=b;")
        .replace(
            "free(left);\n    free(right);",
            "free(right);\n    free(left);",
        );
    let other = Example::new(&text);
    let mut changes = other.changes();
    changes.swap(5, 6);
    let report = other.check(&changes).unwrap();
    assert_eq!(other.run(), [2, 3, 1, 0]);
    let writes = report
        .events
        .iter()
        .filter_map(|(_, e)| match e {
            Event::Link {
                place: A,
                previous: Some(_),
                offset,
                ..
            } => Some(*offset),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(writes, [16, 8]);
    let mut bad = changes.clone();
    bad[5].owners[0] = other.claim(3, 2);
    assert_eq!(
        other.check(&bad),
        Err(E::Source(changes[5].before, other.id(3)))
    );
    // A raw topology with permanent sharing is not a second owner. This
    // separate example makes no tree assertion and keeps both target links.
    let shared = Example::new(
        "struct Entry { next:ptr<Entry>, } fn main()->u64 {
        let a=alloc<Entry>(1); let b=alloc<Entry>(1); let c=alloc<Entry>(1);
        let x=&raw mut *a; let z=&raw mut *c;
        a.next=z; b.next=z; c.next=x;
        assert a.next==z; assert b.next==z; assert c.next==x;
        free(c); free(a); free(b); return 42;
    }",
    );
    let read = shared.first(|op| matches!(op, I::Load { .. }));
    let mut changes = vec![Change {
        before: read,
        from: Loose,
        to: A,
        owners: (0..3).map(|i| shared.claim(i, 0)).collect(),
    }];
    for i in [2, 0, 1] {
        changes.push(Change {
            before: shared.drop_site(i),
            from: A,
            to: Loose,
            owners: vec![shared.claim(i, 1)],
        });
    }
    let r = shared.check(&changes).unwrap();
    let incoming=r.events.iter().filter(|(_,e)|matches!(e,Event::Link{current:Address::Location(id,0),..} if *id==shared.id(2))).count();
    assert_eq!(incoming, 2);
    assert_eq!(shared.run(), [2, 0, 1]);
    // Keep exactly the same accepted 9.R.4 program. Strong edges add a
    // different obligation at the first drop, not a retroactive safety error.
    use nera::verifier::owner_sets::graph as strong;
    assert!(
        matches!(strong::check(&shared.v,shared.f,&shared.plan,&[],&mut LogicBudget::default()),
        Err(strong::Failure::Incoming{site,target,edge}) if site==shared.drop_site(2) && target==shared.id(2)
            && [shared.id(0),shared.id(1)].contains(&edge.source) && edge.field==VirFieldId::new(0))
    );
    assert!(shared.v.is_checked());
    let mut twice = changes.clone();
    twice.insert(2, changes[1].clone());
    assert_eq!(
        shared.check(&twice),
        Err(E::Stale(changes[1].before, shared.id(2)))
    );
}
