use super::*;
use nera::verifier::owner_sets::access::{Failure as F, Member, Mode, Request, check as verify};

fn uses(ex: &Example) -> Vec<Request> {
    let sites = ex
        .instructions()
        .enumerate()
        .filter_map(|(i, op)| matches!(op, I::Store { .. } | I::Load { .. }).then_some(ex.sites[i]))
        .collect::<Vec<_>>();
    let [w1, w2, r1, r2, r3, r4] = sites[..] else {
        panic!()
    };
    let cell = |site, mode, set, index, version, start| Request {
        site,
        mode,
        member: Member {
            set,
            claim: ex.claim(index, version),
        },
        range: ByteRange::from_start_and_length(start, 8).unwrap(),
        via: None,
    };
    let mut left = cell(r3, Mode::Read, 42, 3, 2, 0);
    left.via = Some(load(ex, r2));
    vec![
        cell(w1, Mode::Write, 7, 1, 1, 8),
        cell(w2, Mode::Write, 7, 1, 1, 16),
        cell(r1, Mode::Read, 42, 1, 2, 8),
        cell(r2, Mode::Read, 42, 1, 2, 16),
        left,
        cell(r4, Mode::Read, 7, 2, 3, 0),
    ]
}
fn load(ex: &Example, site: VirLocation) -> VirValueId {
    let (I::Load { result, .. }, _) = ex
        .instructions()
        .zip(&ex.sites)
        .find(|(_, at)| **at == site)
        .unwrap()
    else {
        panic!()
    };
    result.id
}
fn audit(ex: &Example, changes: &[Change], requests: &[Request]) -> Result<Report, E> {
    verify(
        &ex.v,
        ex.f,
        &ex.plan,
        changes,
        requests,
        &mut LogicBudget::default(),
    )
}

#[test]
fn restoring_a_link_or_returning_either_endpoint_does_not_restore_a_saved_read() {
    let ex = Example::new(FLAT);
    let uses = uses(&ex);
    let site = uses[4].site;
    for (index, destination) in [(1, A), (3, A), (1, Loose), (3, Loose)] {
        let mut changes = ex.changes();
        let leave = Change {
            before: site,
            from: B,
            to: destination,
            owners: vec![ex.claim(index, 2)],
        };
        let back = Change {
            before: site,
            from: destination,
            to: B,
            owners: vec![ex.claim(index, 3)],
        };
        let drop = if index == 1 { 7 } else { 5 };
        changes[drop].owners[0].revision = 4;
        changes.splice(5..5, [leave, back]);
        let mut fresh = uses.clone();
        if index == 3 {
            fresh[4].member.claim.revision = 4;
        }
        assert_eq!(audit(&ex, &changes, &fresh), Err(E::Access(site, F::Link)));
        fresh[4].via = None;
        audit(&ex, &changes, &fresh).unwrap();
    }
    for (write, start, valid) in [("head.right=a;", 16, false), ("head.left=b;", 8, true)] {
        let text = FLAT.replace(
            "assert left.parent==h;",
            &format!("{write} assert left.parent==h;"),
        );
        let changed = Example::new(&text);
        let mut requests = uses.clone();
        let writes = changed
            .instructions()
            .enumerate()
            .filter_map(|(i, op)| {
                matches!(op, I::Store { .. } | I::Load { .. }).then_some(changed.sites[i])
            })
            .collect::<Vec<_>>();
        requests.insert(
            4,
            Request {
                mode: Mode::Write,
                range: ByteRange::from_start_and_length(start, 8).unwrap(),
                ..uses[3]
            },
        );
        assert_eq!(requests.len(), writes.len());
        for (req, at) in requests.iter_mut().zip(writes) {
            req.site = at;
        }
        requests[5].via = Some(load(&changed, requests[3].site));
        let result = audit(&changed, &changed.changes(), &requests);
        if valid {
            result.unwrap();
        } else {
            assert_eq!(result, Err(E::Access(requests[5].site, F::Link)));
        }
    }
}

#[test]
fn a_move_preserves_the_member_but_not_the_old_access_token() {
    let ex = Example::new(
        "struct Item { n:u64, } fn main()->u64 {
        let a=alloc<Item>(1); a.n=42; let other=a;
        let answer=other.n; free(other); return answer;
    }",
    );
    let at = ex.first(|op| matches!(op, I::PermissionMove { .. }));
    let site = ex.first(|op| matches!(op, I::Load { .. }));
    let free = ex.first(|op| matches!(op, I::Free { .. }));
    let mut moved = ex.claim(0, 1);
    moved.binding.permission = ex
        .instructions()
        .find_map(|op| match op {
            I::PermissionMove { result, .. } => Some(result.id),
            _ => None,
        })
        .unwrap();
    let changes = [
        Change {
            before: at,
            from: Loose,
            to: A,
            owners: vec![ex.claim(0, 0)],
        },
        Change {
            before: free,
            from: A,
            to: Loose,
            owners: vec![moved],
        },
    ];
    let mut request = Request {
        site,
        mode: Mode::Read,
        range: ByteRange::new(0, 8).unwrap(),
        member: Member {
            set: 7,
            claim: ex.claim(0, 1),
        },
        via: None,
    };
    assert_eq!(
        audit(&ex, &changes, &[request]),
        Err(E::Access(site, F::Binding))
    );
    request.member.claim = moved;
    audit(&ex, &changes, &[request]).unwrap();
    assert_eq!(ex.run(), [0]);
}

#[test]
fn reads_and_writes_require_the_current_member_and_its_own_exact_access() {
    let ex = Example::new(FLAT);
    let changes = ex.changes();
    let requests = uses(&ex);
    let r = audit(&ex, &changes, &requests).unwrap();
    eprintln!("local membership {} steps", r.logic_steps);
    assert_eq!(r.events, ex.check(&changes).unwrap().events);
    assert_eq!(ex.run(), [3, 2, 1, 0]);
    let mut short = LogicBudget::default();
    short
        .charge(MAX_SUBSTITUTION_NODES - r.logic_steps + 1)
        .unwrap();
    assert_eq!(
        verify(&ex.v, ex.f, &ex.plan, &changes, &requests, &mut short),
        Err(E::Budget)
    );
    let mut exact = LogicBudget::default();
    exact
        .charge(MAX_SUBSTITUTION_NODES - r.logic_steps)
        .unwrap();
    assert_eq!(
        verify(&ex.v, ex.f, &ex.plan, &changes, &requests, &mut exact),
        Ok(r)
    );
    let reject = |index: usize, failure, edit: fn(&mut Request)| {
        let mut bad = requests.clone();
        edit(&mut bad[index]);
        assert_eq!(
            audit(&ex, &changes, &bad),
            Err(E::Access(requests[index].site, failure))
        );
    };
    reject(0, F::Mode, |r| r.mode = Mode::Read);
    reject(1, F::Range, |r| r.range = ByteRange::new(8, 16).unwrap());
    reject(2, F::Set, |r| r.member.set = 7);
    reject(3, F::Revision, |r| r.member.claim.revision = 1);
    let mut bad = requests.clone();
    bad[4].member.claim.binding.permission = ex.owners[1].permission;
    assert_eq!(
        audit(&ex, &changes, &bad),
        Err(E::Access(requests[4].site, F::Binding))
    );
    let raw = ex
        .instructions()
        .find_map(|op| match op {
            I::RawAddress { base, result, .. } if *base == ex.owners[3].pointer => Some(result.id),
            _ => None,
        })
        .unwrap();
    for (i, v) in [
        (4, raw),
        (4, load(&ex, requests[2].site)),
        (5, load(&ex, requests[2].site)),
    ] {
        let mut bad = requests.clone();
        bad[i].via = Some(v);
        assert_eq!(
            audit(&ex, &changes, &bad),
            Err(E::Access(requests[i].site, F::Link))
        );
    }
    let mut missing = requests.clone();
    let last = missing.pop().unwrap();
    assert_eq!(
        audit(&ex, &changes, &missing),
        Err(E::Access(last.site, F::Missing))
    );
    missing.extend([last, last]);
    assert_eq!(
        audit(&ex, &changes, &missing),
        Err(E::Access(last.site, F::Extra))
    );
    missing.swap(0, 1);
    assert_eq!(
        audit(&ex, &changes, &missing),
        Err(E::Access(requests[0].site, F::Site))
    );
}
