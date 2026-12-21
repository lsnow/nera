use super::*;
use ResourceObligationKind as K;
use std::collections::BTreeSet;

pub(super) fn region(kind: u64) -> ByteRange {
    let (lo, hi) = match kind {
        0 => (32, 32),
        1 => (32, 48),
        2 => (48, 64),
        3 => (32, 64),
        _ => panic!(),
    };
    ByteRange::new(lo, hi).unwrap()
}
// Derive the returned extent from the actual pointer, length and permission,
// not the ABI's array envelope or a successful test execution.
pub(super) fn extent(w: &ReturnWorld) -> ByteRange {
    let SummaryValue::Pointer(p) = &w.values[0].value else {
        panic!()
    };
    let SummaryValue::Word { interval, .. } = w.values[1].value else {
        panic!()
    };
    let SummaryValue::Permission(q) = &w.values[2].value else {
        panic!()
    };
    let SummaryRange::Exact(r) = q.range else {
        panic!()
    };
    assert_eq!(p.resource, Knowledge::Known(input_name(0)));
    assert_eq!(q.resource, p.resource);
    assert_eq!(p.slice_range.as_ref(), Some(&q.range));
    assert_eq!(p.domain, SummaryDomain::Restricted(q.range.clone()));
    assert_eq!(
        (q.access, q.availability, q.free, q.authority.clone()),
        (
            AccessPermission::Write,
            PermissionAvailability::Available,
            FreeCapability::No,
            SummaryAuthority::InputLoan(1)
        )
    );
    assert_eq!(
        (p.offset.lower(), p.offset.upper(), p.alignment),
        (r.start(), r.start(), 8)
    );
    assert_eq!(
        (interval.lower(), interval.upper()),
        (r.length() / 8, r.length() / 8)
    );
    assert_eq!((r.start() % 8, r.end() % 8), (0, 0));
    assert!(region(3).contains(r));
    assert!(!r.overlaps(ByteRange::new(0, 32).unwrap()));
    r
}
fn selected(lib: &str, v: &VerificationPreview) -> Result<(), (ByteRange, ByteRange)> {
    let (f, body) = function(v, "buddy::view");
    let abi = &v
        .validated_unit()
        .unwrap()
        .as_unit()
        .runtime
        .abis
        .function(f.id)
        .unwrap()
        .signature;
    let b = abi.borrow_result().unwrap();
    assert_eq!((b.parameter, b.access), (0, BorrowAccess::Mutable));
    assert!(matches!(
        b.projection,
        BorrowProjection::ArraySlice {
            offset_bytes: 32,
            stride_bytes: 8,
            length: 4,
            ..
        }
    ));
    let mut seen = BTreeSet::new();
    for w in worlds(body) {
        let at = body.cfg().returns()[w.return_evidence].source_span();
        let kind = match text(lib, at) {
            "return empty;" => 0,
            "return left;" => 1,
            "return right;" => 2,
            "return root;" => 3,
            s => panic!("{s}"),
        };
        seen.insert(kind);
        let actual = extent(w);
        if actual != region(kind) {
            return Err((region(kind), actual));
        }
    }
    assert_eq!(seen, [0, 1, 2, 3].into());
    Ok(())
}
#[test]
fn a_valid_but_wrong_half_is_not_an_allocator_proof() {
    let bad = LIB.replace("p.data[2usize..4usize]", "p.data[0usize..2usize]");
    let v = full(&bad, transitions::COLD, "app::main")
        .verify("app")
        .unwrap();
    assert!(v.is_checked());
    assert_eq!(selected(&bad, &v), Err((region(2), region(1))));
}
pub(super) fn audit_client(v: &VerificationPreview) {
    selected(LIB, v).unwrap();
    assert!(!region(1).overlaps(region(2)));
    assert_eq!(region(1).end(), region(2).start());
    let (f, body) = function(v, "app::store");
    let mut seen = BTreeSet::new();
    for b in &f.blocks {
        for (i, ins) in b.instructions.iter().enumerate() {
            let VirInstruction::Call { results, .. } = &ins.instruction else {
                continue;
            };
            let output = results[2].id;
            let cases = &body.cfg().blocks()[&b.id].instruction_conditional_states()[i];
            for state in cases.cases() {
                let AbstractValue::Permission(q) = state.value(output).unwrap() else {
                    panic!()
                };
                let PermissionAuthority::Loan(id) = q.authority() else {
                    panic!()
                };
                let child = state.loan(id).unwrap();
                let parent = state.loan(child.parent().unwrap()).unwrap();
                assert_eq!(
                    (parent.activity(), child.activity()),
                    (LoanActivity::Suspended, LoanActivity::Active)
                );
                assert!(child.has_value_authority(output));
                assert_eq!(child.actual_range(), q.range());
                assert_eq!(
                    child.actual_range(),
                    AbstractByteRange::Exact(child.range())
                );
                assert_eq!(child.footprint().unwrap().envelope, child.range());
                seen.insert(child.range());
            }
        }
    }
    assert_eq!(seen, [0, 1, 2, 3].map(region).into());
}

#[test]
fn a_joinable_call_site_envelope_never_becomes_a_permission() {
    let src="fn main()->u64 {return choose(true);} struct Page {words:[u64;4],}
    fn choose(flag:bool)->u64 {let p=alloc<Page>(1);p.words=[0;4];let v=half(&mut *p,flag);let n=len(v);free(p);return 42;}
    fn half(p:&mut Page,flag:bool)->&mut [u64] {if flag {return &mut p.words[0usize..2usize];} return &mut p.words[2usize..4usize];}";
    let verify = |s: &str| {
        verification::verify_source(&SourceFile::from_text("half.nera", s), Default::default())
    };
    let v = verify(src);
    assert!(v.is_checked(), "{:?}", v.outcome());
    let (f, body) = function(&v, "choose");
    let mut checked = false;
    for b in &f.blocks {
        for (i, ins) in b.instructions.iter().enumerate() {
            let VirInstruction::Call { results, .. } = &ins.instruction else {
                continue;
            };
            let cases = &body.cfg().blocks()[&b.id].instruction_conditional_states()[i];
            let output = results[2].id;
            let permission = |s: &ResourceState| {
                let AbstractValue::Permission(q) = s.value(output).unwrap() else {
                    panic!()
                };
                *q
            };
            let ranges: BTreeSet<_> = cases
                .cases()
                .iter()
                .map(|s| {
                    let AbstractByteRange::Exact(r) = permission(s).range() else {
                        panic!()
                    };
                    r
                })
                .collect();
            assert_eq!(
                ranges,
                [
                    ByteRange::new(0, 16).unwrap(),
                    ByteRange::new(16, 32).unwrap()
                ]
                .into()
            );
            let collapsed = cases.collapsed().unwrap();
            let q = permission(&collapsed);
            let PermissionAuthority::Loan(id) = q.authority() else {
                panic!()
            };
            let loan = collapsed.loan(id).unwrap();
            assert_eq!(loan.range(), ByteRange::new(0, 32).unwrap());
            assert_eq!(loan.actual_range(), AbstractByteRange::Unknown);
            assert_eq!(q.range(), AbstractByteRange::Unknown);
            assert!(!q.range().definitely_covers(ByteRange::new(0, 8).unwrap()));
            checked = true;
        }
    }
    assert!(checked);
    let bad = src.replace("let n=len(v);", "v[2]=42;");
    let failed = verify(&bad);
    assert!(!failed.is_checked());
    assert!(failed.verification().unwrap().diagnostics().iter().any(|d|text(&bad,d.source_span())=="[2]" && d.status()==ObligationStatus::Refuted && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::SliceIndexWithinBounds{..}))));
}
