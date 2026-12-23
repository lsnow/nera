use super::*;

// A failed refinement retains the generic report. Match that exact consumer
// and also the first actual runtime check, not any of the other Unknowns.
fn rejected_link(lib: &str, client: &str, function: &str, assertion: &str) {
    let from = lib.find(&format!("pub fn {function}(")).unwrap();
    let at = from + lib[from..].find(assertion).unwrap();
    let v = members(lib, client).verify("members").unwrap();
    let unit = v.validated_unit().unwrap().resolve().unwrap();
    let symbol = format!("list::{function}");
    let id = unit
        .runtime()
        .functions
        .iter()
        .find(|f| f.name == symbol)
        .unwrap()
        .id;
    let r = v.verification().unwrap();
    assert!(!r.is_memory_checked_core0());
    assert!(
        r.functions()
            .values()
            .all(|f| f.summary().link_requirements.is_empty())
    );
    assert!(r.diagnostics().iter().any(|d|d.function()==id && d.source_span().start()==at && d.status()==Unknown && matches!(d.check(),DiagnosticCheck::Resource(o) if matches!(o.kind(),K::CheckTrue{..}))),"{function}: {assertion}");
    let app = &r.functions()[&unit.runtime().entry];
    assert!(
        app.summary()
            .call_uses
            .iter()
            .any(|c| c.symbol == symbol && c.outcome == CallSummaryOutcome::NotClosed)
    );
    let fault = interpret(unit.runtime()).unwrap_err();
    assert_eq!(fault.kind(), &VirExecutionErrorKind::CheckFailed);
    assert_eq!(fault.source_span().start(), at, "{function}: {assertion}");
    assert_eq!(fault.trace().last().unwrap().function, id);
}

#[test]
fn append_and_reselection_revoke_even_a_matching_live_cursor() {
    let stale = MEMBERS
        .replace(
            "let pick=middle(abc);",
            "let previous=middle(abc); let pick=middle(previous.list);",
        )
        .replace(
            "remove_middle(pick.list,pick.member);",
            "remove_middle(pick.list,previous.member); let newer=pick.member; free(newer);",
        );
    // Do not issue a new cursor before trying the old one. Keep every
    // function reachable so that the closed-program profile still applies.
    let append=MEMBERS.replace("let pick=middle(abc);","")
        .replace("remove_middle(pick.list,pick.member)","remove_middle(abc,expired)")
        .replace("free(expired);","")
        .replace("let start=front(acb);","let current=middle(acb); let revoked=current.member; let start=front(current.list); free(revoked);");
    for client in [stale, append] {
        rejected_link(
            LIST,
            &client,
            "remove_middle",
            "assert h.active==&raw mut *m;",
        );
    }
}

#[test]
fn a_live_token_for_another_node_or_another_list_is_not_membership() {
    let wrong = MEMBERS
        .replace("let pick=middle(abc);", "let pick=front(abc);")
        .replace("let start=front(acb);", "let start=middle(acb);");
    rejected_link(LIST, &wrong, "remove_middle", "assert m.node==&raw mut *b;");
    let foreign = MEMBERS.replace(
        "let old=peek_tail(cursor.list,token);",
        r#"let h2=create(); let x=single(10); let y=single(12);
        let u=push_empty(h2,x); let v=push_one(u,y); let other=watch_tail(v);
        let old=peek_tail(cursor.list,other.member); let wrong=peek_tail(other.list,token);"#,
    );
    rejected_link(LIST, &foreign, "peek_tail", "assert m.list==&raw mut *h;");
}

#[test]
fn stale_backlink_unrevoked_marker_and_wrong_self_address_block_the_producer() {
    for (old, new, function, site) in [
        (
            "a.next=&raw mut *c; c.prev=&raw mut *a;",
            "a.next=&raw mut *c;",
            "remove_middle",
            "assert c.prev==&raw mut *a;",
        ),
        (
            "h.active=null<Member>();\n    c.prev=",
            "c.prev=",
            "push_two",
            "assert h.active==null<Member>();",
        ),
        (
            "n.home=&raw mut *n;",
            "n.home=null<Node>();",
            "push_empty",
            "assert a.home==&raw mut *a;",
        ),
    ] {
        rejected_link(&LIST.replacen(old, new, 1), MEMBERS, function, site);
    }
}

#[test]
fn raw_address_cannot_replace_the_member_owner() {
    let client = MEMBERS.replace(
        "remove_middle(pick.list,pick.member)",
        "remove_middle(pick.list,pb)",
    );
    let v = members(LIST, &client).verify("members").unwrap();
    assert!(v.verification().is_none());
    let pos = client.find("pb);").unwrap();
    assert!(v.frontend_issues().iter().any(|i| {
        i.diagnostic().primary_span().unwrap().start() == pos
            && i.diagnostic()
                .message()
                .contains("direct call argument type does not match")
    }));
}

#[test]
fn moved_nodes_and_outstanding_external_loans_fail_at_the_actual_use() {
    let append = "let acb=push_two(removed.list,second);";
    for (old, new, site, loan) in [
        ("push_one(first,b)", "push_one(first,a)", "a)", false),
        (
            append,
            "let acb=push_two(removed.list,second); free(second);",
            "free(second);",
            false,
        ),
        (
            append,
            "let view=&mut *second; let acb=push_two(removed.list,second); let later=&raw mut *view;",
            "push_two(removed.list,second)",
            true,
        ),
        (
            "let removed=remove_middle(pick.list,pick.member);",
            "let active=pick.member; let view=&mut *active; let removed=remove_middle(pick.list,active); let later=&raw mut *view;",
            "remove_middle(pick.list,active)",
            true,
        ),
    ] {
        let client = MEMBERS.replace(old, new);
        let at = client.find(new).unwrap() + new.find(site).unwrap();
        let v = members(LIST, &client).verify("members").unwrap();
        let r = v.verification().unwrap();
        let entry = v.validated_unit().unwrap().as_unit().runtime.entry;
        assert!(
            r.diagnostics().iter().any(|d| d.function() == entry
                && d.source_span().start() == at
                && d.status() == Refuted
                && matches!(d.check(), DiagnosticCheck::Resource(o) if match o.kind(){
                    K::LoanCompatible{required:AccessPermission::Write,..}=>loan,
                    K::PermissionAvailable{..}=>!loan,
                    _=>false,
                })),
            "{site}"
        );
        assert_ne!(r.functions()[&entry].summary().state, SummaryState::Closed);
        assert!(
            r.functions()
                .values()
                .all(|f| f.summary().link_requirements.is_empty())
        );
    }
}
