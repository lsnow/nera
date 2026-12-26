// Same seven allocations, all 28 observations and the entire retirement suffix.
pub const PAIR: &str = include_str!("range-exchange.nera");
const FIRST: &str = "a.next=pd; d.prev=pa; e.next=pb; b.prev=pe; c.next=pf; f.prev=pc;";
const SECOND: &str = "c.next=pg; g.prev=pc; a.next=pf; f.prev=pa; f.next=pd; d.prev=pf;";

pub fn singles() -> String {
    assert!(PAIR.contains(FIRST));
    PAIR.replace(
        FIRST,
        "a.next=pc; c.prev=pa; e.next=pb; b.prev=pe; b.next=pf; f.prev=pb;
    a.next=pd; d.prev=pa; b.next=pc; c.prev=pb; c.next=pf; f.prev=pc;",
    )
}

pub fn fused() -> String {
    assert!(PAIR.contains(FIRST) && PAIR.contains(SECOND));
    PAIR.replace(FIRST, "a.next=pf; f.prev=pa; f.next=pd; d.prev=pf;")
        .replace(SECOND, "e.next=pb; b.prev=pe; c.next=pg; g.prev=pc;")
}
