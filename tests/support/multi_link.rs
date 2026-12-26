pub const TASKS: &str = include_str!("multi-link.nera");

// The same two field updates, through overlapping lifetimes of real loans.
pub fn borrowed(src: &str) -> String {
    src.replace("a.ready_next=nil; c.ready_prev=nil;\n    a.timer_prev=nil; c.timer_next=nil;",
        "let left=&mut a.ready_next; let right=&mut a.timer_prev;\n    *left=nil; *right=nil; c.ready_prev=nil; c.timer_next=nil;")
}

pub fn reordered() -> String {
    TASKS
        .replace(
            "a.ready_next=pc; c.ready_prev=pa; b.ready_prev=nil; b.ready_next=nil;",
            "b.ready_next=nil; let unused=1; c.ready_prev=pa; a.ready_next=pc; b.ready_prev=nil;",
        )
        .replace("free(b);", "let done=true; free(b);")
}
