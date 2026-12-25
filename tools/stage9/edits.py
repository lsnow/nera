"""Paired edits for the four stage-9 main paths. No invalid C use is run."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Change:
    # Replace one unambiguous source span (not a token count or fuzzy match).
    name: str
    file: str
    c: tuple[str, str]
    rust: tuple[str, str]
    nera: tuple[str, str]
    # Rust ownership diagnostic, or a dynamically checked assertion, or
    # a legal, statically accepted alternative with this exact return value.
    outcome: str | int
    # Function, mutated module line:column and expected verification check.
    diagnostic: tuple[str, str, str] | None = None


CHANGES = {
    "bump": [
        Change("fresh-value", "core", ("return p;", "p->words[3] = 1; return p;"),
               ("words: [0; 4]", "words: [0, 0, 0, 1]"),
               ("p.slots=[0;4];", "p.slots=[0,0,0,1];"), 49),
        Change("active-view", "app", ("v.data[5] = 7;", "reset(p); v.data[5] = 7;"),
               ("v[5] = 7;", "p.reset(); v[5] = 7;"),
               ("next[5]=7;", "reset(&mut *p); next[5]=7;"), "E0499",
               ("app::extend", "31:33", "[CFG/Refuted] access is compatible with outstanding loans")),
        Change("copy-first", "core", ("= p->words[i];", "= p->words[0];"),
               ("= self.words[i];", "= self.words[0];"),
               ("q.slots[i]=p.slots[i];", "q.slots[i]=p.slots[0];"), 31),
    ],
    "pool": [
        Change("new-value", "app", ("take(p, 12)", "take(p, 13)"),
               ("p.take(12)", "p.take(13)"),
               ("let c=take(&mut *p,12);", "let c=take(&mut *p,13);"), 43),
        Change("retired-pool", "app", ("destroy(p);", "destroy(p); (void)get(p, a);"),
               ("drop(p);", "drop(p); let _ = p.get(a);"),
               ("destroy(p);\n    if duplicate", "destroy(p); let old=get(&mut *p,a);\n    if duplicate"), "E0382",
               ("app::main", "21:29", "[CFG/Refuted] allocation is live")),
        Change("stale-ticket", "core", ("if (p->generation[t.slot] == t.generation)", "if (true)"),
               ("if self.generation[t.slot] == t.generation {", "if true {"),
               ("if current==generation {\n                    if p.initialized_count>0usize",
                "if true {\n                    if p.initialized_count>0usize"), "assert",
               ("pool::get", "159:25", "[CFG/Unknown] checked condition is true")),
    ],
    "relocate": [
        Change("other-key", "core", ("node(42)", "node(41)"), ("node(42)", "node(41)"),
               ("second.key=42;", "second.key=41;"), 0),
        Change("twice", "app", ("insert(&right, item);", "insert(&right, item); insert(&left, item);"),
               ("right.insert(item);", "right.insert(item); left.insert(item);"),
               ("match take(rest,42)", "let wrong=insert(rest,item); match take(wrong,42)"), "E0382",
               ("rehome::main", "20:35", "[CFG/Refuted] permission is available")),
        Change("wrong-backlink", "core", ("next->prev = x;", "next->prev = head;"),
               ("next.as_mut().prev = Some(x);", "next.as_mut().prev = Some(head);"),
               ("next.prev=x;", "next.prev=a;"), "assert",
               ("relocate::insert", "87:5", "[CFG/Unknown] sealed predicate carrier is uniquely owned")),
    ],
    "graph": [
        Change("zero-laps", "app", ("walk(3)", "walk(0)"), ("walk(3)", "walk(0)"),
               ("walk(3)", "walk(0)"), 0),
        Change("twice", "core", ("free(b);", "free(b); free(b);"),
               ("drop(b);", "drop(b); drop(b);"), ("free(b);", "free(b); free(b);"), "E0382",
               ("graph::walk", "90:14", "[CFG/Refuted] allocation is live")),
        Change("self-edge", "core", ("a->jump = b;", "a->jump = a;"),
               ("a.jump = y;", "a.jump = x;"), ("a.jump=y;", "a.jump=x;"), "assert",
               ("graph::walk", "71:5", "[CFG/Unknown] predicate resource effect is established")),
    ],
}
