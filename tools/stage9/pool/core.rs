#![forbid(unsafe_code)]

pub struct Pool {
    head: usize,
    next: [usize; 2],
    generation: [u64; 2],
    words: Option<[u64; 2]>,
}

// Only compare the coordinate, never dereference it. As with the C and
// Nera versions, identity is scoped to the live pool, not address reuse.
#[derive(Clone, Copy)]
pub struct Ticket {
    origin: *const Pool,
    pub slot: usize,
    pub generation: u64,
}

pub fn create() -> Box<Pool> {
    Box::new(Pool {
        head: 0,
        next: [1, 2],
        generation: [0, 0],
        words: None,
    })
}

impl Pool {
    pub fn take(&mut self, value: u64) -> Ticket {
        let i = self.head;
        if i >= 2 || self.generation[i] == u64::MAX {
            return Ticket {
                origin: self,
                slot: 2,
                generation: 0,
            };
        }
        self.head = self.next[i];
        self.next[i] = 3;
        self.generation[i] += 1;
        self.words.get_or_insert([0; 2])[i] = value;
        Ticket {
            origin: self,
            slot: i,
            generation: self.generation[i],
        }
    }

    fn occupied(&self, t: Ticket) -> bool {
        std::ptr::eq(self, t.origin) && t.slot < 2 && self.next[t.slot] == 3
    }

    pub fn put(&mut self, t: Ticket) -> bool {
        if !self.occupied(t) || self.generation[t.slot] != t.generation {
            return false;
        }
        self.next[t.slot] = self.head;
        self.head = t.slot;
        true
    }

    pub fn get(&mut self, t: Ticket) -> u64 {
        if !self.occupied(t) {
            return 0;
        }
        if self.generation[t.slot] == t.generation {
            assert_eq!(self.generation[t.slot], t.generation);
            return self.words.as_ref().unwrap()[t.slot];
        }
        0
    }
}
