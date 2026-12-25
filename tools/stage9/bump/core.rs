#![forbid(unsafe_code)]

pub struct Arena<const N: usize> {
    words: [u64; N],
    used: usize,
}

pub fn create() -> Box<Arena<4>> {
    Box::new(Arena {
        words: [0; 4],
        used: 0,
    })
}

impl<const N: usize> Arena<N> {
    pub fn reserve(&mut self, n: usize) -> &mut [u64] {
        let start = self.used;
        if n > N - start {
            return &mut self.words[..0];
        }
        self.used += n;
        let (prefix, tail) = self.words.split_at_mut(start);
        let view = &mut tail[..n];
        if !prefix.is_empty() {
            let _prior = prefix[0];
        }
        view
    }
}

impl Arena<4> {
    pub fn grow(self: Box<Self>) -> Box<Arena<8>> {
        let mut q = Box::new(Arena {
            words: [0; 8],
            used: 0,
        });
        for i in 0..4 {
            q.words[i] = self.words[i];
        }
        q.used = self.used;
        q
    }
}

impl Arena<8> {
    pub fn reset(&mut self) {
        self.used = 0;
    }
}
