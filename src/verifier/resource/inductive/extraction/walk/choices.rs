//! Guidance supplies bits, not constructors, labels, or permission states.
//! Each bit is requested by the walk at the first use of an unknown fact.
//! Neither a complete tape nor an empty work list proves branch coverage.

pub(in crate::verifier::resource::inductive::extraction) trait Choices {
    fn start(&mut self) -> bool;
    fn answer(&mut self, preferred: bool) -> Option<bool>;
    fn exhausted(&self) -> bool;
}

// A supplied path must be consumed exactly. Never fill a missing answer
// by calling the searcher, even for an otherwise unambiguous exit.
pub(in crate::verifier::resource::inductive::extraction) fn supplied(
    rows: impl IntoIterator<Item = Vec<bool>>,
) -> impl Choices {
    struct Rows<I>(I, std::vec::IntoIter<bool>);
    impl<I: Iterator<Item = Vec<bool>>> Choices for Rows<I> {
        fn start(&mut self) -> bool {
            let Some(row) = self.0.next() else {
                return false;
            };
            self.1 = row.into_iter();
            true
        }
        fn answer(&mut self, _: bool) -> Option<bool> {
            self.1.next()
        }
        fn exhausted(&self) -> bool {
            self.1.len() == 0
        }
    }
    Rows(rows.into_iter(), Vec::new().into_iter())
}

// Explore the sibling of each newly encountered question exactly once.
// Replaying a pending prefix starts from a fresh formal entry, not a saved
// heap. Every instruction of every route is charged by the ordinary walk.
pub(in crate::verifier::resource::inductive::extraction) fn propose() -> impl Choices {
    struct Search {
        pending: Vec<Vec<bool>>,
        prefix: Vec<bool>,
        cursor: usize,
    }
    impl Choices for Search {
        fn start(&mut self) -> bool {
            let Some(row) = self.pending.pop() else {
                return false;
            };
            self.prefix = row;
            self.cursor = 0;
            true
        }
        fn answer(&mut self, preferred: bool) -> Option<bool> {
            if self.cursor == self.prefix.len() {
                if self.cursor >= crate::predicate_logic::MAX_LOGIC_PARAMETERS {
                    return None;
                }
                let mut sibling = self.prefix.clone();
                sibling.push(!preferred);
                self.pending.push(sibling);
                self.prefix.push(preferred);
            }
            let bit = *self.prefix.get(self.cursor)?;
            self.cursor += 1;
            Some(bit)
        }
        fn exhausted(&self) -> bool {
            self.cursor == self.prefix.len()
        }
    }
    Search {
        pending: vec![vec![]],
        prefix: vec![],
        cursor: 0,
    }
}
