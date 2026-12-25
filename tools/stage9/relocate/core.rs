use std::ptr::NonNull;

type Link = Option<NonNull<Node>>;
struct Node {
    prev: Link,
    next: Link,
    key: u64,
}

// Only List owns linked allocations. Member owns one isolated node.
// Neither type is Clone; the public API never exposes a raw pointer.
pub struct List(NonNull<Node>);
pub struct Member(Box<Node>);

fn node(key: u64) -> Box<Node> {
    Box::new(Node {
        prev: None,
        next: None,
        key,
    })
}

pub fn empty() -> List {
    let mut h = NonNull::from(Box::leak(node(0)));
    let mut t = NonNull::from(Box::leak(node(0)));
    // SAFETY: fresh, distinct allocations, now owned only by this list.
    unsafe {
        h.as_mut().next = Some(t);
        t.as_mut().prev = Some(h);
    }
    List(h)
}

pub fn create() -> List {
    let mut head = NonNull::from(Box::leak(node(0)));
    let mut tail = NonNull::from(Box::leak(node(0)));
    let mut first = NonNull::from(Box::leak(node(11)));
    let mut second = NonNull::from(Box::leak(node(42)));
    // SAFETY: four fresh, distinct nodes, no references escape. The forward
    // chain covers each allocation once before List assumes ownership.
    unsafe {
        head.as_mut().next = Some(first);
        first.as_mut().prev = Some(head);
        first.as_mut().next = Some(second);
        second.as_mut().prev = Some(first);
        second.as_mut().next = Some(tail);
        tail.as_mut().prev = Some(second);
    }
    List(head)
}

impl List {
    pub fn take(&mut self, key: u64) -> Option<Member> {
        let mut left = self.0;
        // SAFETY: start at the live head, follow only owned next edges.
        // With exclusive access, bypass x before rebuilding its sole Box.
        unsafe {
            while let Some(x) = left.as_ref().next {
                let mut right = x.as_ref().next?;
                assert_eq!(x.as_ref().prev, Some(left));
                assert_eq!(right.as_ref().prev, Some(x));
                if x.as_ref().key == key {
                    left.as_mut().next = Some(right);
                    right.as_mut().prev = Some(left);
                    let mut item = Box::from_raw(x.as_ptr());
                    item.prev = None;
                    item.next = None;
                    return Some(Member(item));
                }
                left = x;
            }
        }
        None
    }

    pub fn insert(&mut self, item: Member) {
        let mut head = self.0;
        // SAFETY: the two sentinels guarantee a successor. The detached
        // Box cannot be in the list, and this splice transfers ownership.
        unsafe {
            let mut next = head.as_ref().next.unwrap();
            let mut x = NonNull::from(Box::leak(item.0));
            x.as_mut().prev = Some(head);
            x.as_mut().next = Some(next);
            next.as_mut().prev = Some(x);
            head.as_mut().next = Some(x);
        }
    }

    pub fn destroy(self) -> u8 {
        drop(self);
        42
    }
}

impl Drop for List {
    fn drop(&mut self) {
        let mut cursor = Some(self.0);
        while let Some(x) = cursor {
            // SAFETY: every next edge owns a distinct Box. Save its child
            // while live; the non-owning prev is never followed in Drop.
            let owned = unsafe { Box::from_raw(x.as_ptr()) };
            cursor = owned.next;
        }
    }
}
