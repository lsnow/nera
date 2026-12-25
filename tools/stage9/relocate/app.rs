mod core;
use core::{create, empty};

fn main() -> std::process::ExitCode {
    let mut left = create();
    let mut right = empty();
    let Some(item) = left.take(42) else {
        return 0.into();
    };
    right.insert(item);
    if left.take(42).is_some() {
        return 2.into();
    }
    drop(left);
    let Some(again) = right.take(42) else {
        return 1.into();
    };
    drop(again);
    right.destroy().into()
}
