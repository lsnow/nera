mod core;

fn main() -> std::process::ExitCode {
    (core::walk(3) as u8).into()
}
