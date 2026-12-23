use std::io::Write;

pub fn skipped(what: &str, why: &str) {
    _ = std::io::stderr().write_all(format!("\nSKIPPED: {what}: {why}\n").as_bytes());
}
