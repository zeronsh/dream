use std::io::Write;

pub fn skipped(what: &str, why: &str) {
    let thread = std::thread::current();
    let test = thread.name().filter(|n| *n != "main").map_or(String::new(), |n| format!(" [{n}]"));
    _ = std::io::stderr().write_all(format!("\nSKIPPED: {what}: {why}{test}\n").as_bytes());
}
