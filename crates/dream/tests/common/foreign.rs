#![allow(dead_code)]
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

#[path = "skipped.rs"]
mod told;
pub use told::skipped;

fn draws_without_a_gpu() -> bool {
    let has = |places: &[&str], start: &str| places.iter().filter_map(|p| std::fs::read_dir(p).ok()).flatten().flatten().any(|e| e.file_name().to_str().is_some_and(|f| f.starts_with(start)));
    cfg!(target_os = "linux") && has(&["/usr/share/vulkan/icd.d", "/etc/vulkan/icd.d"], "lvp_icd") && has(&["/usr/lib/x86_64-linux-gnu", "/usr/lib/aarch64-linux-gnu", "/usr/lib64", "/usr/lib"], "libvulkan.so.1")
}

pub fn is_skipped(name: &str, said: &str) -> bool {
    let Some(why) = said.strip_prefix("skipped").map(|why| why.trim_start_matches([':', ',', ' '])) else { return false };
    assert!(!why.contains("no GPU") || !draws_without_a_gpu(), "{name} finds no GPU, but lavapipe is installed and draws on every machine");
    skipped(name, why.trim_end());
    true
}

pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}
pub fn folder(name: &str, from: &Path) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for e in std::fs::read_dir(from).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()) {
        std::fs::copy(&e, dir.join(e.file_name().unwrap())).unwrap();
    }
    dir
}
fn draws(program: impl AsRef<OsStr>, made_for: &str) -> Command {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join(made_for);
    std::fs::create_dir_all(&cache).unwrap();
    let mut c = Command::new(program);
    c.env("MESA_SHADER_CACHE_DIR", cache);
    c
}
pub fn on_a_card(program: impl AsRef<OsStr>) -> Command {
    draws(program, "made_for_a_card")
}
pub fn as_wide_as(program: impl AsRef<OsStr>, width: &str) -> Command {
    let mut c = draws(program, &format!("made_for_{width}"));
    c.env("LP_NATIVE_VECTOR_WIDTH", width);
    c
}
pub fn run(program: &str, args: &[&str], dir: &Path) -> Output {
    Command::new(program).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap_or_else(|e| panic!("cannot run {program} {args:?} in {}: {e}", dir.display()))
}
pub fn dream(dir: &Path, args: &[&str]) -> Output {
    run(env!("CARGO_BIN_EXE_dream"), args, dir)
}
pub fn good(o: Output, what: &str) -> String {
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(o.status.success(), "{what}: {:?}\n{said}", o.status);
    String::from_utf8_lossy(&o.stdout).into_owned()
}
pub fn refused(name: &str, text: &str, args: &[&str], wanted: &str) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("foreign").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("a.dream"), text).unwrap();
    let o = dream(&dir, args);
    let said = String::from_utf8_lossy(&o.stderr);
    assert!(!o.status.success() && said.contains(wanted), "{name}: {said}");
}

pub const REFUSED_BY_CARRIED: [(&[&str], &str); 5] = [
    (&["refused", "1"], "nothing goes on"),
    (&["refused", "2"], "nothing goes on"),
    (&["tasks", "1"], "in a task"),
    (&["tasks", "2"], "in a task"),
    (&["tasks", "3"], "in a task"),
];
pub const IN_PARALLEL_WORK: &str = "index out of bounds";
pub const REFUSED_BY_TALLY: [&str; 13] = [
    "`t` of `tally_forget` was given back before",
    "`t` of `tally_free` was given back before",
    "`t` of `tally_count` was given back before",
    "`t` of `tally_count` is null",
    "`t` of `tally_word` is something else than the function takes",
    "`t` of `tally_count` is in use by a call that has not ended",
    "`t` of `tally_forget` is in use by a call that has not ended",
    "`t` of `tally_forget` is in use by a call that has not ended",
    "`from` of `tally_take_over` is in use by a call that has not ended",
    "`between` of `tally_joined` is not UTF-8",
    "`t` of `tally_count` is null",
    IN_PARALLEL_WORK,
    "`t` of `tally_count` was given up when a call with it panicked",
];

pub const JUMPS_INTO_MEMORY: &str = "@trusted

use std.intrinsics.{addr_of_mut, call_addr}
use std.rt.map_memory

fn main(args: [str])
    needs Out
{
    var room = [0usize; 64]
    let at = match args.len {
        1 => addr_of_mut(mut room).address()
        2 => map_memory(65536) + 4096
        _ => 0
    }
    Out.println(\"before\")
    call_addr(at, 0)
    Out.println(\"after\")
}
";
pub const WHERE_IT_JUMPS: [&[&str]; 3] = [&[], &["far"], &["to", "nothing"]];

pub fn is_told_as_a_jump(said: &str, fault: &str) -> bool {
    let rest = said.strip_prefix("fatal: ").and_then(|s| s.strip_prefix(fault));
    rest.and_then(|s| s.strip_prefix(" at pc 0x")).and_then(|s| s.trim_end().split_once(", address 0x")).is_some_and(|(pc, at)| pc == at)
}
