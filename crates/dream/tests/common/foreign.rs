#![allow(dead_code)]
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
    let Some(why) = said.strip_prefix("skipped: ") else { return false };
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
