#![allow(dead_code)]
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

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
    Command::new(program).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap()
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
