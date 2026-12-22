use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fresh(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("agents").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env_remove("DREAM_DIAGNOSTICS").output().unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn with(name: &str, text: &str) -> PathBuf {
    let dir = fresh(name);
    std::fs::write(dir.join("main.dream"), text).unwrap();
    dir
}

const THREE_PHASES: &str = "fn syntax() {\n    let mut x = missing\n}\n\nfn types() -> u32 {\n    \"text\"\n}\n\nfn ownership(move v: Vec<u32>) -> usize {\n    let w = move v\n    v.len + w.len\n}\n\nfn contract(i: usize) -> usize\n    ensures result > i\n{\n    i\n}\n\nfn main() needs Alloc {\n    types()\n    ownership([1])\n    contract(1)\n}\n";

#[test]
fn errors_of_every_phase_are_reported_at_once() {
    let dir = with("phases", THREE_PHASES);
    let o = dream(&dir, &["check", "main.dream"]);
    let text = stderr(&o);
    let codes: Vec<&str> = text.lines().filter(|l| l.starts_with("main.dream:")).map(|l| l.split(' ').nth(2).unwrap()).collect();
    assert_eq!(codes, ["E0024:", "E0200:", "E0500:", "E0701:"], "{text}");
    assert!(!text.contains("there is no"), "{text}");
}

#[test]
fn fixes_are_applied_until_none_is_left() {
    let dir = with(
        "fix",
        "fn find(text: &str) -> usize {\n    let mut n = 0;\n    if text::is_empty() { fail Empty }\n    n = 2\n    n\n}\n\nstruct Empty\n\nfn show(x: usize) { Out.println(\"{x}\") }\n\nfn main() {\n    show(find(\"a\"))\n}\n",
    );
    let text = std::fs::read_to_string(dir.join("main.dream")).unwrap().replace("text::is_empty()", "text.is_empty");
    std::fs::write(dir.join("main.dream"), text).unwrap();
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert!(stdout(&o).contains("main.dream:2: E0024 var n = 0;\n"), "{}", stdout(&o));
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(
        fixed,
        "fn find(text: str) -> usize\n    fails Empty\n{\n    var n = 0;\n    if text.is_empty { fail Empty }\n    n = 2\n    n\n}\n\nstruct Empty\n\nfn show(x: usize) needs Out { Out.println(\"{x}\") }\n\nfn main()\n    needs Out\n    fails Empty\n{\n    show(find(\"a\")?)\n}\n"
    );
    assert_eq!(dream(&dir, &["run", "main.dream"]).stdout, b"2\n");
}

#[test]
fn piped_messages_are_brief_and_repeated_ones_are_joined() {
    let dir = with("brief", "fn main() {\n    let mut a = 1\n    let mut a = 2\n}\n");
    let o = dream(&dir, &["check", "main.dream"]);
    assert_eq!(
        stderr(&o),
        "main.dream:2:5: error E0024: a variable that changes is declared with `var a`\n    let mut a = 1\n  fix: var a = 1\n  also at 3:5\n2 errors; `dream fix` repairs 2; `dream explain E0024` tells more\n"
    );
    assert!(stderr(&dream(&dir, &["check", "--diagnostics=text", "main.dream"])).contains("2 |     let mut a = 1\n"));
}
