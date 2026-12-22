use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn dream(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_DIAGNOSTICS", "text").current_dir(directory).args(args).output().unwrap()
}

#[test]
fn fmt_rewrites_only_what_is_not_formatted() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("format");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src/deep")).unwrap();
    std::fs::create_dir_all(root.join(".hidden")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(root.join(name), text).unwrap();
    let read = |name: &str| std::fs::read_to_string(root.join(name)).unwrap();
    write("src/main.dream", "fn main() {}\n");
    write("src/deep/a.dream", "fn  a( ){ }");
    write("src/broken.dream", "fn  a( ){ }\nfn  b( {");
    write("src/notes.txt", "fn  a( ){ }");
    write(".hidden/b.dream", "fn  a( ){ }");

    let check = dream(&root, &["fmt", "--check"]);
    assert!(!check.status.success());
    assert_eq!(String::from_utf8_lossy(&check.stdout), "./src/broken.dream\n./src/deep/a.dream\n");
    assert!(String::from_utf8_lossy(&check.stderr).contains("src/broken.dream"));
    assert_eq!(read("src/deep/a.dream"), "fn  a( ){ }");

    assert!(!dream(&root, &["fmt"]).status.success());
    assert_eq!(read("src/deep/a.dream"), "fn a() {}\n");
    assert_eq!(read("src/main.dream"), "fn main() {}\n");
    assert_eq!(read("src/broken.dream"), "fn a() {}\nfn  b( {");
    assert_eq!(read("src/notes.txt"), "fn  a( ){ }");
    assert_eq!(read(".hidden/b.dream"), "fn  a( ){ }");
    assert_eq!(std::fs::read_dir(root.join("src/deep")).unwrap().count(), 1);

    std::fs::remove_file(root.join("src/broken.dream")).unwrap();
    assert!(dream(&root, &["fmt", "--check", "src"]).status.success());
}

fn piped(args: &[&str], text: &str) -> (bool, String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_DIAGNOSTICS", "text").arg("fmt").args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    let o = child.wait_with_output().unwrap();
    (o.status.success(), String::from_utf8(o.stdout).unwrap(), String::from_utf8(o.stderr).unwrap())
}

#[test]
fn fmt_reads_standard_input() {
    assert_eq!(piped(&["-"], "fn  a( ){ }"), (true, "fn a() {}\n".into(), String::new()));
    assert_eq!(piped(&["-", "--range=2:2"], "fn  a( ){ }\nfn  b( ){ }\nfn  c( ){ }\n"), (true, "fn  a( ){ }\nfn b() {}\nfn  c( ){ }\n".into(), String::new()));
    assert_eq!(piped(&["-", "--check"], "fn  a( ){ }").0, false);
    let (accepted, text, errors) = piped(&["-"], "fn  a( ){ }\nfn  b( ){ let }\n");
    assert_eq!((accepted, text.as_str()), (false, "fn a() {}\nfn  b( ){ let }\n"));
    assert!(errors.contains("--> <stdin>:2:"), "{errors}");
}
