use std::path::Path;
use std::process::{Command, Output};

fn dream(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).current_dir(directory).args(args).output().unwrap()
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
    write("src/broken.dream", "fn a( {");
    write("src/notes.txt", "fn  a( ){ }");
    write(".hidden/b.dream", "fn  a( ){ }");

    let check = dream(&root, &["fmt", "--check"]);
    assert!(!check.status.success());
    assert_eq!(String::from_utf8_lossy(&check.stdout), "./src/deep/a.dream\n");
    assert!(String::from_utf8_lossy(&check.stderr).contains("src/broken.dream"));
    assert_eq!(read("src/deep/a.dream"), "fn  a( ){ }");

    assert!(!dream(&root, &["fmt"]).status.success());
    assert_eq!(read("src/deep/a.dream"), "fn a() {}\n");
    assert_eq!(read("src/main.dream"), "fn main() {}\n");
    assert_eq!(read("src/broken.dream"), "fn a( {");
    assert_eq!(read("src/notes.txt"), "fn  a( ){ }");
    assert_eq!(read(".hidden/b.dream"), "fn  a( ){ }");
    assert_eq!(std::fs::read_dir(root.join("src/deep")).unwrap().count(), 1);

    std::fs::remove_file(root.join("src/broken.dream")).unwrap();
    assert!(dream(&root, &["fmt", "--check", "src"]).status.success());
}
