use std::path::{Path, PathBuf};
use std::process::Command;

const FUNCTIONS: usize = 40;
const FILE: &str = "dream.proofs";

struct Place(PathBuf);

fn sums(first: &str) -> String {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/prove/products.dream")).unwrap();
    let (head, rest) = text.split_at(text.find("fn add(").unwrap());
    let add = &rest[..rest.find("fn stored(").unwrap()];
    let each = |i| add.replacen("fn add(", &format!("pub fn {}(", if i == 0 { first.to_owned() } else { format!("add_{i}") }), 1);
    head.replace("ghost fn", "pub ghost fn") + &(0..FUNCTIONS).map(each).collect::<String>()
}

fn calls(first: &str, of: &str) -> String {
    let all: Vec<String> = (0..FUNCTIONS).map(|i| format!("{of}{}(mut r, [3, {i}], [4, 5])", if i == 0 { first.to_owned() } else { format!("add_{i}") })).collect();
    format!("fn main()\n    needs Out\n{{\n    var r = [1, 2]\n    let all = [{}]\n    Out.println(\"{{r[0]}} {{r[1]}} {{all[0]}}\")\n}}\n", all.join(", "))
}

impl Place {
    fn new(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("kept-proofs").join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Place(folder)
    }
    fn write(&self, path: &str, text: &str) {
        let at = self.0.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    fn kept(&self, folder: &str) -> Option<String> {
        std::fs::read_to_string(self.0.join(folder).join(FILE)).ok()
    }
    fn dream(&self, folder: &str, args: &[&str]) -> (bool, String) {
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(self.0.join(folder)).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap();
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
    }
    fn succeeds(&self, folder: &str, args: &[&str]) {
        let (is_good, said) = self.dream(folder, args);
        assert!(is_good, "dream {args:?}: {said}");
    }
    fn built(&self, folder: &str, args: &[&str]) -> Vec<u8> {
        self.succeeds(folder, &[&["build", "src/main.dream", "-o", "out"], args].concat());
        std::fs::read(self.0.join(folder).join("out")).unwrap()
    }
}

#[test]
fn a_project_keeps_what_was_found_and_builds_the_same_along_it() {
    let p = Place::new("own");
    let first = sums("first") + &calls("first", "");
    p.write("src/main.dream", &first);
    p.built(".", &["--no-cache"]);
    assert_eq!(p.kept("."), None, "a file outside of a project keeps nothing");

    p.write("dream.toml", "");
    let alone = p.built(".", &["--no-cache", "--locked"]);
    assert_eq!(p.kept("."), None, "`--locked` writes nothing");
    assert!(p.built(".", &[]) == alone);
    let kept = p.kept(".").expect("the proofs are kept");
    assert!(kept.contains("main.first ") && kept.contains("main.add_7 ") && kept.len() < FUNCTIONS * 200, "{kept}");

    assert!(p.built(".", &["--no-cache"]) == alone);
    assert_eq!(p.kept("."), Some(kept.clone()), "a build along the file does not change it");
    for args in [&[][..], &["--release"]] {
        p.built(".", args);
        std::fs::remove_file(p.0.join(FILE)).unwrap();
        p.built(".", args);
        let again = p.kept(".");
        let _ = std::fs::remove_file(p.0.join(FILE));
        p.built(".", &[&["--no-cache"], args].concat());
        assert_eq!(again, p.kept("."), "a build after the file was deleted writes it as a clean one does");
    }
    std::fs::remove_file(p.0.join(FILE)).unwrap();
    std::fs::read_dir(p.0.join(".dream")).unwrap().flatten().filter(|e| e.file_name() != "store").for_each(|e| std::fs::remove_file(e.path()).unwrap());
    assert!(p.built(".", &[]) == alone);
    assert_eq!(p.kept("."), Some(kept.clone()), "the store knows it too");

    p.write("src/main.dream", &first.replace("== value(a) + value(b)\n{", "== value(a) + value(b) + 1\n{"));
    let (is_good, said) = p.dream(".", &["build", "src/main.dream", "--no-cache"]);
    assert!(!is_good && said.contains("E0701"), "{said}");
    assert_eq!(p.kept("."), Some(kept), "a build with errors keeps the file");
}

#[test]
fn a_package_brings_its_own_and_a_program_keeps_those_of_others() {
    let p = Place::new("package");
    p.write("sums/dream.toml", "[package]\nname = \"sums\"\nversion = \"0.1.0\"\n");
    p.write("sums/src/sums.dream", &sums("add_0"));
    p.write("app/dream.toml", "[dependencies]\nsums = { path = \"../sums\" }\n");
    p.write("app/src/main.dream", &format!("use sums\n\n{}", calls("add_0", "sums.")));
    let alone = p.built("app", &["--no-cache"]);
    let kept = p.kept("app").expect("proofs of a package without a file are kept by the program");
    assert!(kept.contains("sums.add_7 "), "{kept}");
    assert_eq!(p.kept("sums"), None, "a build writes nothing into another package");

    p.succeeds("sums", &["check", "src/sums.dream", "--no-cache"]);
    assert!(p.kept("sums").expect("a package keeps its own").contains("sums.add_7 "));
    std::fs::remove_file(p.0.join("app").join(FILE)).unwrap();
    assert!(p.built("app", &["--no-cache"]) == alone);
    assert_eq!(p.kept("app"), None, "what a package brings is not kept twice");
}

#[test]
fn proofs_for_addresses_of_32_and_of_64_bits_stand_side_by_side() {
    let p = Place::new("widths");
    p.write("dream.toml", "");
    p.write("src/main.dream", &(sums("first") + &calls("first", "")).replace("9223372036854775807", "usize.MAX / 2"));
    let build = |more: &[&str]| p.succeeds(".", &[&["build", "src/main.dream", "--no-cache", "-o", "out"], more].concat());
    build(&[]);
    let wide = p.kept(".").expect("the proofs are kept");
    assert!(!wide.contains(" 32 "), "{wide}");
    build(&["--target=wasm32-wasi"]);
    let both = p.kept(".").unwrap();
    assert!(both.contains("main.first 32 ") && wide.lines().all(|l| both.lines().any(|b| b == l)), "{both}");
    build(&[]);
    build(&["--target=wasm32-wasi"]);
    assert_eq!(p.kept("."), Some(both));
}

#[test]
fn a_module_that_is_no_longer_trusted_is_asked_again() {
    let p = Place::new("trust");
    p.write("dream.toml", "");
    p.write("src/lib.dream", "@trusted\n\nuse std.intrinsics.int_to_ptr\nuse std.memory.ready\n\npub fn first_at(at: usize) -> u8\n    requires ready(int_to_ptr<u8>(at), 1)\n{\n    int_to_ptr<u8>(at).load()\n}\n");
    let main = "use lib.first_at\n\nfn of(at: usize) -> u8 { first_at(at) }\nfn main()\n    needs Out\n{\n    Out.println(\"{of(12345)}\")\n}\n";
    p.write("src/main.dream", &format!("@trusted\n\n{main}"));
    p.succeeds(".", &["build", "src/main.dream", "--release", "--accept-assume", "-o", "out"]);
    p.write("src/main.dream", main);
    let (is_good, said) = p.dream(".", &["build", "src/main.dream", "--release", "-o", "out"]);
    assert!(!is_good && said.contains("E0103"), "{said}");
}
