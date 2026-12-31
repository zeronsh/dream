#[path = "common/states.rs"]
mod states;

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
    p.succeeds(".", &["clean"]);
    assert!(p.built(".", &[]) == alone);
    assert_eq!(p.kept("."), Some(kept.clone()), "the store knows it too");

    p.write("src/main.dream", &first.replace("== value(a) + value(b)\n{", "== value(a) + value(b) + 1\n{"));
    let (is_good, said) = p.dream(".", &["build", "src/main.dream", "--no-cache"]);
    assert!(!is_good && said.contains("E0701"), "{said}");
    assert_eq!(p.kept("."), Some(kept), "a build with errors keeps the file");
}

#[test]
fn what_renews_the_kept_state_beside_writes_no_records() {
    let p = Place::new("beside");
    p.write("dream.toml", "");
    p.write("src/main.dream", &(sums("first") + &calls("first", "")));
    p.built(".", &["--no-cache"]);
    let clean = p.kept(".").expect("the proofs are kept");
    p.built(".", &["--release"]);
    std::fs::remove_file(p.0.join(FILE)).unwrap();
    let state = std::fs::File::create_new(p.0.join("state")).unwrap();
    let beside = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "src/main.dream", "-o", "out", "--release"]).current_dir(std::env::temp_dir()).env("DREAM_PROJECT_LIES_AT", &p.0).env("DREAM_REFRESH", "success").stdin(state).status().unwrap();
    assert!(beside.success());
    assert!(p.kept(".").is_none(), "the process beside a build ends whenever it likes, so what it writes comes after what was done since");
    p.built(".", &[]);
    assert_eq!(p.kept("."), Some(clean), "a build finds what the one before it left beside");
}

fn files_below(folder: &Path) -> Vec<PathBuf> {
    let all = std::fs::read_dir(folder).map_or(vec![], |all| all.map(|e| e.unwrap().path()).collect());
    all.into_iter().flat_map(|p| if p.is_dir() { files_below(&p) } else { vec![p] }).collect()
}

#[test]
fn a_file_deleted_while_the_state_was_renewed_beside_is_written_again() {
    let p = Place::new("renewed");
    let cache = p.0.join("cache");
    p.write("dream.toml", "");
    let text = sums("first") + &calls("first", "");
    p.write("src/main.dream", &text);
    let dream = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
        c.args(["build", "src/main.dream", "-o", "out"]).current_dir(&p.0).env("XDG_CACHE_HOME", &cache).env("DREAM_WAITS_FOR_STD", "1");
        c
    };
    let settled = || states::wait_until_nobody_writes(&cache.join("dream/states"));
    assert!(dream().arg("--no-cache").status().unwrap().success(), "std is not prepared");
    std::fs::remove_file(p.0.join(FILE)).unwrap();
    assert!(dream().status().unwrap().success());
    settled();
    let clean = p.kept(".").expect("the proofs are kept");
    let states: Vec<PathBuf> = files_below(&cache).into_iter().filter(|p| p.extension().is_none() && p.file_name().unwrap().to_str().unwrap().starts_with("state-")).collect();
    let [state] = &states[..] else { panic!("{states:?}") };

    for is_gone in [false, true] {
        if is_gone {
            std::fs::remove_file(p.0.join(FILE)).unwrap();
        }
        let next = state.with_extension("next");
        let of_next = std::fs::File::options().read(true).write(true).create(true).truncate(false).open(&next).unwrap();
        assert!(dream().env("DREAM_REFRESH", "success").stdin(of_next).status().unwrap().success());
        assert!(!next.exists(), "the state beside takes the place of the one before");
        assert_eq!(p.kept(".").is_none(), is_gone, "what works beside writes no records");
        p.write("src/main.dream", &format!("{text}// {is_gone}\n"));
        assert!(dream().status().unwrap().success());
        assert_eq!(p.kept("."), Some(clean.clone()), "the build after it writes the file again");
        settled();
    }
}

#[test]
fn a_record_that_is_broken_or_gone_is_told_of_when_proofs_are_checked() {
    let p = Place::new("told");
    p.write("dream.toml", "");
    p.write("src/main.dream", &(sums("first") + &calls("first", "")));
    p.built(".", &["--release", "--no-cache"]);
    let kept = p.kept(".").expect("the proofs are kept");
    let checked = |kept: &str, all: bool| {
        p.write(FILE, kept);
        let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
        c.args(["check", "src/main.dream", "--release", "--no-cache", "--locked", "--check-proofs"]).current_dir(&p.0).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env_remove("DREAM_SEARCH_PROOFS");
        let o = if all { c.env("DREAM_SEARCH_PROOFS", "1") } else { &mut c }.output().unwrap();
        assert_eq!(p.kept(".").as_deref(), Some(kept), "`--check-proofs` writes nothing");
        let said = String::from_utf8(o.stderr).unwrap();
        assert!(o.status.success(), "{said}");
        said.lines().filter(|l| l.contains("were searched for")).map(str::to_owned).collect::<Vec<_>>()
    };
    assert_eq!(checked(&kept, false), [""; 0]);

    let line = kept.lines().find(|l| l.starts_with("main.add_7 ")).unwrap();
    let gone = checked(&kept.replace(&format!("{line}\n"), ""), false);
    assert!(gone.len() == 1 && gone[0].starts_with("note: 0 records ") && !gone[0].contains(" 0 proofs ") && gone[0].ends_with(": `main.add_7`"), "{gone:?}");

    let emptied = checked("", false);
    assert!(emptied.len() == 1 && emptied[0].starts_with("note: 0 records ") && emptied[0].ends_with(" more"), "{emptied:?}");

    let trail = line.rfind(' ').unwrap() + 1;
    for (at, digit) in [(4, "A"), (5, "A"), (6, "?")] {
        let mut broken = line.to_owned();
        assert_ne!(&broken[trail + at..=trail + at], digit);
        broken.replace_range(trail + at..=trail + at, digit);
        let told = checked(&kept.replace(line, &broken), false);
        assert!(told.len() == 1 && told[0].ends_with(": `main.add_7`"), "{line} became {broken}: {told:?}");
    }
    assert_eq!(checked(&kept.replace(line, "main.add_7 AA"), true), [""; 0], "a full search reads no record");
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

const WIDTHS: [&str; 2] = ["--target=x86_64-linux", "--target=wasm32-wasi"];

fn checked_std(p: &Place, target: &str, checks: bool) -> String {
    let args = ["check", "--release", "--no-cache", target, "std", "--check-proofs"];
    let args = if checks { &args[..] } else { &args[..5] };
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(&p.0).env_remove("DREAM_SEARCH_PROOFS").env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap();
    let said = String::from_utf8_lossy(&o.stderr).into_owned();
    assert!(o.status.code().is_some_and(|c| c < 2) && !said.contains("panicked"), "dream {args:?}: {said}");
    said
}

fn unfit_in_std(p: &Place) -> [usize; 2] {
    WIDTHS.map(|target| {
        let said = checked_std(p, target, true);
        said.lines().find_map(|l| l.strip_prefix("note: ")?.split_once(" records of `dream.proofs` did not fit")?.0.parse().ok()).unwrap_or(0)
    })
}

#[test]
fn the_records_of_std_fit_before_a_release() {
    let p = Place::new("records-of-std");
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    for file in std::fs::read_dir(&std).unwrap().map(|e| e.unwrap().path()).filter(|f| f.is_file()) {
        std::fs::create_dir_all(p.0.join("std")).unwrap();
        std::fs::copy(&file, p.0.join("std").join(file.file_name().unwrap())).unwrap();
    }
    let renew = || {
        WIDTHS.iter().for_each(|target| _ = checked_std(&p, target, false));
        WIDTHS.iter().for_each(|target| _ = checked_std(&p, target, true));
        p.kept("std").unwrap()
    };
    let recorded = p.kept("std").unwrap();
    let before = unfit_in_std(&p);
    if std::env::var_os("DREAM_RENEW_PROOFS").is_some() {
        p.write(&format!("std/{FILE}"), "");
    }
    renew();
    let renewed = renew();
    let after = unfit_in_std(&p);
    eprintln!("std/{FILE}: of {} records {before:?} do not fit for 64 and 32 bits, renewed {after:?}, which are not worth a change", recorded.lines().count());
    assert!(renew() == renewed, "records of std that were just written are written anew again");
    assert!(renewed.lines().count() * 10 > recorded.lines().count() * 9, "std/{FILE} lost records: {} instead of {}", renewed.lines().count(), recorded.lines().count());
    if std::env::var_os("DREAM_RENEW_PROOFS").is_some() {
        return std::fs::write(std.join(FILE), renewed).unwrap();
    }
    if std::env::var_os("DREAM_SEARCH_PROOFS").is_some() {
        assert!(recorded == renewed, "{before:?} records of std/{FILE} do not fit, so each release build of a user looks for these proofs again; DREAM_RENEW_PROOFS=1 cargo test -p dream --test proofs the_records_of_std writes them anew");
    }
}

#[test]
fn a_proof_is_found_that_goes_through_many_members_of_large_classes() {
    let p = Place::new("large-classes");
    let spineless = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/spineless");
    let text = |name: &str| std::fs::read_to_string(spineless.join(name)).unwrap();
    ["lanes.dream", "pool.dream", "batch.dream"].into_iter().for_each(|name| p.write(name, &text(name)));
    let turn = text("turn.dream");
    let parts: Vec<&str> = turn.split("\n\n").collect();
    let one = |name: &str| *parts.iter().find(|part| part.lines().next().unwrap().contains(&format!("fn {name}("))).unwrap();
    let head = "use batch.{is_batch, shown, Batch, FULL, ORDER, RANK, kind}\nuse pool.{REACH, a_place_fits, from, total, width}";
    p.write("main.dream", &[head, one("is_turned_in"), one("a_byte_is_seen"), one("the_order_is_written"), "fn main() {}\n"].join("\n\n"));
    p.succeeds("", &["check", "--release", "--no-cache", "--check-proofs", "main.dream"]);
}

fn pictures(n: usize) -> String {
    let one = |k: usize| format!("test \"number {k}\" {{\n    let (whole, dots, (x, y, w, h)) = both(7)\n    expect dots.len == (w * h) as usize\n    for v in 0..100i32 {{\n        for u in 0..120i32 {{\n            let one = whole[(v * 120 + u) as usize]\n            let is_in = u >= x && v >= y && u < x + w && v < y + h\n            let own = if is_in {{ dots[((v - y) * w + u - x) as usize] }} else {{ 0 }}\n            if own != one {{ panic(\"no\") }}\n        }}\n    }}\n}}\n\n");
    "fn both(n: usize) -> (Vec<u32>, Vec<u32>, (i32, i32, i32, i32))\n    needs Alloc\n{\n    let (whole, dots): (Vec<u32>, Vec<u32>) = ([1; n], [1; n])\n    (move whole, move dots, (n as i32, n as i32 / 3, n as i32 / 64, n as i32 / 32))\n}\n\n".to_owned() + &(0..n).map(one).collect::<String>()
}

#[test]
fn every_command_says_the_same_along_the_records_of_every_other() {
    const MANY: usize = 4;
    let writers: [&[&str]; 6] = [&["check"], &["check", "-O"], &["test", "--no-run", "-O"], &["build", "--small"], &["check", "--check-proofs"], &["check", "-O", "--check-proofs"]];
    let readers: [&[&str]; 5] = [&["check"], &["check", "-O"], &["check", "--check-proofs"], &["check", "-O", "--check-proofs"], &["build", "-O"]];
    let wrong = ["", "\nfn first_of(all: [u32]) -> u32\n    ensures result == 0\n{\n    if all.len == 0 { 0 } else { all[0] }\n}\n"];
    let mut records: Vec<String> = vec![];
    for (what, more) in ["all right", "one function is wrong"].into_iter().zip(wrong) {
        let p = Place::new(&format!("table-{}", more.is_empty()));
        p.write("dream.toml", "[package]\nname = \"small\"\nversion = \"0.1.0\"\n");
        let used = if more.is_empty() { "0" } else { "first_of([1])" };
        p.write("src/main.dream", &(sums("first") + &pictures(MANY) + "fn main() needs Out { Out.println(\"{" + used + "}\") }\n" + more));
        let run = |args: &[&str], kept: Option<&str>| {
            let _ = std::fs::remove_file(p.0.join(FILE));
            kept.into_iter().for_each(|k| p.write(FILE, k));
            let output = if args[0] == "build" { &["-o", "out"][..] } else { &[] };
            let (is_good, said) = p.dream(".", &[args, output, &["--no-cache", "src/main.dream"]].concat());
            let told = said.lines().filter(|l| !l.starts_with("note: ") && !l.trim_start().starts_with("lexed") && !l.contains(" ms")).map(|l| l.to_owned() + "\n").collect::<String>();
            ((is_good, told), p.kept("."))
        };
        let alone = readers.map(|r| run(r, None).0);
        assert!(alone.iter().all(|a| a.0 == more.is_empty() && !a.1.contains("E0712")), "{alone:?}");
        if more.is_empty() {
            records = writers.iter().filter_map(|w| run(w, None).1).collect();
            assert!(records.len() >= 4, "only {} commands kept records", records.len());
        }
        for (r, alone) in readers.iter().zip(&alone) {
            for kept in &records {
                let (first, after) = run(r, Some(kept));
                let (again, _) = run(r, after.as_deref());
                assert!(first == *alone && again == *alone, "{what}: {r:?} along\n{kept}{first:?}\nthen {again:?}\nwithout any {alone:?}");
            }
        }
        let checks: &[&str] = &["check", "-O", "--check-proofs"];
        let better = run(checks, Some(&records[0])).1.unwrap();
        assert!(better.lines().filter(|l| l.contains(" checked ")).count() >= FUNCTIONS + MANY, "{what}: the better records are written: {better}");
        let settled = run(checks, Some(&better)).1.unwrap();
        assert!(settled.len() <= better.len(), "{what}: what the search did not need goes: {settled}");
        assert_eq!(run(checks, Some(&settled)).1.unwrap(), settled, "{what}: and then they stay");
    }
}
