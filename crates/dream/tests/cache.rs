#[path = "common/states.rs"]
#[allow(dead_code)]
mod states;
#[cfg(unix)]
#[path = "common/ended.rs"]
mod ended;

use dream_base::par::par_for;
use dream_interp::fuzz::{Config, generate, mutate};
use dream_ir::Module;
#[cfg(unix)]
use ended::{KILL, Started};
use std::path::{Path, PathBuf};
use std::process::Command;

const GIVES_UP_AFTER: u64 = 600;
const OWN: &str = if cfg!(target_arch = "aarch64") { "--target=aarch64-macos" } else { "--target=x86_64-linux" };

const SETTLED: std::time::Duration = std::time::Duration::from_millis(50);

struct Bench {
    dir: PathBuf,
    mode: &'static str,
    target: &'static str,
}

impl Bench {
    fn compile(&self, module: &str, options: &[&str]) -> Vec<u8> {
        let source = self.dir.join("module.ir");
        let output = self.dir.join("program");
        std::fs::write(&source, module).unwrap();
        let _ = std::fs::remove_file(&output);
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).arg("ir").arg(&source).args([self.mode, self.target]).args(options).arg("-o").arg(&output).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        std::fs::read(&output).unwrap()
    }
}

fn exported(mut m: Module, entry: dream_ir::FuncId) -> Module {
    m.entry = Some(entry);
    for id in m.bodies.ids() {
        m.decls[id].attrs.export = true;
        m.decls[id].attrs.scalar = false;
        if let Some(f) = &mut m.bodies[id] {
            f.attrs.export = true;
            f.attrs.scalar = false;
        }
    }
    m
}

#[test]
fn cached_builds_are_byte_identical_to_clean_ones() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache");
    let _ = std::fs::remove_dir_all(&root);
    par_for(48, 1, |i| {
        let seed = i as u64;
        let bench = Bench { dir: root.join(i.to_string()), mode: ["--opt", "--opt", "--fast"][i % 3], target: OWN };
        std::fs::create_dir_all(&bench.dir).unwrap();
        let cache = format!("--cache={}", bench.dir.join("store").display());
        let case = generate(seed, &Config { functions: 8, shuffle_blocks: false, digests: false, ..Config::varied(seed) });
        let original = exported(case.module, case.entry);
        let mut edited = original.clone();
        mutate(seed, &mut edited);
        let original = original.to_string();
        let renumbered = format!("global $first align 1 x01\nfunc @first() export {{\nb0:\n  ret\n}}\n{original}");
        for module in [&original, &original, &edited.to_string(), &renumbered, &original] {
            let clean = bench.compile(module, &["--no-cache"]);
            assert!(bench.compile(module, &[&cache]) == clean, "seed {seed} {}", bench.mode);
        }
        std::fs::remove_dir_all(&bench.dir).unwrap();
    });
}

#[test]
fn code_for_one_cpu_is_never_used_for_another() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cpus");
    let _ = std::fs::remove_dir_all(&root);
    let bench = Bench { dir: root.clone(), mode: "--opt", target: "--target=x86_64-linux" };
    std::fs::create_dir_all(&root).unwrap();
    let cache = format!("--cache={}", root.join("store").display());
    let module = include_str!("../../codegen/examples/kernels/kernels.ir").replacen("func @dot_i32", "func @main() export {\nb0:\n  ret\n}\nfunc @dot_i32", 1) + "\nentry @main\n";
    let cpus = ["--cpu=x86-64-v3", "--cpu=znver4", "--cpu=skylake", "--cpu=znver4", "--cpu=x86-64-v3"];
    let images = cpus.map(|cpu| {
        let clean = bench.compile(&module, &[cpu, "--no-cache"]);
        assert!(bench.compile(&module, &[cpu, &cache]) == clean, "{cpu}");
        clean
    });
    assert!(images[0] != images[1] && images[1] != images[2]);
    std::fs::remove_dir_all(&root).unwrap();
}

#[test]
fn a_changed_ledger_or_proof_option_is_never_answered_by_an_earlier_build() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ledger");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("main.dream");
    let ledger = dir.join("dream.assume");
    std::fs::write(&source, "fn half(n: i64) -> i64 {\n    assume n >= 0\n    n / 2\n}\n\nfn main() needs Out {\n    Out.println(\"{half(4)}\")\n}\n").unwrap();
    let build = |options: &[&str]| {
        std::thread::sleep(std::time::Duration::from_millis(40));
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).arg("build").arg(&source).args(options).arg("--time").arg("-o").arg(dir.join("program")).output().unwrap();
        let text = String::from_utf8_lossy(&run.stderr).into_owned();
        (run.status.success(), text.contains("prove"), text)
    };
    let (accepted, _, text) = build(&["--accept-assume"]);
    assert!(accepted && ledger.is_file(), "{text}");
    let recorded = std::fs::read_to_string(&ledger).unwrap();
    assert!(build(&[]).0);
    let (accepted, compiled, _) = build(&[]);
    assert!(accepted && !compiled, "an unchanged program is compiled again");
    let (accepted, compiled, _) = build(&["--check-proofs"]);
    assert!(accepted && compiled, "proofs that were asked for were not checked");
    std::fs::remove_file(&ledger).unwrap();
    let (accepted, _, text) = build(&[]);
    assert!(!accepted && text.contains("E0709"), "{text}");
    std::fs::write(&ledger, recorded).unwrap();
    assert!(build(&[]).0);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn an_answer_is_only_repeated_for_the_same_question_while_all_that_was_written_is_there() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cache-questions");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let run = |args: &[&str]| {
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(&dir).env("DREAM_WAITS_FOR_STD", "1").env("NO_COLOR", "1").output().unwrap();
        assert!(run.status.success(), "{args:?}\n{}", String::from_utf8_lossy(&run.stderr));
        String::from_utf8(run.stderr).unwrap()
    };
    let write = |text: &str| {
        std::fs::write(dir.join("main.dream"), text).unwrap();
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    write("fn main() {\n    provide Alloc = Heap {}\n    var names = Vec.new()\n    names.push(\"a\".to_string())\n    let emptied: move fn(mut Vec<String>) = move |mut v: Vec<String>| v.clear()\n    emptied(mut names)\n}\n");
    for _ in 0..2 {
        assert!(!run(&["check", "main.dream"]).contains("W0526"));
        assert!(run(&["check", "main.dream", "--leaks"]).contains("W0526"));
    }
    let of_json = |body: &str| format!("use std.json.{{Value, parse}}\n\n@derive(Json)\nstruct Row {{ name: str }}\n\n@derive(Json)\nstruct Kept {{ name: String }}\n\nfn main()\n    needs Out\n{{\n    provide Alloc = Heap {{}}\n    let text = \"\\{{\\\"name\\\": \\\"a\\\\nb\\\"\\}}\"\n    {body}\n}}\n");
    let bodies = [
        ("let r = parse<Row>(text) else { return }\n    Out.println(r.name)", 2),
        ("let r = parse<Kept>(text) else { return }\n    Out.println(r.name)", 0),
        ("Out.println(str.from_utf8_lossy([0xffu8, 97]))", 1),
        ("let v = Value.parse(text) else { return }\n    let n = v.get(\"name\") else { return }\n    if n.as_str() is Some(t) { Out.println(t) }", 1),
        ("let v = Value.parse(text) else { return }\n    let n = v.get(\"name\") else { return }\n    Out.println(n.clone().to_json())", 2),
        ("let v = Value.parse(text) else { return }\n    Out.println(v.clone().to_json())", 2),
        ("let v = Value.parse(\"\\\"a\\\\nb\\\"\") else { return }\n    if v is Value.Text(t) { Out.println(t) }", 1),
        ("let v = parse<String>(\"\\\"a\\\\nb\\\"\") else { return }\n    Out.println(v)", 0),
    ];
    for (body, count) in bodies {
        write(&of_json(body));
        assert!(run(&["check", "main.dream", "--leaks"]).matches("W0526").count() == count, "{body}");
    }
    write("fn main() needs Out { Out.println(\"page\") }\n");
    let made = ["page.wasm", "page.js", "page.d.ts", "page.wasm.map"].map(|f| dir.join(f));
    let build = || _ = run(&["build", "main.dream", "--target=wasm32-web", "-o", "page.wasm"]);
    build();
    let first = made.each_ref().map(|f| std::fs::read(f).unwrap());
    for f in &made {
        std::fs::remove_file(f).unwrap();
        build();
        assert!(made.each_ref().map(|f| std::fs::read(f).ok()) == first.each_ref().map(|f| Some(f.clone())), "{}", f.display());
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

const PIECES: usize = 40;

fn pieces(changed: usize, by: u64) -> String {
    let one = |i: usize| format!("fn piece_{i}(n: u64) -> u64 {{\n    var sum = {}u64\n    for k in 0..n % 1000 {{ sum = sum % 1000003 * {} + k }}\n    sum\n}}\n", if i == changed { by } else { 0 }, i + 3);
    let calls: String = (0..PIECES).map(|i| format!("    sum = sum % 1000003 + piece_{i}(n + {i})\n")).collect();
    format!("{}fn main() needs Out {{\n    var sum = 0u64\n    let n = 77u64\n{calls}    Out.println(\"{{sum}}\")\n}}\n", (0..PIECES).map(one).collect::<String>())
}

fn write_over(file: &Path, bytes: &[u8]) {
    const IS_MAPPED_BY_A_PROCESS: i32 = 1224;
    let began = std::time::Instant::now();
    while let Err(e) = std::fs::write(file, bytes) {
        assert!(cfg!(windows) && e.raw_os_error() == Some(IS_MAPPED_BY_A_PROCESS) && began.elapsed().as_secs() < GIVES_UP_AFTER, "{}: {e}", file.display());
        std::thread::sleep(SETTLED / 10);
    }
}

struct Trees {
    root: PathBuf,
}

impl Trees {
    fn new(name: &str) -> Trees {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = std::fs::remove_dir_all(&root);
        Trees { root }
    }
    fn write(&self, tree: &str, text: &str) {
        std::fs::create_dir_all(self.root.join(tree)).unwrap();
        write_over(&self.root.join(tree).join("main.dream"), text.as_bytes());
    }
    fn build(&self, tree: &str, how: &[&str]) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
        c.args(["build", "main.dream", "-o", "program"]).args(how).current_dir(self.root.join(tree)).env("XDG_CACHE_HOME", self.root.join("cache"));
        c
    }
    fn built(&self, tree: &str, how: &[&str]) -> (Vec<u8>, String) {
        let run = self.build(tree, how).output().unwrap();
        let said = String::from_utf8_lossy(&run.stderr).into_owned();
        assert!(run.status.success(), "{tree} {how:?}: {said}");
        (std::fs::read(self.root.join(tree).join("program")).unwrap(), said)
    }
    fn folder_of_states(&self, tree: &str) -> Option<PathBuf> {
        let written = |path: &str| path.replace('\\', "/").trim_start_matches("//?/").to_owned();
        let place = written(self.root.join(tree).to_str().unwrap());
        std::fs::read_dir(self.root.join("cache/dream/states")).ok()?.map(|e| e.unwrap().path()).find(|f| std::fs::read_to_string(f.join("of")).is_ok_and(|p| written(&p) == place))
    }
    fn states(&self, tree: &str) -> Vec<PathBuf> {
        let all = self.folder_of_states(tree).into_iter().flat_map(|f| std::fs::read_dir(f).unwrap()).map(|e| e.unwrap().path());
        all.filter(|p| p.file_name().unwrap().to_str().unwrap().starts_with("state-")).collect()
    }
    fn keep_a_state(&self, tree: &str, how: &[&str], text: impl Fn(u64) -> String) {
        let began = std::time::Instant::now();
        for change in 0.. {
            self.write(tree, &text(change));
            self.built(tree, how);
            if !self.states(tree).is_empty() {
                break;
            }
            assert!(began.elapsed().as_secs() < GIVES_UP_AFTER, "no build of {tree} keeps a state");
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
        states::wait_until_nobody_writes(&self.root.join("cache/dream/states"));
    }
    fn store(&self) -> PathBuf {
        let all: Vec<PathBuf> = std::fs::read_dir(self.root.join("cache/dream/store")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_none()).collect();
        assert_eq!(all.len(), 1, "one compiler has one store: {all:?}");
        all.into_iter().next().unwrap()
    }
    fn size(&self) -> u64 {
        std::fs::metadata(self.store()).unwrap().len()
    }
}

#[test]
fn what_one_tree_has_built_another_does_not_build_again() {
    let t = Trees::new("two-trees");
    let text = pieces(0, 1);
    ["one", "two", "three"].iter().for_each(|tree| t.write(tree, &text));
    let first = t.built("one", &["--release"]).0;
    let after_the_first = t.size();
    assert!(!t.root.join("one/.dream/store").exists());
    assert!(t.built("two", &["--release"]).0 == first);
    let of_the_second = t.size() - after_the_first;
    assert!(of_the_second * 10 < after_the_first, "the first tree keeps {after_the_first} bytes, the second {of_the_second} more");
    assert!(t.built("three", &["--release", "--no-cache"]).0 == first);
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
fn shaders_of_every_target_come_from_the_store_as_a_clean_build_makes_them() {
    let text = include_str!("data/with_shaders.dream");
    let edited = text.replace("x * 0.5", "x * 0.25");
    let targets = ["x86_64-linux", "x86_64-windows", "aarch64-macos", "wasm32-web"];
    par_for(targets.len(), 1, |i| {
        let t = Trees::new(&format!("shaders-{}", targets[i]));
        let how = ["--release", &format!("--target={}", targets[i])];
        let clean = [how[0], how[1], "--no-cache"];
        for (k, text) in [text, &edited, text].iter().enumerate() {
            t.write("clean", text);
            let right = t.built("clean", &clean).0;
            for tree in ["one".to_owned(), format!("tree{k}")] {
                t.write(&tree, text);
                assert!(t.built(&tree, &how).0 == right, "{} {k} {tree}", targets[i]);
            }
            states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        }
        let _ = std::fs::remove_dir_all(&t.root);
    });
}

#[test]
fn two_trees_that_build_at_once_from_one_store_never_mix() {
    let t = Trees::new("trees-at-once");
    let trees: Vec<String> = (0..6).map(|i| format!("tree{i}")).collect();
    for round in 0..4 {
        std::thread::scope(|scope| {
            for (i, tree) in trees.iter().enumerate() {
                let t = &t;
                scope.spawn(move || {
                    t.write(tree, &pieces(round * 3 + i % 3, (round + i / 2) as u64));
                    let how = if i % 2 == 0 { "--release" } else { "--debug" };
                    let kept = t.built(tree, &[how]).0;
                    assert!(kept == t.built(tree, &[how, "--no-cache"]).0, "round {round} of {tree}");
                });
            }
        });
    }
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
fn a_build_that_is_stopped_in_the_middle_leaves_nothing_wrong_to_others() {
    let t = Trees::new("stopped");
    for round in 0..24 {
        let text = pieces(round % PIECES, round as u64 + 1);
        ["stopped", "whole"].iter().for_each(|tree| t.write(tree, &text));
        let mut child = t.build("stopped", &["--release"]).stderr(std::process::Stdio::null()).spawn().unwrap();
        std::thread::sleep(std::time::Duration::from_millis(round as u64 * 5));
        let _ = child.kill();
        child.wait().unwrap();
        if round % 3 == 2 {
            assert!(t.built("whole", &["--release"]).0 == t.built("whole", &["--release", "--no-cache"]).0, "round {round}");
        }
    }
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(target_os = "linux")]
#[test]
fn a_new_tree_begins_with_the_state_of_another_and_keeps_one_when_it_is_edited() {
    let t = Trees::new("begun-elsewhere");
    let settled = || states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    let description = "[dependencies]\npart = { path = \"part\" }\n";
    let of_part = "[package]\nname = \"part\"\nversion = \"1.0.0\"\n";
    let main = |by: u32| format!("use aside\nuse part.piece\nuse part.inner\n\nfn main() needs Out {{ Out.println(\"{{piece({by})}} {{aside.note()}} {{inner()}}\") }}\n");
    let reads = |name: &str, file: &str| format!("pub fn {name}() -> str {{ file_text! {{ \"{file}\" }} }}\n");
    let part = |by: u32| format!("pub fn piece(n: u32) -> u32 {{ n % 1000 + {by} }}\n\npub fn other(n: u32) -> u32 {{ piece(n) }}\n{}", reads("inner", "note.txt"));
    let write = |tree: &str, file: &str, text: &str| {
        let at = t.root.join(tree).join(file);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    };
    let notes = ["note.txt", "other.txt", "part/note.txt"].map(|file| (file, file));
    let fill = |tree: &str| notes.iter().chain(&[("dream.toml", description), ("part/dream.toml", of_part), ("part/src/part.dream", &part(1)), ("aside.dream", &reads("note", "note.txt")), ("main.dream", &main(1))]).for_each(|(file, text)| write(tree, file, text));
    let is_begun = |tree: &str, how: &str| {
        let (made, said) = t.built(tree, &[how, "--time"]);
        assert!(made == t.built(tree, &[how, "--no-cache"]).0, "{tree} {how}");
        said.contains("\ncompare ")
    };
    for how in ["--debug", "--release"] {
        let [first, same, edited, later, other, noted, part_noted, reader] = ["first", "same", "edited", "later", "other", "noted", "part-noted", "reader"].map(|name| format!("{name}{how}"));
        let begun = |tree: &str| {
            std::thread::sleep(SETTLED);
            let is_begun = is_begun(tree, how);
            settled();
            (is_begun, t.states(tree).len())
        };
        [&first, &same, &edited, &later, &other, &noted, &part_noted, &reader].iter().for_each(|tree| fill(tree));
        write(&edited, "part/src/part.dream", &part(2));
        write(&other, "main.dream", &main(2));
        write(&noted, "note.txt", "another note");
        write(&part_noted, "part/note.txt", "another note");
        write(&reader, "aside.dream", &reads("note", "other.txt"));
        assert_eq!(begun(&first), (false, 1), "{how}: nothing is there to begin with");
        assert_eq!([begun(&same), begun(&same)], [(true, 0); 2], "{how}: an equal tree keeps nothing");
        std::fs::remove_dir_all(t.root.join(&first)).unwrap();
        assert_eq!(begun(&later), (true, 0), "{how}: what a tree left that is gone serves others for a day");
        assert_eq!(begun(&edited), (true, 1), "{how}: a tree somebody works on has a state of its own");
        write(&edited, "part/src/part.dream", &part(3));
        assert_eq!(begun(&edited), (true, 1), "{how}: and goes on with it");
        assert_eq!(begun(&other), (false, 1), "{how}: a program that begins otherwise is not taken for the same one");
        assert_eq!([begun(&noted), begun(&part_noted)], [(false, 1); 2], "{how}: a file that was read while compiling holds something else here");
        assert_eq!(begun(&reader).1, 1, "{how}: a file is read from this tree");
    }
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(target_os = "linux")]
#[test]
fn states_of_all_projects_have_one_limit_and_go_with_their_project() {
    const WEEK: std::time::Duration = std::time::Duration::from_secs(7 * 24 * 60 * 60 + 60);
    let t = Trees::new("states-of-all");
    let names = ["gone", "old", "used", "last"];
    names.iter().enumerate().for_each(|(i, tree)| t.write(tree, &pieces(i, 5)));
    let settled = || states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    for tree in &names[..3] {
        t.built(tree, &["--debug"]);
        settled();
        assert_eq!(t.states(tree).len(), 1);
        assert!(!t.root.join(tree).join(".dream").exists());
    }
    let age = |path: &Path| std::fs::File::open(path).unwrap().set_modified(std::time::SystemTime::now() - WEEK).unwrap();
    ["old", "used"].iter().for_each(|tree| t.states(tree).iter().for_each(|s| age(s)));
    let left_by_others = t.root.join("last/.dream");
    std::fs::create_dir_all(&left_by_others).unwrap();
    for (name, is_old) in [("state-0123456789abcdef", true), ("store", true), ("state-fedcba9876543210", false), ("notes", true)] {
        std::fs::write(left_by_others.join(name), "x").unwrap();
        if is_old {
            age(&left_by_others.join(name));
        }
    }
    t.write("used", &pieces(3, 6));
    t.built("used", &["--debug"]);
    std::fs::remove_dir_all(t.root.join("gone")).unwrap();
    t.built("last", &["--debug"]);
    settled();
    assert_eq!(names.map(|tree| t.states(tree).len()), [1, 0, 1, 1]);
    std::fs::write(t.folder_of_states("used").unwrap().join("state-of-another-boot"), "x").unwrap();
    ["gone", "used"].iter().flat_map(|tree| t.states(tree)).for_each(|s| std::fs::File::open(s).unwrap().set_modified(std::time::SystemTime::now() - WEEK / 3).unwrap());
    t.write("last", &pieces(3, 7));
    t.states("last").iter().for_each(|s| std::fs::remove_file(s).unwrap());
    t.built("last", &["--debug"]);
    settled();
    assert_eq!(names.map(|tree| t.states(tree).len()), [0, 0, 1, 1]);
    assert!(t.folder_of_states("gone").is_none());
    let mut left: Vec<String> = std::fs::read_dir(&left_by_others).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    left.sort();
    assert_eq!(left, ["notes", "state-fedcba9876543210"]);
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
fn clean_says_what_there_was_and_deletes_no_more_than_was_asked() {
    let t = Trees::new("cleaned-for-the-user");
    ["one", "two"].iter().enumerate().for_each(|(i, tree)| t.write(tree, &pieces(i, 2)));
    let clean = |more: &[&str]| {
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).arg("clean").args(more).current_dir(&t.root).env("XDG_CACHE_HOME", t.root.join("cache")).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8(o.stdout).unwrap()
    };
    assert!(t.build("one", &["--no-cache"]).env("DREAM_WAITS_FOR_STD", "1").status().unwrap().success(), "std is not prepared");
    ["one", "two"].iter().for_each(|tree| _ = t.built(tree, &["--debug"]));
    states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    let kept = std::fs::metadata(&t.states("one")[0]).unwrap().len();
    let said = clean(&["one"]);
    assert!(said.contains(&format!("states of earlier builds, {:.1} KB (packed ", kept as f64 / 1e3)) && said.contains("`dream clean --all`"), "{said}");
    assert_eq!([t.states("one").len(), t.states("two").len()], [0, 1]);
    assert!(clean(&["one"]).contains("states of earlier builds, 0 bytes"));
    std::fs::write(t.root.join("cache/dream/notes"), "precious").unwrap();
    assert!(!clean(&["two", "--all"]).contains("`dream clean --all`"));
    let left: Vec<_> = std::fs::read_dir(t.root.join("cache/dream")).unwrap().map(|e| e.unwrap().file_name()).collect();
    assert_eq!(left, ["notes"]);
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(unix)]
#[test]
fn clean_beside_a_process_that_still_writes_leaves_nothing_behind() {
    const ROUNDS: usize = 12;
    let t = Trees::new("cleaned-beside-a-writer");
    let mut beside_a_writer = 0;
    for round in 0..ROUNDS {
        t.write("tree", &pieces(round, 2));
        t.built("tree", &["--debug"]);
        let written: Vec<std::fs::File> = t.states("tree").iter().filter_map(|s| std::fs::File::open(s).ok()).collect();
        beside_a_writer += written.iter().any(|f| f.try_lock_shared().is_err()) as usize;
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["clean", "tree"]).current_dir(&t.root).env("XDG_CACHE_HOME", t.root.join("cache")).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        written.iter().for_each(|f| f.lock_shared().unwrap());
        drop(written);
        states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        assert!(t.folder_of_states("tree").is_none(), "round {round}: {:?}", t.states("tree"));
    }
    println!("{beside_a_writer} of {ROUNDS} times the state was still written");
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(target_os = "linux")]
#[test]
fn both_modes_keep_what_is_the_same_once_and_a_front_that_is_damaged_is_never_believed() {
    let t = Trees::new("one-front");
    let settled = || states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    let fronts = || -> Vec<PathBuf> {
        let all = std::fs::read_dir(t.folder_of_states("tree").unwrap()).unwrap().map(|e| e.unwrap().path());
        all.filter(|p| p.file_name().unwrap().to_str().unwrap().starts_with("front-")).collect()
    };
    let kept = || -> u64 { t.states("tree").iter().chain(&fronts()).map(|p| std::fs::metadata(p).unwrap().len()).sum() };
    let build = |how: &str, by: u64| {
        let text = pieces(3, by);
        if std::fs::read_to_string(t.root.join("tree/main.dream")).ok().as_ref() != Some(&text) {
            t.write("tree", &text);
            std::thread::sleep(SETTLED);
        }
        let run = t.build("tree", &[how, "--time"]).env("DREAM_SHARES", "always").output().unwrap();
        let said = String::from_utf8_lossy(&run.stderr).into_owned();
        assert!(run.status.success(), "{how}: {said}");
        let made = std::fs::read(t.root.join("tree/program")).unwrap();
        assert!(made == t.built("tree", &[how, "--no-cache"]).0, "{how} {by}");
        settled();
        said.contains("\ncompare ")
    };
    let damages: [(&str, &dyn Fn(&Path)); 4] = [
        ("gone", &|p| std::fs::remove_file(p).unwrap()),
        ("cut", &|p| std::fs::File::options().write(true).open(p).unwrap().set_len(std::fs::metadata(p).unwrap().len() / 2).unwrap()),
        ("empty", &|p| std::fs::write(p, "").unwrap()),
        ("changed", &|p| {
            let mut bytes = std::fs::read(p).unwrap();
            let len = bytes.len();
            bytes[4096..len / 2].iter_mut().for_each(|b| *b ^= 0x55);
            std::fs::write(p, bytes).unwrap();
        }),
    ];
    t.write("tree", &pieces(3, 0));
    assert!(t.build("tree", &["--no-cache"]).env("DREAM_WAITS_FOR_STD", "1").status().unwrap().success(), "std is not prepared");
    let mut by = 0;
    for [one, other] in [["--debug", "--release"], ["--release", "--debug"]] {
        for (name, damage) in &damages {
            by += 1;
            let _ = std::fs::remove_dir_all(t.root.join("cache/dream/states"));
            assert!(!build(one, by) && fronts().is_empty(), "{one}: nothing is there to begin with");
            let alone = kept();
            assert!(build(other, by), "{other} begins from what {one} left");
            assert_eq!((fronts().len(), t.states("tree").len()), (1, 2));
            println!("{one} keeps {alone} bytes, with {other} it is {}", kept());
            by += 1;
            assert!(build(one, by) && build(other, by), "both go on from their own");
            damage(&fronts()[0]);
            by += 1;
            assert_eq!([build(one, by), build(other, by)], [false, *name != "changed"], "{name}: one begins from nothing, the other from what one left if nothing of its own seemed whole");
            by += 1;
            assert!(build(one, by) && build(other, by), "{name}: and leaves a whole state");
        }
    }
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(unix)]
#[test]
fn a_state_that_is_packed_again_beside_a_build_is_never_a_wrong_one() {
    use std::os::unix::process::CommandExt;
    const ROUNDS: usize = 24;
    let t = Trees::new("packed-again");
    std::thread::scope(|scope| {
        for (i, how) in ["--debug", "--release", "--debug", "--release"].into_iter().enumerate() {
            let t = &t;
            scope.spawn(move || {
                let tree = format!("tree{i}");
                for round in 0..ROUNDS {
                    t.write(&tree, &pieces(round * 7 % PIECES, (round + ROUNDS * i) as u64 + 1));
                    if round % 8 == 0 {
                        t.states(&tree).iter().for_each(|s| _ = std::fs::remove_file(s));
                    }
                    let mut build = t.build(&tree, &[how]).process_group(0).stderr(std::process::Stdio::null()).spawn().unwrap();
                    let group = Started::group_of(&build);
                    assert!(build.wait().unwrap().success(), "round {round} of {tree}");
                    let kept = std::fs::read(t.root.join(&tree).join("program")).unwrap();
                    std::thread::sleep(std::time::Duration::from_millis((round * 11 % ROUNDS) as u64 * 4));
                    if i >= 2 {
                        group.tell(KILL);
                    }
                    assert!(kept == t.built(&tree, &[how, "--no-cache"]).0, "round {round} of {tree}");
                }
            });
        }
    });
    let began = std::time::Instant::now();
    while began.elapsed().as_secs() < GIVES_UP_AFTER && ["tree0", "tree1"].iter().any(|tree| t.states(tree).len() != 1) {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    ["tree0", "tree1"].iter().for_each(|tree| assert_eq!(t.states(tree).len(), 1, "{:?}", t.states(tree)));
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(target_os = "linux")]
#[test]
fn what_goes_on_at_the_lowest_priority_does_not_stand_in_the_project() {
    const LEAST: &str = "19";
    let t = Trees::new("left-alone");
    let compiler = std::fs::canonicalize(env!("CARGO_BIN_EXE_dream")).unwrap();
    let is_over = std::sync::atomic::AtomicBool::new(false);
    let places = std::thread::scope(|scope| {
        let looks = scope.spawn(|| {
            let mut places = std::collections::BTreeSet::new();
            while !is_over.load(std::sync::atomic::Ordering::Relaxed) {
                for process in std::fs::read_dir("/proc").unwrap().flatten().map(|e| e.path()).filter(|p| p.join("exe").read_link().is_ok_and(|e| e == compiler)) {
                    let gives_way = std::fs::read_to_string(process.join("stat")).is_ok_and(|s| s.rsplit(')').next().unwrap().split_whitespace().nth(16) == Some(LEAST));
                    if gives_way && let Ok(place) = process.join("cwd").read_link() && let Ok(own) = place.strip_prefix(&t.root) {
                        places.insert(own.to_owned());
                    }
                }
            }
            places
        });
        let began = std::time::Instant::now();
        for change in 0.. {
            t.write("first", &pieces(0, change));
            t.built("first", &["--debug"]);
            if !t.states("first").is_empty() || began.elapsed().as_secs() > GIVES_UP_AFTER {
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(100));
        }
        for round in 0..12 {
            let tree = format!("tree{round}");
            t.write(&tree, &pieces(round % PIECES, 1));
            t.built(&tree, &[["--debug", "--release"][round % 2]]);
            t.write(&tree, &pieces(round % PIECES, 2));
            assert!(t.build(&tree, &[["--debug", "--release"][round % 2]]).env("DREAM_REFRESH", "always").status().unwrap().success());
            let began = std::time::Instant::now();
            while began.elapsed().as_secs() < GIVES_UP_AFTER && t.states(&tree).len() != 1 {
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        }
        states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        is_over.store(true, std::sync::atomic::Ordering::Relaxed);
        looks.join().unwrap()
    });
    assert!(!places.is_empty() || !dream_base::kept::reads_in_parts(), "nobody was seen that packs a state");
    assert!(places.iter().all(|p| p.starts_with("cache")), "{places:?}");
    let _ = std::fs::remove_dir_all(&t.root);
}

#[cfg(target_os = "linux")]
#[test]
fn a_state_with_its_name_is_free_while_its_helper_still_works_on() {
    use std::os::unix::fs::MetadataExt;
    const ROUNDS: usize = 40;
    let t = Trees::new("free-at-once");
    let large = |change: usize| (0..12).map(|i| pieces(0, change as u64).replace("piece_", &format!("piece_{i}_")).replace("fn main()", &format!("fn main_{i}()"))).collect::<String>() + &format!("fn main() needs Out {{\n{}}}\n", (0..12).map(|i| format!("    main_{i}()\n")).collect::<String>());
    let holds = |state: &Path| {
        let processes = std::fs::read_dir("/proc").unwrap().flatten().filter(|p| p.file_name().to_str().is_some_and(|n| n.parse::<u32>().is_ok_and(|n| n != std::process::id())));
        processes.filter_map(|p| std::fs::read_dir(p.path().join("fd")).ok()).flatten().flatten().any(|f| f.path().read_link().is_ok_and(|f| f == *state))
    };
    let next = || t.states("one").into_iter().find(|p| p.extension().is_some_and(|x| x == "next"));
    let state = || t.states("one").into_iter().find(|p| p.extension().is_none());
    t.keep_a_state("one", &["--debug"], |change| large(change as usize + ROUNDS + 2));
    let (mut lived, mut was_free) = (0, 0);
    for round in 0..ROUNDS {
        let old = std::fs::File::open(state().unwrap()).unwrap();
        let before = old.metadata().unwrap().ino();
        t.write("one", &large(round + 2));
        assert!(t.build("one", &["--debug"]).env("DREAM_REFRESH", "always").status().unwrap().success());
        let began = std::time::Instant::now();
        while next().is_some() || state().is_none_or(|s| std::fs::metadata(s).is_ok_and(|m| m.ino() == before)) {
            assert!(began.elapsed().as_secs() < GIVES_UP_AFTER, "no new state came");
            std::thread::yield_now();
        }
        let state = state().unwrap();
        let file = std::fs::File::open(&state).unwrap();
        let mut is_seen = false;
        while holds(&state) {
            is_seen = true;
            let is_free = file.try_lock_shared().is_ok();
            let _ = file.unlock();
            if is_free && holds(&state) {
                was_free += 1;
                break;
            }
        }
        lived += is_seen as usize;
        drop((old, file));
        states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        if was_free > 2 {
            break;
        }
    }
    let _ = std::fs::remove_dir_all(&t.root);
    assert!(lived > 0, "no helper was seen that works on beside its state");
    assert!(was_free > 0, "{lived} helpers were seen beside their state, and each kept it locked to its end");
}

#[test]
fn a_helper_that_makes_no_state_leaves_no_file_behind_and_none_of_another_is_touched() {
    let t = Trees::new("nothing-left");
    t.keep_a_state("one", &["--debug"], |change| pieces(0, change + 9));
    let state = t.states("one").into_iter().find(|p| p.extension().is_none()).unwrap();
    let next = state.with_extension("next");
    let place = || std::fs::File::options().read(true).write(true).create(true).truncate(false).open(&next).unwrap();
    let help = |text: &str, file: std::fs::File| {
        t.write("one", text);
        assert!(t.build("one", &["--debug"]).env("DREAM_REFRESH", "success").stdin(file).stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).status().is_ok());
    };
    let kept = std::fs::read(&state).unwrap();
    let wrong = [pieces(0, 1).replace("var sum = 1u64", "var sum = nobody"), "fn main() {".into()];
    for text in &wrong {
        help(text, place());
        assert!(!next.exists() && std::fs::read(&state).unwrap() == kept, "a helper that fails leaves its file");
    }
    let lost = place();
    std::fs::remove_file(&next).unwrap();
    std::fs::write(&next, "of another").unwrap();
    let kept_open = lost.try_clone().unwrap();
    help(&pieces(0, 2), lost);
    assert!(std::fs::read(&next).unwrap() == b"of another" && std::fs::read(&state).unwrap() == kept, "a helper took the file of another one");
    drop(kept_open);
    help(&pieces(0, 3), place());
    assert!(!next.exists() && std::fs::read(&state).unwrap() != kept, "a helper that is asked for a state makes none");
    states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
fn a_project_may_be_renamed_and_deleted_while_its_next_state_is_prepared() {
    let t = Trees::new("goes-away");
    let is_prepared = || {
        let folders = std::fs::read_dir(t.root.join("cache/dream/states")).into_iter().flatten().flatten().filter_map(|e| std::fs::read_dir(e.path()).ok());
        folders.flatten().flatten().any(|e| e.path().extension().is_some_and(|x| x == "next"))
    };
    let mut waited = vec![];
    for round in 0..8 {
        let (tree, moved) = (format!("tree{round}"), t.root.join(format!("moved{round}")));
        t.write(&tree, &pieces(round, 1));
        let checked = t.build(&tree, &[]).output().unwrap();
        assert!(checked.status.success(), "{}", String::from_utf8_lossy(&checked.stderr));
        let own = t.root.join(&tree);
        for goes in [&|| std::fs::rename(&own, &moved) as std::io::Result<()>, &|| std::fs::remove_dir_all(&moved)] as [&dyn Fn() -> std::io::Result<()>; 2] {
            let first = goes();
            let mut last = first.as_ref().map_or_else(|e| Err(e.to_string()), |()| Ok(()));
            while last.is_err() && is_prepared() {
                std::thread::sleep(std::time::Duration::from_millis(2));
                last = goes().map_err(|e| e.to_string());
            }
            if !is_prepared() && let Err(e) = &first {
                waited.push(format!("{tree}: {e}"));
            }
        }
        assert!(!own.exists());
    }
    states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
    let _ = std::fs::remove_dir_all(&t.root);
    assert!(waited.is_empty(), "a project went only when its next state was done: {waited:?}");
}

fn is_never_believed_when_damaged(name: &str, text: &str) {
    let t = Trees::new(name);
    t.write("one", text);
    let right = t.built("one", &["--release"]).0;
    let store = t.store();
    let intact = std::fs::read(&store).unwrap();
    for round in 0..12 {
        let mut bytes = intact.clone();
        let step = 97 + round * 131;
        match round % 3 {
            0 => bytes.iter_mut().skip(4096 + round).step_by(step).for_each(|b| *b ^= 0x10),
            1 => bytes.truncate(intact.len() * round / 12),
            _ => bytes[4096..].iter_mut().skip(step).step_by(4099).for_each(|b| *b = 0),
        }
        states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        write_over(&store, &bytes);
        t.write(&format!("tree{round}"), text);
        assert!(t.built(&format!("tree{round}"), &["--release"]).0 == right, "round {round}");
    }
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
fn a_store_that_was_damaged_is_never_believed() {
    is_never_believed_when_damaged("damaged", &pieces(0, 1));
}

#[test]
fn a_store_of_shaders_that_was_damaged_is_never_believed() {
    is_never_believed_when_damaged("damaged-shaders", include_str!("data/with_shaders.dream"));
}

#[test]
#[cfg(target_os = "linux")]
fn a_full_disk_stops_no_build() {
    const FAILED: i32 = 98;
    const ON_A_SMALL_DISK: &str = "mount -t tmpfs -o size=${SIZE}k none cache || exit 99";
    const WITH_SMALL_FILES: &str = "trap '' XFSZ; ulimit -f $((SIZE * 2)) || exit 99";
    const BUILDS: &str = "for i in 0 1 2; do (cd tree$i && $DREAM build --release main.dream -o program) || exit $FAILED; done";
    let t = Trees::new("full-disk");
    for i in 0..3 {
        t.write(&format!("tree{i}"), &pieces(i, 9));
    }
    let run = |way: &str, size: u32| {
        let _ = std::fs::remove_dir_all(t.root.join("cache"));
        std::fs::create_dir_all(t.root.join("cache")).unwrap();
        let script = format!("{way}\n{BUILDS}");
        let words: &[&str] = if way == ON_A_SMALL_DISK { &["unshare", "-rm", "sh", "-c", &script] } else { &["sh", "-c", &script] };
        let run = Command::new(words[0]).args(&words[1..]).current_dir(&t.root).env("SIZE", size.to_string()).env("FAILED", FAILED.to_string()).env("DREAM", env!("CARGO_BIN_EXE_dream")).env("XDG_CACHE_HOME", t.root.join("cache")).output();
        let is_built = run.as_ref().is_ok_and(|o| o.status.success());
        assert!(run.as_ref().ok().and_then(|o| o.status.code()) != Some(FAILED), "{size}: {}", String::from_utf8_lossy(&run.unwrap().stderr));
        for tree in (0..3).map(|i| format!("tree{i}")).filter(|_| is_built) {
            let made = std::fs::read(t.root.join(&tree).join("program")).unwrap();
            assert!(made == t.built(&tree, &["--release", "--no-cache"]).0, "{size} {tree}");
        }
        is_built
    };
    if ![4, 8, 16, 64, 256].into_iter().all(|size| run(ON_A_SMALL_DISK, size)) {
        println!("SKIPPED: this machine lets nobody mount a small disk with `unshare`");
    }
    assert!([256, 1024].into_iter().all(|size| run(WITH_SMALL_FILES, size)));
    let _ = std::fs::remove_dir_all(&t.root);
}

#[test]
#[cfg(unix)]
fn a_cache_that_cannot_be_used_or_written_does_not_stop_a_build() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("closed-cache");
    let (own, of_user, states) = (dir.join(".dream"), dir.join("cache/dream/store"), dir.join("cache/dream/states"));
    let mode = |path: &Path, mode: u32| std::fs::set_permissions(path, PermissionsExt::from_mode(mode)).unwrap();
    let open_again = || [&own, &of_user, &states].into_iter().filter(|d| d.exists()).for_each(|d| mode(d, 0o755));
    open_again();
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dream = |how: &[&str], n: i64| {
        std::fs::write(dir.join("main.dream"), format!("fn main() needs Out {{ Out.println(\"{{{n} + 1}}\") }}\n\ntest \"a\" {{ assert {n} > 0 }}\n")).unwrap();
        std::thread::sleep(SETTLED);
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).args(how).arg("main.dream").current_dir(&dir).env("XDG_CACHE_HOME", dir.join("cache")).output().unwrap();
        assert!(run.status.success(), "{how:?}: {}", String::from_utf8_lossy(&run.stderr));
        String::from_utf8_lossy(&run.stderr).into_owned()
    };
    dream(&["run"], 1);
    dream(&["test"], 1);
    assert!(!own.join("store").exists());
    let store = std::fs::read_dir(&of_user).unwrap().next().unwrap().unwrap().path();
    for closed in [0, 0o444, 0o666] {
        mode(&store, closed);
        assert!(["run", "test"].iter().all(|how| !dream(&[how], 2 + closed as i64).contains("cannot write")));
        assert_eq!(std::fs::metadata(&store).unwrap().permissions().mode() & 0o777, 0o600);
    }
    mode(&store, 0o444);
    mode(&of_user, 0o555);
    std::fs::read_dir(&states).unwrap().for_each(|e| std::fs::remove_dir_all(e.unwrap().path()).unwrap());
    mode(&states, 0o555);
    let is_everybody = std::fs::write(of_user.join("tried"), "").is_ok();
    assert!(!dream(&["build", "-o", "program"], 3).contains("cannot write"));
    assert!(is_everybody || own.join("store").exists());
    assert!(is_everybody || std::fs::read_dir(&own).unwrap().any(|e| e.unwrap().file_name().to_str().unwrap().starts_with("state-")));
    if !is_everybody {
        mode(&own.join("store"), 0o444);
        mode(&own, 0o555);
        let said = dream(&["build", "-o", "program"], 4);
        assert!(said.contains("nothing is kept for the next build: cannot write "), "{said}");
    }
    open_again();
    std::fs::remove_dir_all(&dir).unwrap();
}

fn programs_below(folder: &Path) -> Vec<PathBuf> {
    let all = std::fs::read_dir(folder).unwrap().map(|e| e.unwrap().path());
    all.flat_map(|p| if p.is_dir() { programs_below(&p) } else { vec![p] }).filter(|p| p.file_stem().is_some_and(|n| n == "same")).collect()
}

#[test]
fn programs_of_two_runs_at_the_same_time_never_take_the_place_of_each_other() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("same-names");
    let _ = std::fs::remove_dir_all(&root);
    let package = root.join("pk");
    for (folder, says) in [("one", "one"), ("two", "two"), ("pk/src/pk", "whole"), ("pk/src/pk/part", "part")] {
        std::fs::create_dir_all(root.join(folder)).unwrap();
        let text = format!("fn main()\n    needs Out\n{{\n    Out.println(\"{says}\")\n}}\n\ntest \"of {says}\" {{ expect false }}\n");
        std::fs::write(root.join(folder).join("same.dream"), text).unwrap();
    }
    std::fs::write(package.join("dream.toml"), "[package]\nname = \"pk\"\nversion = \"0.1.0\"\n").unwrap();
    std::fs::write(package.join("src/pk.dream"), "pub fn one() -> i32 { 1 }\n").unwrap();
    let start = |folder: &Path, args: &[&str]| _ = Command::new(env!("CARGO_BIN_EXE_dream")).current_dir(folder).args(args).output().unwrap();
    for folder in ["one", "two", "one"] {
        for option in ["--debug", "-O", "--small"] {
            start(&root.join(folder), &["run", option, "--cache", "../cache", "same.dream"]);
        }
    }
    start(&package, &["test", "src/pk/same.dream"]);
    start(&package, &["test", "src/pk/part/same.dream"]);
    let told = |folder: &Path| {
        let mut said: Vec<String> = vec![];
        for program in programs_below(folder) {
            let o = Command::new(program).output().unwrap();
            said.extend(String::from_utf8([o.stdout, o.stderr].concat()).unwrap().lines().filter_map(|l| l.split(' ').next_back()).filter(|w| ["one", "two", "whole", "part"].contains(w)).map(str::to_owned));
        }
        said.sort_unstable();
        said
    };
    assert_eq!(told(&root.join("cache")), ["one", "one", "one", "two", "two", "two"]);
    assert_eq!(told(&package.join(".dream")), ["part", "whole"]);
}

#[cfg(unix)]
#[test]
fn a_state_that_finds_both_places_at_work_taken_stays_as_it_is_and_serves_the_next_build() {
    let built = |t: &Trees, how: &[&str]| {
        let run = t.build("one", how).env_remove("XDG_CACHE_HOME").env("HOME", &t.root).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        states::wait_until_nobody_writes(&t.root.join("cache/dream/states"));
        (std::fs::read(t.root.join("one/program")).unwrap(), String::from_utf8(run.stderr).unwrap())
    };
    let sizes = ["turn-is-free", "turn-is-held"].map(|name| {
        let t = Trees::new(name);
        std::fs::create_dir_all(t.root.join("cache/dream/turns")).unwrap();
        std::os::unix::fs::symlink("cache", t.root.join(".cache")).unwrap();
        let places = [0, 1].map(|n| std::fs::File::create(t.root.join(format!("cache/dream/turns/at-work-{n}"))).unwrap());
        places.iter().filter(|_| name == "turn-is-held").for_each(|p| p.lock().unwrap());
        t.write("one", &pieces(1, 1));
        built(&t, &["--debug"]);
        let all = t.states("one");
        assert_eq!(all.len(), 1, "{name}: {all:?}");
        let size = std::fs::metadata(&all[0]).unwrap().len();
        drop(places);
        t.write("one", &pieces(2, 5));
        let (program, said) = built(&t, &["--debug", "--time"]);
        assert!(said.contains("\ncompare "), "{name}: built as a whole\n{said}");
        assert!(program == built(&t, &["--debug", "--no-cache"]).0, "{name}");
        let _ = std::fs::remove_dir_all(&t.root);
        size
    });
    assert!(sizes[1] > sizes[0] || !dream_base::kept::reads_in_parts(), "{sizes:?} bytes");
}

#[test]
fn many_projects_built_in_a_row_leave_few_processes_at_work() {
    const PROJECTS: usize = 80;
    const AT_ONCE: usize = 8;
    const MOST: (usize, u64) = (40, 1000);
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("in-a-row");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("home")).unwrap();
    let compiler = root.join(if cfg!(windows) { "in-a-row.exe" } else { "in-a-row" });
    std::fs::copy(env!("CARGO_BIN_EXE_dream"), &compiler).unwrap();
    let at_work = || {
        let mut asks = if cfg!(windows) { Command::new("tasklist") } else { Command::new("ps") };
        let said = asks.args(if cfg!(windows) { ["/FO", "CSV", "/NH"] } else { ["-A", "-o", "rss=,args="] }).output().unwrap();
        let said = String::from_utf8_lossy(&said.stdout).into_owned();
        let sizes = said.lines().filter(|l| l.contains("in-a-row")).map(|l| {
            let size = if cfg!(windows) { l.trim_end_matches('"').rsplit('"').next() } else { l.split_whitespace().next() };
            size.unwrap().chars().filter_map(|c| c.to_digit(10)).fold(0, |n, d| n * 10 + u64::from(d))
        });
        sizes.fold((0, 0), |(count, size), more| (count + 1, size + more))
    };
    let build = &|n: usize| {
        let project = root.join(n.to_string());
        std::fs::create_dir_all(&project).unwrap();
        std::fs::write(project.join("main.dream"), format!("fn main() needs Out {{ Out.println(\"{n}\") }}\n")).unwrap();
        let mut command = Command::new(&compiler);
        command.args(["build", "main.dream", "-o", "main"]).current_dir(&project).env("HOME", root.join("home")).env("LOCALAPPDATA", root.join("home")).env_remove("XDG_CACHE_HOME").env("DREAM_WAITS_FOR_STD", "1");
        let done = command.output().unwrap();
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    };
    build(PROJECTS);
    let is_over = std::sync::atomic::AtomicBool::new(false);
    let most = std::thread::scope(|s| {
        let looks = s.spawn(|| {
            let mut most = (0, 0);
            loop {
                let was_over = is_over.load(std::sync::atomic::Ordering::SeqCst);
                let (count, size) = at_work();
                most = (most.0.max(count), most.1.max(size >> 10));
                if was_over && count == 0 {
                    return most;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
        });
        let builders: Vec<_> = (0..AT_ONCE).map(|first| s.spawn(move || (first..PROJECTS).step_by(AT_ONCE).for_each(build))).collect();
        builders.into_iter().for_each(|b| b.join().unwrap());
        is_over.store(true, std::sync::atomic::Ordering::SeqCst);
        looks.join().unwrap()
    });
    let states = std::fs::read_dir(root.join(if cfg!(windows) { "home/dream/states" } else { "home/.cache/dream/states" })).unwrap();
    let kept = states.flat_map(|project| std::fs::read_dir(project.unwrap().path()).unwrap()).filter(|f| f.as_ref().unwrap().file_name().to_string_lossy().starts_with("state-")).count();
    println!("at most {} processes with {} MB at the same time, {kept} states kept", most.0, most.1);
    assert!(kept >= 10, "{kept} states of {PROJECTS} projects are kept");
    assert!(most.0 <= MOST.0 && most.1 <= MOST.1, "{} processes with {} MB at the same time", most.0, most.1);
    let _ = std::fs::remove_dir_all(&root);
}

fn what_leaks_tells(name: &str, target: &str) -> (Vec<usize>, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("told-{name}"));
    std::fs::create_dir_all(&dir).unwrap();
    let program = dir.join(name);
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(name), &program).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--leaks", "--accept-assume", "--no-cache", "--diagnostics=json", target]).arg(program).env("NO_COLOR", "1").output().unwrap();
    let text = format!("{}{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    assert!(run.status.success(), "{text}");
    let lines = text.lines().filter(|l| l.contains("W0526")).filter_map(|l| l.split("\"line\":").nth(1)?.split(|c: char| !c.is_ascii_digit()).find(|n| !n.is_empty())?.parse().ok());
    let mut lines: Vec<usize> = lines.collect();
    lines.sort();
    (lines, text)
}

#[test]
fn proofs_are_shared_by_programs_that_say_the_same_and_only_what_changed_is_proven_again() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("shared_proofs");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    let common = "pub fn sum(all: [u32], k: usize) -> u32 {\n    var s = 0u32\n    for i in 0..all.len { if i + k < all.len { s = s +% all[i + k] } }\n    s\n}\n\npub fn last(all: [u32]) -> u32 { if all.len > 0 { all[all.len - 1] } else { 0 } }\n";
    let program = |more: &str, before: &str| format!("use common\n\nstruct Point {{ x: u32 }}\n{before}impl Point {{\n    fn twice(self) -> u32 {{ self.x *% 2 }}\n{more}}}\n\nfn main() needs Out {{\n    let all = [1u32, 2, 3, 4]\n    let p = Point {{ x: common.last(all) }}\n    Out.println(\"{{common.sum(all, 1)}} {{p.twice()}}\")\n}}\n");
    let checks = |at: &str, name: &str, text: &str, store: &str| {
        let folder = root.join(at);
        std::fs::create_dir_all(&folder).unwrap();
        std::fs::write(folder.join("common.dream"), common).unwrap();
        std::fs::write(folder.join(name), text).unwrap();
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--time"]).arg(format!("--cache={}", root.join(store).display())).arg("-o").arg(folder.join("built")).arg(folder.join(name)).output().unwrap();
        assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
        let told = [run.stdout, run.stderr].concat();
        let told = String::from_utf8_lossy(&told).into_owned();
        let line = told.lines().find(|l| l.starts_with("prove")).unwrap_or_else(|| panic!("{told}")).to_string();
        let words: Vec<&str> = line.split_whitespace().collect();
        let count = words.iter().position(|w| w.starts_with("check")).map_or(0, |i| words[i - 1].parse().unwrap());
        let left = std::fs::read(folder.join("built")).unwrap();
        (count, left)
    };
    let one = program("", "");
    let nobody = program("    fn nobody(self) -> u32 { 0 }\n", "");
    let shown = program("", "impl Display for Point {\n    fn fmt(self, mut out: Fmt) { out.write(\"point\") }\n}\nstruct Unseen { n: u32 }\nimpl Unseen {\n    fn n(self) -> u32 { self.n }\n}\nimpl Iter<u32> for Unseen {\n    fn next(mut self) -> u32? { None }\n}\n");
    let (all, first) = checks("here", "one.dream", &one, "store");
    assert!(all > 0, "a first build proves something");
    for (at, name, text, most) in [("here", "copy.dream", &one, 0), ("there", "one.dream", &one, 0), ("here", "other.dream", &nobody, 0), ("there", "shown.dream", &shown, 0)] {
        let (count, built) = checks(at, name, text, "store");
        assert!(count <= most, "{at}/{name}: {count} of {all} checks");
        let alone = format!("only_{at}_{name}");
        let (again, clean) = checks(at, name, text, &alone);
        assert!(again >= all, "a build without a store proves all of it");
        assert!(built == clean, "{at}/{name} differs from a clean build");
        assert!(text != &one || built == first, "{at}/{name} is the same program");
    }
}

#[test]
fn what_only_c_knows_is_no_memory_of_an_alloc() {
    let (lines, text) = what_leaks_tells("objects_of_the_system.dream", "--target=aarch64-macos");
    assert!(lines.is_empty() && !text.contains("W0526"), "{text}");
    let (lines, text) = what_leaks_tells("addresses_that_only_c_knows.dream", "--target=x86_64-linux");
    assert_eq!(lines, [38, 38, 39, 39, 40, 40], "{text}");
}

#[test]
fn what_only_shows_memory_is_not_named_as_what_stays() {
    let (lines, text) = what_leaks_tells("what_is_lent_behind_a_pointer.dream", "--target=x86_64-linux");
    assert!(lines.is_empty() && !text.contains("W0526"), "{text}");
}
