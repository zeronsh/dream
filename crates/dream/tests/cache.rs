use dream_base::par::par_for;
use dream_interp::fuzz::{Config, generate, mutate};
use dream_ir::Module;
use std::path::{Path, PathBuf};
use std::process::Command;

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

#[test]
#[cfg(unix)]
fn a_cache_that_cannot_be_used_or_written_does_not_stop_a_build() {
    use std::os::unix::fs::PermissionsExt;
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("closed-cache");
    let cache = dir.join(".dream");
    let _ = std::fs::set_permissions(&cache, PermissionsExt::from_mode(0o755));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let dream = |how: &[&str], n: i64| {
        std::fs::write(dir.join("main.dream"), format!("fn main() needs Out {{ Out.println(\"{{{n} + 1}}\") }}\n\ntest \"a\" {{ assert {n} > 0 }}\n")).unwrap();
        std::thread::sleep(SETTLED);
        let run = Command::new(env!("CARGO_BIN_EXE_dream")).args(how).arg("main.dream").current_dir(&dir).output().unwrap();
        assert!(run.status.success(), "{how:?}: {}", String::from_utf8_lossy(&run.stderr));
        String::from_utf8_lossy(&run.stderr).into_owned()
    };
    dream(&["run"], 1);
    dream(&["test"], 1);
    std::fs::set_permissions(cache.join("store"), PermissionsExt::from_mode(0)).unwrap();
    assert!(["run", "test"].iter().all(|how| !dream(&[how], 2).contains("cannot write")));
    std::fs::set_permissions(&cache, PermissionsExt::from_mode(0o555)).unwrap();
    std::fs::set_permissions(cache.join("store"), PermissionsExt::from_mode(0o444)).unwrap();
    let is_everybody = std::fs::write(cache.join("tried"), "").is_ok();
    let said = dream(&["build", "-o", "program"], 3);
    assert!(is_everybody || said.contains("nothing is kept for the next build: cannot write "), "{said}");
    std::fs::set_permissions(&cache, PermissionsExt::from_mode(0o755)).unwrap();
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
