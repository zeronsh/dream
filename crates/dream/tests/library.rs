#[path = "common/skipped.rs"]
mod told;
#[path = "common/patient.rs"]
mod patient;
#[cfg(unix)]
#[path = "common/ended.rs"]
mod ended;

#[cfg(unix)]
use ended::{KILL, Started};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dream-library-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn intermediate(compiler: &Path, program: &Path, output: &Path, options: &[&str]) -> Output {
    Command::new(compiler).args(["build", "--no-cache", "--emit=ir", "-o"]).arg(output).args(options).arg(program).env("DREAM_WAITS_FOR_STD", "1").output().unwrap()
}

#[test]
fn programs_are_the_same_when_std_is_checked_along_with_them() {
    let dir = scratch("same");
    for name in ["tests/run/services", "tests/run/derives", "tests/run/closures", "examples/get", "examples/lexer", "tests/run/hello"] {
        let program = repository().join(name).with_extension("dream");
        let compiler = Path::new(env!("CARGO_BIN_EXE_dream"));
        let [prepared, afresh] = [&["-O", "--target=x86_64-linux"][..], &["-O", "--target=x86_64-linux", "--all"]].map(|options| intermediate(compiler, &program, &dir.join("program"), options));
        for built in [&prepared, &afresh] {
            assert!(built.status.success(), "{name}: {}", String::from_utf8_lossy(&built.stderr));
        }
        assert!(prepared.stdout == afresh.stdout && !prepared.stdout.is_empty(), "{name}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_module_of_std_is_checked_by_itself() {
    for name in ["traits", "hash", "vec", "iter", "types"] {
        let checked = Command::new(env!("CARGO_BIN_EXE_dream")).arg("check").arg(repository().join("std").join(name).with_extension("dream")).output().unwrap();
        assert!(checked.status.success(), "{name}: {}", String::from_utf8_lossy(&checked.stderr));
    }
}

#[test]
fn all_of_std_is_proven_where_addresses_have_32_bits() {
    let program = repository().join("tests/run/hello.dream");
    let checked = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--all", "--target=wasm32-wasi"]).arg(&program).output().unwrap();
    assert!(checked.status.success(), "{}{}", String::from_utf8_lossy(&checked.stdout), String::from_utf8_lossy(&checked.stderr));
}

#[test]
fn the_image_is_made_anew_when_it_does_not_fit() {
    let dir = scratch("image");
    let compiler = dir.join("dream");
    assert!(Command::new("cp").arg(env!("CARGO_BIN_EXE_dream")).arg(&compiler).status().unwrap().success());
    let image = dir.join("dream.std");
    let program = repository().join("tests/run/hello.dream");
    let build = || {
        let built = intermediate(&compiler, &program, &dir.join("program"), &[]);
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        built.stdout
    };
    let first = build();
    let made = std::fs::read(&image).unwrap();
    assert!(build() == first && std::fs::read(&image).unwrap() == made);
    let [mut other, mut late] = [made.clone(), made.clone()];
    other[8] ^= 1;
    late[made.len() / 3] ^= 1;
    for damaged in [&other[..], &late, &made[..made.len() / 2], b"short", b""] {
        std::fs::write(&image, damaged).unwrap();
        assert!(build() == first);
        assert!(std::fs::read(&image).unwrap().starts_with(&made[..24]));
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

struct Installed {
    dir: PathBuf,
}
impl Installed {
    fn new(name: &str) -> Installed {
        let dir = scratch(name);
        std::fs::create_dir(dir.join("bin")).unwrap();
        assert!(Command::new("cp").arg(env!("CARGO_BIN_EXE_dream")).arg(dir.join("bin/dream")).status().unwrap().success());
        Installed { dir }
    }
    fn image(&self) -> PathBuf {
        self.dir.join("bin/dream.std")
    }
    fn new_image(&self) -> PathBuf {
        self.dir.join("bin/dream.std.new")
    }
    fn within(&self, shell: &str, waits: bool) -> Command {
        let compiler = self.dir.join("bin/dream");
        let mut c = Command::new(if shell.is_empty() { &compiler } else { Path::new("sh") });
        if !shell.is_empty() {
            c.args(["-c", &format!("{shell} exec \"$0\" \"$@\"")]).arg(&compiler);
        }
        c.args(["build", "-O", "--no-cache", "--target=x86_64-linux", "--emit=ir", "-o"]).arg(self.dir.join("program"));
        c.arg(repository().join("tests/run/derives.dream")).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", self.dir.join("cache")).current_dir(&self.dir);
        if waits {
            c.env("DREAM_WAITS_FOR_STD", "1");
        }
        c
    }
    fn builds(&self, shell: &str, waits: bool) -> String {
        let built = self.within(shell, waits).output().unwrap();
        assert!(built.status.success() && !built.stdout.is_empty(), "{}", String::from_utf8_lossy(&built.stderr));
        String::from_utf8(built.stdout).unwrap()
    }
    #[cfg(unix)]
    fn makers(&self) -> Vec<Started> {
        Started::all_of(&self.dir.join("bin/dream"), "make-std")
    }
    #[cfg(unix)]
    fn is_at_rest(&self) -> bool {
        self.makers().is_empty() && std::fs::File::open(self.new_image()).map_or(true, |f| f.try_lock().is_ok())
    }
    #[cfg(unix)]
    fn kills_the_maker(&self) {
        self.makers().iter().for_each(|m| _ = m.tell(KILL));
    }
    fn ages(&self, path: &Path) {
        let file = std::fs::File::options().create(true).truncate(false).write(true).open(path).unwrap();
        file.set_modified(std::time::SystemTime::now() - std::time::Duration::from_secs(3600)).unwrap();
    }
}
impl Drop for Installed {
    fn drop(&mut self) {
        let _ = Command::new("chmod").arg("-R").arg("u+w").arg(&self.dir).status();
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}
fn comes(what: impl Fn() -> bool) -> bool {
    let start = std::time::Instant::now();
    while !what() && start.elapsed().as_secs() < 900 {
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    what()
}

#[test]
fn the_first_programs_are_made_before_the_image_is_there() {
    let at = Installed::new("first");
    let early: Vec<_> = (0..4).map(|_| at.within("", false).stdout(std::process::Stdio::piped()).spawn().unwrap()).collect();
    let early: Vec<Output> = early.into_iter().map(|c| patient::output(c)).collect();
    early.iter().for_each(|e| assert!(e.status.success(), "{}", String::from_utf8_lossy(&e.stderr)));
    assert!(comes(|| at.image().is_file()));
    let later = at.builds("", false);
    assert!(early.iter().all(|e| e.stdout == later.as_bytes()));
    assert!(comes(|| !at.new_image().exists()) && !at.dir.join("cache").exists());
}

#[test]
fn a_library_is_made_before_the_image_is_there() {
    let at = Installed::new("library-first");
    std::fs::write(at.new_image(), given_up()).unwrap();
    std::fs::write(at.dir.join("one.dream"), "@trusted\n\npub foreign fn one(x: i32) -> i32 { x + 1 }\n").unwrap();
    for (name, mode) in [("one.a", "--debug"), ("one.a", "--release"), ("one.so", "--debug"), ("one.so", "--release")] {
        let mut c = Command::new(at.dir.join("bin/dream"));
        c.args(["build", mode, "--no-cache", "--target=x86_64-linux", "-o", name, "one.dream"]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir);
        let built = c.output().unwrap();
        assert!(built.status.success() && at.dir.join(name).is_file(), "{name} {mode}: {}", String::from_utf8_lossy(&built.stderr));
        std::fs::remove_file(at.dir.join(name)).unwrap();
    }
    assert!(!at.image().exists());
}

#[test]
fn a_mistake_is_told_alike_before_the_image_is_there() {
    let at = Installed::new("first-mistake");
    std::fs::write(at.dir.join("one.dream"), "use std.heap.MinHeap\n\nfn main() {\n    let h: MinHeap<i64> = MinHeap.new()\n    extension(\"a.b\")\n}\n").unwrap();
    let said = || {
        let mut c = Command::new(at.dir.join("bin/dream"));
        c.args(["check", "--no-cache", "one.dream"]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir);
        let checked = c.output().unwrap();
        assert!(!checked.status.success());
        String::from_utf8_lossy(&checked.stderr).into_owned()
    };
    let first = said();
    assert!(first.contains("use std.collections.MinHeap") && first.contains("use std.path.extension"), "{first}");
    assert!(comes(|| at.image().is_file()));
    assert_eq!(said(), first);
}

#[test]
fn what_std_promises_for_a_method_is_proven_before_the_image_is_there() {
    let at = Installed::new("first-promises");
    let held = at.new_image();
    let lock = std::fs::File::create(&held).unwrap();
    lock.lock().unwrap();
    let reads = |body: &str| format!("struct S {{ n: usize }}\nimpl In for S {{\n    fn read(mut self, mut into: [u8]) -> usize {{ {body} }}\n    fn read_line(mut self, mut line: String) -> bool needs Alloc {{ false }}\n}}\nfn main() {{}}\n");
    let finds = |body: &str| format!("use std.str.Pattern\nstruct Any {{}}\nimpl Pattern for Any {{\n    fn matches_in(self, text: str) -> Iter<(usize, usize)> {{ [(0usize, 0usize)].into_iter() }}\n    fn find_in(self, text: str) -> Option<(usize, usize)> {{ {body} }}\n    fn rfind_in(self, text: str) -> Option<(usize, usize)> {{ None }}\n    fn prefix_len(self, text: str) -> Option<usize> {{ None }}\n    fn suffix_len(self, text: str) -> Option<usize> {{ None }}\n}}\nfn main() {{}}\n");
    let programs = [("reads", reads("self.n"), false), ("reads_right", reads("min(self.n, into.len)"), true), ("finds", finds("Some((3, 2))"), false), ("finds_right", finds("None"), true)];
    let said = |name: &str, how: &[&str]| {
        let mut c = Command::new(at.dir.join("bin/dream"));
        c.args(how).args(["--no-cache", &format!("{name}.dream")]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir);
        let out = c.output().unwrap();
        (out.status.success(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    let ways = [&["check"][..], &["build", "--debug", "-o", "p"], &["build", "--release", "-o", "p"], &["test", "--no-run"]];
    programs.iter().for_each(|(name, text, _)| std::fs::write(at.dir.join(name).with_extension("dream"), text).unwrap());
    let all = || programs.iter().flat_map(|p| ways.iter().map(move |w| (p, *w)));
    let first: Vec<(bool, String)> = all().map(|(p, w)| said(p.0, w)).collect();
    assert!(!at.image().exists());
    for ((p, w), (accepted, told)) in all().zip(&first) {
        assert!(*accepted == p.2 && told.contains("E0701") != p.2, "{} {w:?}: {told}", p.0);
    }
    std::fs::remove_file(held).unwrap();
    drop(lock);
    said("reads", &["check"]);
    assert!(comes(|| at.image().is_file()));
    for ((p, w), first) in all().zip(&first) {
        assert_eq!(&said(p.0, w), first, "{} {w:?}", p.0);
    }
}

#[test]
fn a_program_is_the_same_byte_for_byte_with_and_without_the_image() {
    let at = Installed::new("same-bytes");
    let images = ["std", "std32"].map(|name| at.dir.join("bin/dream").with_extension(name));
    let held = images.clone().map(|image| image.with_added_extension("new"));
    let locks = held.clone().map(|h| std::fs::File::create(h).unwrap());
    locks.iter().for_each(|l| l.lock().unwrap());
    std::fs::create_dir_all(at.dir.join("own/shapes")).unwrap();
    std::fs::write(at.dir.join("own/main.dream"), "use shapes.round.area\n\nfn main(args: [str])\n    needs Out, Fs, Alloc\n{\n    let text = Fs.read_text(args[0]) else { \"\".to_string() }\n    Out.println(\"{area(text.len as f64)} {args[text.len]}\")\n}\n").unwrap();
    std::fs::write(at.dir.join("own/shapes/round.dream"), "pub fn area(r: f64) -> f64 { (r * r * 3.14).sqrt() }\n").unwrap();
    let programs = ["tests/run/hello.dream", "tests/run/derives.dream", "bench/programs/json.dream", "examples/get.dream"].map(|p| repository().join(p)).into_iter().chain([at.dir.join("own/main.dream")]);
    let programs: Vec<PathBuf> = programs.collect();
    let build = |program: &Path, options: &[&str], waits: bool| {
        let output = at.dir.join("program");
        let mut c = Command::new(at.dir.join("bin/dream"));
        c.args(["build", "--no-cache", "-o"]).arg(&output).args(options).arg(program).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache"));
        if waits {
            c.env("DREAM_WAITS_FOR_STD", "1");
        }
        let built = c.output().unwrap();
        assert!(built.status.success(), "{} {options:?}: {}", program.display(), String::from_utf8_lossy(&built.stderr));
        std::fs::read(output).unwrap()
    };
    let ways = [&["--release", "--target=x86_64-linux"][..], &["--debug", "--target=x86_64-linux"], &["--release", "--target=aarch64-macos"], &["--debug", "--target=x86_64-windows"], &["--small", "--target=aarch64-macos"], &["--release", "--target=wasm32-wasi"], &["--debug", "--target=wasm32-wasi"]];
    let all = || ways.iter().flat_map(|w| programs.iter().map(move |p| (p, *w)));
    let before: Vec<Vec<u8>> = all().map(|(p, w)| build(p, w, false)).collect();
    assert!(!images.iter().any(|i| i.exists()));
    held.iter().for_each(|h| std::fs::remove_file(h).unwrap());
    drop(locks);
    let after: Vec<Vec<u8>> = all().map(|(p, w)| build(p, w, true)).collect();
    assert!(images.iter().all(|i| i.is_file()));
    let other: Vec<String> = all().zip(before.iter().zip(&after)).filter(|(_, (a, b))| a != b).map(|((p, w), (a, b))| format!("{} {w:?}: {} bytes without the image, {} with it", p.display(), a.len(), b.len())).collect();
    assert!(other.is_empty(), "{}", other.join("\n"));
}

#[test]
fn what_is_kept_before_the_image_is_there_holds_no_longer_than_what_it_rests_on() {
    let at = Installed::new("kept-first");
    let source = |index: &str| format!("struct P {{ n: usize }}\nimpl P {{\n    fn at(self) -> usize {{ {index} }}\n}}\n\n@noinline\nfn picked(xs: [u32; 3], p: P) -> u32 {{ xs[p.at()] }}\n\n@noinline\nfn own(n: usize) -> P {{ P {{ n }} }}\n\nfn main()\n    needs Out\n{{\n    let a = [1u32, 2, 3]\n    Out.println(\"{{picked(a, own(1))}}\")\n}}\n");
    let build = |index: &str, cache: &str, waits: bool| {
        std::fs::write(at.dir.join("one.dream"), source(index)).unwrap();
        let mut c = Command::new(at.dir.join("bin/dream"));
        c.args(["build", "--release", "--target=x86_64-linux", cache, "-o", "one", "one.dream"]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir);
        if waits {
            c.env("DREAM_WAITS_FOR_STD", "1");
        }
        let built = c.output().unwrap();
        assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
        std::fs::read(at.dir.join("one")).unwrap()
    };
    let clean = ["2", "9999999"].map(|index| build(index, "--no-cache", true));
    assert!(clean[0] != clean[1]);
    let made = std::fs::read(at.image()).unwrap();
    for state in ["none", "damaged", "being written"] {
        std::fs::remove_file(at.image()).unwrap_or_default();
        let being_written = (state != "damaged").then(|| std::fs::File::create(at.new_image()).unwrap());
        match state {
            "none" => std::fs::write(at.new_image(), given_up()).unwrap(),
            "damaged" => std::fs::write(at.image(), &made[..made.len() / 2]).unwrap(),
            _ => being_written.as_ref().unwrap().lock().unwrap(),
        }
        let store = format!("--cache=store-{}", state.replace(' ', "-"));
        assert!(build("2", &store, false) == clean[0], "{state}");
        drop(being_written);
        if state != "damaged" {
            std::fs::remove_file(at.new_image()).unwrap();
        }
        intermediate(&at.dir.join("bin/dream"), &repository().join("tests/run/hello.dream"), &at.dir.join("hello"), &[]);
        for (step, index) in [(0, "2"), (1, "9999999"), (0, "2"), (1, "9999999")] {
            assert!(at.image().is_file());
            assert!(build(index, &store, true) == clean[step], "{state}: the body is {index}");
        }
    }
}

#[test]
fn compilers_that_start_at_once_make_one_image() {
    let at = Installed::new("at-once");
    let all: Vec<_> = (0..4).map(|_| at.within("", true).stdout(std::process::Stdio::piped()).spawn().unwrap()).collect();
    let all: Vec<Output> = all.into_iter().map(|c| patient::output(c)).collect();
    let made = std::fs::read(at.image()).unwrap();
    let later = at.builds("", true);
    assert!(all.iter().all(|e| e.status.success() && e.stdout == later.as_bytes()));
    assert!(std::fs::read(at.image()).unwrap() == made && !at.new_image().exists());
}

#[cfg(unix)]
#[test]
fn an_image_that_cannot_be_written_is_left_out() {
    let at = Installed::new("no-room");
    let wanted = at.builds("", true);
    std::fs::remove_file(at.image()).unwrap();
    for (stops, waits) in [("trap '' XFSZ; ulimit -f 4000;", true), ("trap '' XFSZ; ulimit -f 4000;", false)] {
        std::fs::remove_file(at.new_image()).unwrap_or_default();
        assert_eq!(at.builds(stops, waits), wanted);
        assert!(comes(|| has_failed(&at)));
        assert!(!at.image().exists());
    }
    for _ in 0..3 {
        assert_eq!(at.builds("", false), wanted);
    }
    assert!(has_failed(&at) && at.is_at_rest() && !at.image().exists(), "an attempt that failed just now is not repeated at once");
    std::fs::remove_file(at.new_image()).unwrap();
    for _ in 0..5 {
        assert_eq!(at.builds("ulimit -f 4000; ulimit -c 0;", false), wanted);
        assert!(comes(|| at.is_at_rest()));
    }
    assert!(comes(|| at.is_at_rest()) && has_failed(&at) && !at.image().exists(), "a maker that ends each time is not started by every command");
    at.ages(&at.new_image());
    assert_eq!(at.builds("", false), wanted);
    assert!(comes(|| at.image().is_file() && !at.new_image().exists()));
    assert_eq!(at.builds("", false), wanted);
}

fn given_up() -> Vec<u8> {
    [&b"dreamtry"[..], &3u64.to_le_bytes()].concat()
}

#[cfg(unix)]
fn has_failed(at: &Installed) -> bool {
    std::fs::read(at.new_image()).is_ok_and(|note| note == given_up())
}

#[cfg(unix)]
#[test]
fn a_maker_that_is_killed_holds_nobody_back() {
    let at = Installed::new("killed");
    let wanted = at.builds("", false);
    let made = comes(|| at.image().is_file() && at.is_at_rest());
    assert!(made && !at.new_image().exists());
    for _ in 0..2 {
        std::fs::remove_file(at.image()).unwrap();
        assert_eq!(at.builds("", false), wanted);
        at.kills_the_maker();
        assert!(comes(|| at.is_at_rest()));
        if at.image().exists() {
            continue;
        }
        assert!(at.new_image().exists());
        assert_eq!(at.builds("", false), wanted);
        assert!(comes(|| at.image().is_file() && at.is_at_rest()));
        assert!(!at.new_image().exists());
    }
    std::fs::remove_file(at.image()).unwrap();
    std::fs::write(at.new_image(), []).unwrap();
    assert_eq!(at.builds("", false), wanted);
    assert!(comes(|| at.image().is_file()) && !at.new_image().exists(), "an empty file that nobody holds is no attempt");
}

#[cfg(unix)]
#[test]
fn many_commands_right_after_a_compiler_was_replaced_make_one_image() {
    let at = Installed::new("many");
    std::fs::write(at.image(), "of another compiler").unwrap();
    std::fs::write(at.new_image(), []).unwrap();
    std::fs::write(at.dir.join("a.dream"), "fn main() {}\n").unwrap();
    let check = || Command::new(at.dir.join("bin/dream")).args(["check", "--no-cache", "--time", "a.dream"]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir).stderr(std::process::Stdio::piped()).stdout(std::process::Stdio::null()).spawn().unwrap();
    let all: Vec<_> = (0..30).map(|_| check()).collect();
    for c in all {
        let done = patient::output(c);
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    }
    assert!(comes(|| at.image().metadata().is_ok_and(|m| m.len() > 1 << 20) && at.is_at_rest()));
    assert!(!at.new_image().exists());
    let made = std::fs::read(at.image()).unwrap();
    let later = patient::output(check());
    assert!(!String::from_utf8_lossy(&later.stderr).contains("prepared"));
    assert!(at.is_at_rest() && std::fs::read(at.image()).unwrap() == made && !at.new_image().exists());
}

#[test]
fn a_command_that_reads_std_a_second_time_reserves_no_place_for_an_image() {
    let at = Installed::new("twice");
    at.builds("", true);
    std::fs::write(at.dir.join("a.dream"), "fn main() needs Out {\n    let n = 3\n    Out.println(\"{n}\")\n}\n").unwrap();
    let made = std::fs::read(at.image()).unwrap();
    for args in [&["run", "a.dream", "--trace=main"][..], &["test", "a.dream", "--trace=main"], &["run", "--no-cache", "a.dream"]] {
        let ran = Command::new(at.dir.join("bin/dream")).args(args).env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir).output().unwrap();
        assert!(ran.status.success(), "{args:?} {}", String::from_utf8_lossy(&ran.stderr));
        assert!(!at.new_image().exists() && std::fs::read(at.image()).unwrap() == made, "{args:?}");
    }
}

#[cfg(unix)]
#[test]
fn the_same_is_laid_out_whichever_image_is_there() {
    const PAGE: &str = "@format(lines)\npub macro page(input: Tokens) -> Code {\n    quote { $input }\n}\n\ncomptime fn lines(input: Tokens, width: usize) -> String {\n    var out = String.new()\n    for i in 0..input.len() {\n        if i > 0 { out.push_str(\"\\n\") }\n        out.push_str(input[i].raw)\n    }\n    out\n}\n";
    const TEXT: &str = "use words.page\n\nfn main() {\n    page! { a  b\n c }\n}\n";
    const WANTED: &str = "use words.page\n\nfn main() {\n    page! {\n        a\n        b\n        c\n    }\n}\n";
    let at = Installed::new("formats");
    let (own, new) = (at.dir.join("bin/dream.fmt"), at.dir.join("bin/dream.fmt.new"));
    std::fs::write(at.dir.join("words.dream"), format!("use std.macros.{{Code, Tokens}}\n\n{PAGE}")).unwrap();
    std::fs::write(at.dir.join("main.dream"), "fn main() {}\n").unwrap();
    let lays_out = |when: &str, text: &str, wanted: &str| {
        let mut child = Command::new(at.dir.join("bin/dream")).args(["fmt", "-"]).env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        std::io::Write::write_all(&mut child.stdin.take().unwrap(), text.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(String::from_utf8_lossy(&out.stderr), "", "{when}");
        assert_eq!(String::from_utf8_lossy(&out.stdout), wanted, "{when}");
        assert!(at.makers().is_empty() && !at.new_image().exists() && !new.exists(), "{when}");
    };
    let is_whole = || own.metadata().is_ok_and(|m| m.len() > 1 << 20);
    lays_out("nothing to ask", "fn  main() { }\n", "fn main() {}\n");
    assert!(!own.exists());
    lays_out("the first time", TEXT, WANTED);
    assert!(is_whole() && !at.image().exists());
    lays_out("with its image", TEXT, WANTED);
    std::fs::write(&own, "of another compiler").unwrap();
    lays_out("with the image of another compiler", TEXT, WANTED);
    assert!(is_whole());
    std::fs::remove_file(&own).unwrap();
    at.builds("", true);
    lays_out("with the image of programs", TEXT, WANTED);
    assert!(!own.exists());
    std::fs::remove_file(at.image()).unwrap();
    assert!(Command::new("chmod").arg("a-w").arg(at.dir.join("bin")).status().unwrap().success());
    std::fs::write(at.dir.join("cache"), "no folder").unwrap();
    lays_out("where no image can be written", TEXT, WANTED);
}

#[test]
fn a_compiler_that_takes_the_place_of_another_makes_its_image_at_once() {
    let at = Installed::new("replaced");
    std::fs::write(at.image(), "of another compiler").unwrap();
    std::fs::write(at.new_image(), given_up()).unwrap();
    let wanted = at.builds("", false);
    assert!(std::fs::read(at.image()).unwrap() == b"of another compiler");
    assert!(Command::new("touch").arg(at.dir.join("bin/dream")).status().unwrap().success());
    assert_eq!(at.builds("", false), wanted);
    assert!(comes(|| at.image().metadata().is_ok_and(|m| m.len() > 1 << 20) && !at.new_image().exists()));
    assert_eq!(at.builds("", false), wanted);
}

#[cfg(unix)]
#[test]
fn a_compiler_in_a_folder_that_cannot_be_written_keeps_its_image_elsewhere() {
    let at = Installed::new("read-only");
    let closes = |folder: &str, mode: &str| assert!(Command::new("chmod").arg(mode).arg(at.dir.join(folder)).status().unwrap().success());
    closes("bin", "a-w");
    if std::fs::File::create(at.dir.join("bin/probe")).is_ok() {
        return told::skipped("a folder that cannot be written", "this user may write everywhere");
    }
    let first = at.builds("", false);
    assert!(comes(|| at.dir.join("cache/dream/std").is_file()));
    assert_eq!(at.builds("", false), first);
    std::fs::remove_dir_all(at.dir.join("cache")).unwrap();
    std::fs::create_dir(at.dir.join("cache")).unwrap();
    closes("cache", "a-w");
    for waits in [false, true] {
        assert_eq!(at.builds("", waits), first);
    }
    assert!(!at.image().exists() && !at.dir.join("cache/dream").exists());
}

#[test]
fn the_first_run_of_the_tests_of_a_program_leaves_out_those_of_std() {
    let at = Installed::new("first-tests");
    std::fs::write(at.new_image(), given_up()).unwrap();
    std::fs::write(at.dir.join("one.dream"), "use std.lock.Lock\nuse std.task.TaskIo\n\ntest \"one\" { expect 1 + 1 == 2 }\n").unwrap();
    let run = Command::new(at.dir.join("bin/dream")).args(["test", "--no-cache", "one.dream"]).env_remove("DREAM_WAITS_FOR_STD").env("XDG_CACHE_HOME", at.dir.join("cache")).current_dir(&at.dir).output().unwrap();
    let said = String::from_utf8_lossy(&run.stderr);
    assert!(run.status.success() && said.contains("1 passed, 0 failed"), "{said}");
    assert!(!at.image().exists());
}
