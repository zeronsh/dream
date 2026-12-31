#[cfg(unix)]
#[path = "common/skipped.rs"]
mod told;
#[path = "common/states.rs"]
#[allow(dead_code)]
mod states;

use dream_base::par::par_for;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const MODES: [&[&str]; 4] = [&["--debug"], &["-O"], &["-O", "--small"], &["--fast"]];
const OF_AN_OFFICIAL_PACKAGE: &str = "[package]\nname = \"walk\"\nversion = \"1.0.0\"\n";
const OF_ANOTHER: &str = "[package]\nname = \"wander\"\nversion = \"1.0.0\"\n";

const WALK: &str = "@small

pub fn called(n: u32) -> u32 { n + 1 }

pub fn nobody_calls(n: u32) -> u32 { n + 2 }

@only_with(called)
fn with_called(mut sum: u32) { sum += 1 }

@only_with(nobody_calls)
fn with_nobody(mut sum: u32) { sum += 100 }

@only_with(nobody_calls, called)
fn with_either(mut sum: u32) {
    sum += 10
    follows(mut sum)
}

@only_with(with_either)
fn follows(mut sum: u32) { sum += 1000 }

@only_with(itself)
fn itself(mut sum: u32) { sum += 10000 }

@only_with(called)
fn count<T>(xs: [T], mut sum: u32) { sum += xs.len as u32 }

pub fn sum() -> u32 {
    var sum = 0u32
    with_called(mut sum)
    with_nobody(mut sum)
    with_either(mut sum)
    itself(mut sum)
    count([1u8, 2], mut sum)
    count([\"a\", \"b\"], mut sum)
    sum
}
";

const WAYS: [(&str, &str, &str); 6] = [
    ("a callback", "", "apply(CALLED, 1)"),
    ("a static fn", "", "by_address(CALLED, 1)"),
    ("a table", "struct Table { f: static fn(u32) -> u32 }\nconst TABLE: Table = Table { f: CALLED }\n", "(TABLE.f)(1)"),
    ("a method of a trait", "trait Does {\n    fn does(self, n: u32) -> u32\n}\nstruct Doer {}\nimpl Does for Doer {\n    fn does(self, n: u32) -> u32 { CALLED(n) }\n}\nfn any<T: Does>(d: T) -> u32 { d.does(1) }\n", "any(Doer {})"),
    ("a callback that is held", "struct Holder<F> { f: F }\n", "apply(Holder { f: |n: u32| CALLED(n) }.f, 1)"),
    ("nobody", "", "2u32"),
];

const HELPERS: &str = "fn apply(f: fn(u32) -> u32, n: u32) -> u32 { f(n) }\nfn by_address(f: static fn(u32) -> u32, n: u32) -> u32 { f(n) }\n";

const RESTS: &str = "use std.task.TaskIo\nuse std.time.Duration\n\nfn rests(least: u32) -> u32 {\n    provide Io = TaskIo {}\n    let begun = Io.now()\n    Io.sleep(Duration { nanos: least as i64 * 1_000_000 }) catch _ { return 0 }\n    if Io.now().since(begun).as_millis() >= least as i64 { 2 } else { 1 }\n}\n";

fn fresh(name: &str, files: &[(&str, &str)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("companions").join(name);
    _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    files.iter().for_each(|(name, text)| std::fs::write(dir.join(name), text).unwrap());
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap()
}

fn succeeds(o: Output, what: &str) -> String {
    assert!(o.status.success(), "{what}: {}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}

fn program(way: usize, called: &str) -> String {
    let (_, before, call) = WAYS[way];
    format!("{HELPERS}{before}\nfn main()\n    needs Out, Alloc\n{{\n    Out.println(\"{{{call}}}\")\n    SAYS\n}}\n").replace("CALLED", called)
}

#[test]
fn what_stands_with_a_function_is_there_however_the_program_reaches_it() {
    par_for(WAYS.len() * MODES.len(), 1, |i| {
        let (way, mode) = (i / MODES.len(), MODES[i % MODES.len()]);
        let main = format!("use walk\n\n{}", program(way, "walk.called").replace("SAYS", "Out.println(\"{walk.sum()}\")"));
        let dir = fresh(&format!("reached-{i}"), &[("dream.toml", OF_AN_OFFICIAL_PACKAGE), ("src/walk.dream", WALK), ("src/main.dream", &main)]);
        let said = succeeds(dream(&dir, &[&["run"], mode, &["src/main.dream"]].concat()), WAYS[way].0);
        let sum = if WAYS[way].0 == "nobody" { 10000 } else { 10000 + 1 + 10 + 1000 + 2 + 2 };
        assert_eq!(said, format!("2\n{sum}\n"), "{} {mode:?}", WAYS[way].0);
    });
}

const ENDLESS: &str = "pub fn called(n: u32) -> u32 { n + 1 }

@only_with(called)
fn deepens(mut sum: u32) { deeper(1u8, mut sum) }

fn deeper<T: Copy>(x: T, mut sum: u32) {
    if sum < 5 {
        sum += 1
        deeper((x, 1u8), mut sum)
    }
}

pub fn sum() -> u32 {
    var sum = 0u32
    deepens(mut sum)
    sum
}
";

#[test]
fn a_check_looks_at_what_stands_with_a_function_of_a_package_where_a_build_does_and_always_at_ones_own() {
    let step = |way: usize, before: &str, after: &str, is_refused: bool| {
        assert!(ENDLESS.contains(before), "{before}");
        (way, ENDLESS.replacen(before, after, 1), is_refused)
    };
    let gone = ENDLESS.replacen("@only_with(called)\nfn deepens(mut sum: u32) { deeper(1u8, mut sum) }\n\n", "", 1).replacen("    deepens(mut sum)\n", "", 1);
    assert!(!gone.contains("deepens"));
    let (nobody, turns) = (WAYS.len() - 1, "deeper((x, 1u8), mut sum)");
    let checks = |dir: &Path, how: &[&str]| {
        let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(how).current_dir(dir).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("DREAM_WAITS_FOR_STD", "1").output().unwrap();
        let said = String::from_utf8(o.stderr).unwrap();
        (o.status.code() == Some(0), said.contains("[E0905]"), said.contains("\ncompare "), said)
    };
    let anew = std::sync::Mutex::new(vec![]);
    par_for(nobody * 2, 1, |i| {
        let (way, is_own) = (i / 2, i % 2 == 1);
        let steps = [
            step(nobody, "", "", false),
            step(way, "", "", true),
            step(nobody, turns, "", false),
            step(way, turns, "", false),
            step(way, "", "", true),
            step(nobody, "", "", false),
            step(nobody, "@only_with(called)\n", "", true),
            step(nobody, "", "", false),
            step(nobody, "@only_with(called)", "@only_with(sum)", true),
            step(nobody, "    deepens(mut sum)\n", "", false),
            step(way, "    deepens(mut sum)\n", "", false),
            step(nobody, "", "", false),
            step(nobody, "{ deeper(1u8, mut sum) }", "{ sum += called(1) }", false),
            step(nobody, "{ deeper(1u8, mut sum) }", "{\n    sum += called(1)\n    deeper(1u8, mut sum)\n}", false),
            step(nobody, "", "", false),
            (nobody, gone.clone(), false),
            (way, gone.clone(), false),
            step(nobody, "", "", false),
            (way, gone.clone(), false),
            step(way, "", "", true),
            step(nobody, "", "", false),
            (way, gone.clone(), false),
        ];
        let dir = fresh(&format!("checked-{i}"), &[]);
        let place = |file: &str| dir.join(if is_own { "" } else if file == "main.dream" { "app" } else { "walk" }).join("src").join(file);
        ["app/src", "walk/src"].iter().for_each(|d| std::fs::create_dir_all(dir.join(d)).unwrap());
        if is_own {
            std::fs::write(dir.join("dream.toml"), OF_AN_OFFICIAL_PACKAGE).unwrap();
        } else {
            std::fs::write(dir.join("dream.toml"), "[workspace]\nmembers = [\"walk\", \"app\"]\n").unwrap();
            std::fs::write(dir.join("walk/dream.toml"), OF_AN_OFFICIAL_PACKAGE).unwrap();
            std::fs::write(dir.join("app/dream.toml"), "[package]\nname = \"app\"\nversion = \"1.0.0\"\n\n[dependencies]\nwalk = { path = \"../walk\" }\n").unwrap();
        }
        let main_file = place("main.dream");
        for (i, (way, walk, is_refused)) in steps.iter().enumerate() {
            let main = format!("use walk\n\n{}", program(*way, "walk.called").replace("SAYS", "Out.println(\"{walk.sum()}\")"));
            std::fs::write(place("walk.dream"), walk).unwrap();
            std::fs::write(&main_file, main).unwrap();
            let is_named = walk.contains("    deepens(mut sum)\n") && walk.contains("deeper(1u8, mut sum)") && walk.contains(turns);
            for how in [&["check", "--time", "--cache=store"][..], &["check", "--time", "--no-cache"], &["build", "--debug", "--no-cache", "-o", "program"], &["build", "--debug", "--cache=store", "-o", "stepwise"], &["build", "-O", "--cache=store", "-o", "optimized"]] {
                let (is_right, is_endless, is_quick, said) = checks(&dir, &[how, &[main_file.to_str().unwrap()]].concat());
                let is_refused = *is_refused || is_own && is_named && how[0] == "check";
                assert_eq!((is_right, is_endless), (!is_refused, is_refused), "{} step {i} own {is_own} {how:?}: {said}", WAYS[*way].0);
                if how.contains(&"--cache=store") {
                    states::wait_until_nobody_writes(&dir.join("store"));
                }
                if !is_quick && !is_own && how.contains(&"--cache=store") && how[0] == "check" {
                    anew.lock().unwrap().push((i, WAYS[*way].0));
                }
            }
        }
    });
    let mut anew = anew.into_inner().unwrap();
    anew.sort_unstable();
    assert!(anew.iter().all(|a| a.0 == 0), "checks that did not rest on the one before: {anew:?}");
}

const NAMED: &str = "pub fn called(n: u32) -> u32 { n + 1 }

@only_with(called)
fn with_called(mut sum: u32) { sum += 100 }

pub fn sum() -> u32 {
    var sum = 1u32
    with_called(mut sum)
    sum
}
";

#[test]
fn a_build_after_a_function_was_named_by_another_or_no_longer_equals_a_clean_one() {
    let nameless = NAMED.replace("@only_with(called)\nfn with_called(mut sum: u32) { sum += 100 }\n\n", "").replace("    with_called(mut sum)\n", "");
    let not_called = NAMED.replace("    with_called(mut sum)\n", "");
    let always = NAMED.replace("@only_with(called)\n", "");
    let nobody = WAYS.len() - 1;
    let texts = [NAMED, &nameless, &not_called, &always];
    let orders: [&[(usize, bool)]; 6] = [&[(1, true), (0, true), (1, true)], &[(0, false), (1, true), (0, true)], &[(2, true), (0, true), (2, true)], &[(3, true), (0, true), (3, true), (0, true)], &[(1, false), (0, true), (0, false)], &[(0, true), (3, true), (1, true), (2, true), (0, true)]];
    let modes: [&[&str]; 3] = [&["--debug"], &["-O"], &["--release"]];
    par_for(nobody * orders.len() * modes.len(), 1, |i| {
        let (way, order, mode) = (i % nobody, orders[i / nobody % orders.len()], modes[i / nobody / orders.len()]);
        let dir = fresh(&format!("named-{i}"), &[("dream.toml", OF_AN_OFFICIAL_PACKAGE)]);
        for (step, (text, is_reached)) in order.iter().enumerate() {
            let main = program(if *is_reached { way } else { nobody }, "walk.called").replace("SAYS", "Out.println(\"{walk.sum()}\")");
            std::fs::write(dir.join("src/walk.dream"), texts[*text]).unwrap();
            std::fs::write(dir.join("src/main.dream"), format!("use walk\n\n{main}")).unwrap();
            let built = ["--cache=store", "--no-cache"].map(|how| {
                let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", how, "-o", "program", "src/main.dream"]).args(mode).current_dir(&dir).env("DREAM_WAITS_FOR_STD", "1").output().unwrap();
                succeeds(built, WAYS[way].0);
                (succeeds(Command::new(dir.join("program")).output().unwrap(), "program"), std::fs::read(dir.join("program")).unwrap())
            });
            assert_eq!(built[0].0, built[1].0, "{} {order:?} step {step} {mode:?}", WAYS[way].0);
            assert!(built[0].1 == built[1].1, "{} {order:?} step {step} {mode:?}: other bytes", WAYS[way].0);
        }
    });
}

const HIDDEN: &str = "trait Tool { fn use_it(self, n: i32) -> i32 needs Out }

struct Saw {}

struct Pen { size: i32 }

struct Note { size: i32 }

impl Tool for Saw {
    fn use_it(self, n: i32) -> i32
        needs Out
    { cut(n) }
}

impl Tool for Pen {
    fn use_it(self, n: i32) -> i32
        needs Out
    { self.size + n }
}

impl Tool for Note {
    fn use_it(self, n: i32) -> i32
        needs Out
    {
        Out.println(\"note {n}\")
        self.size - n
    }
}

@noinline
fn cut(n: i32) -> i32
    needs Out
{
    Out.println(\"cut {n}\")
    n * 2
}

fn weld(n: i32)
    needs Out
{
    Out.println(\"weld {n}\")
}

@only_with(cut)
fn sharpen()
    needs Out
{
    Out.println(\"sharpen\")
    let all: [view any Tool; 2] = [Note { size: 9 }, Pen { size: 1 }]
    for t in all { Out.println(\"{t.use_it(4)}\") }
}

@only_with(weld)
fn heat()
    needs Out
{
    Out.println(\"heat\")
}

pub fn all()
    needs Out
{
    sharpen()
    heat()
    let all: [view any Tool; 2] = [Saw {}, Pen { size: 5 }]
    for t in all { Out.println(\"{t.use_it(3)}\") }
}
";
const SAID_OF_HIDDEN: &str = "sharpen\nnote 4\n5\n5\ncut 3\n6\n8\n";

#[test]
fn what_a_trait_hides_brings_along_only_what_stands_with_it() {
    par_for(MODES.len(), 1, |i| {
        let dir = fresh(&format!("hidden-{i}"), &[("dream.toml", OF_AN_OFFICIAL_PACKAGE), ("src/walk.dream", HIDDEN), ("src/main.dream", "use walk\n\nfn main() needs Out { walk.all() }\n")]);
        assert_eq!(succeeds(dream(&dir, &[&["run"], MODES[i], &["src/main.dream"]].concat()), "a trait"), SAID_OF_HIDDEN, "{:?}", MODES[i]);
    });
}

#[test]
fn tasks_keep_time_however_the_program_reaches_what_waits() {
    par_for((WAYS.len() - 1) * MODES.len(), 1, |i| {
        let (way, mode) = (i / MODES.len(), MODES[i % MODES.len()]);
        let main = format!("{RESTS}{}", program(way, "rests").replace("SAYS", ""));
        let dir = fresh(&format!("rests-{i}"), &[("main.dream", &main)]);
        assert_eq!(succeeds(dream(&dir, &[&["run"], mode, &["main.dream"]].concat()), WAYS[way].0), "2\n", "{} {mode:?}", WAYS[way].0);
    });
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn a_program_holds_what_waits_for_tasks_and_what_asks_the_processor_only_where_it_uses_them() {
    let reads = |uses: &str, needs: &str, does: &str| format!("{uses}fn main()\n    needs Out, Fs, {needs}Alloc\n    fails IoError\n{{\n    var text = String.new()\n    for i in 0..100usize {{ text.push_str(\"zeile {{i}} für \") }}\n    Fs.write_text(\"lines.txt\", text)?\n    let back = Fs.read_text(\"lines.txt\")?\n    {does}\n    Out.println(\"{{back == text}}\")\n}}\n");
    let cases = [
        ("alone", reads("", "", ""), false, false),
        ("tasks", reads("", "Io, ", "let (a, b) = Io.both(|| Fs.read_text(\"lines.txt\") else { \"\" }, || { Io.yield() else {}; 1usize })\n    assert a.len == back.len && b == 1"), true, false),
        ("asks", reads("use std.cpu.has_carryless\n\n", "", "if has_carryless() { Out.print(\"\") }"), false, true),
    ];
    par_for(cases.len() * 2, 1, |i| {
        let ((name, main, has_tasks, asks), mode) = (&cases[i / 2], ["--small", "-O"][i % 2]);
        let dir = fresh(&format!("holds-{name}-{}", i % 2), &[("main.dream", main)]);
        succeeds(dream(&dir, &["build", mode, "main.dream", "-o", "main"]), name);
        assert_eq!(succeeds(Command::new(dir.join("main")).current_dir(&dir).output().unwrap(), name), "true\n", "{name} {mode}");
        let bytes = std::fs::read(dir.join("main")).unwrap();
        let holds = |what: &str| bytes.windows(what.len()).any(|w| w == what.as_bytes());
        assert_eq!(holds("std.task.wait_for\0"), *has_tasks, "{name} {mode}");
        assert_eq!(holds("std.str.first_mistake_wide\0"), *asks && mode == "-O", "{name} {mode}");
    });
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn a_program_that_gives_no_chunk_back_asks_no_cache_for_one() {
    let main = |body: &str| format!("fn dirty(turn: usize) -> usize\n    needs Alloc\n{{\n    var sum = 0usize\n    for size in [100usize, 70_000, 300_000, 1_500_000] {{\n        var block: Vec<u8> = [0; size]\n        for b in block {{ sum += b as usize }}\n        for i in 0..block.len {{ block[i] = (i + turn) as u8 | 1 }}\n        sum += block[size - 1] as usize & 1\n    }}\n    sum\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n{body}}}\n");
    let cases = [
        ("kept", main("    let zeros: Vec<u8> = [0; 300_000]\n    let ones: Vec<u8> = [1; 5000]\n    Out.println(\"{zeros[299_999] + ones[4999]}\")\n"), "1\n", false),
        ("given", main("    var sum = 0usize\n    for turn in 0..6usize {\n        provide Alloc = Arena {}\n        sum += dirty(turn)\n    }\n    Out.println(\"{sum}\")\n"), "24\n", true),
    ];
    par_for(cases.len() * 3, 1, |i| {
        let ((name, main, says, gives), mode) = (&cases[i / 3], ["--small", "-O", "--debug"][i % 3]);
        let dir = fresh(&format!("chunks-{name}-{}", i % 3), &[("main.dream", main)]);
        succeeds(dream(&dir, &["build", mode, "main.dream", "-o", "main"]), name);
        assert_eq!(succeeds(Command::new(dir.join("main")).output().unwrap(), name), *says, "{name} {mode}");
        let holds = std::fs::read(dir.join("main")).unwrap().windows(21).any(|w| w == b"std.alloc.Cache.take\0");
        assert_eq!(holds, *gives || mode == "--debug", "{name} {mode}");
    });
}

#[cfg(unix)]
#[test]
fn a_library_holds_what_stands_with_the_functions_it_exports() {
    let has_c = Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success());
    if !has_c {
        return told::skipped("programs in C with a library of Dream", "this system has no cc");
    }
    const PROGRAM: &str = "#include <stdint.h>\n#include <stdio.h>\nuint32_t called_by_c(uint32_t);\nuint32_t sum_by_c(void);\nuint32_t rests_by_c(uint32_t);\nint main() { printf(\"%u %u %u\\n\", called_by_c(1), sum_by_c(), rests_by_c(5)); }\n";
    let shared = if cfg!(target_os = "macos") { "liba.dylib" } else { "liba.so" };
    let origin = if cfg!(target_os = "macos") { "-Wl,-rpath,@loader_path" } else { "-Wl,-rpath,$ORIGIN" };
    let forms = [shared, "liba.a"];
    par_for(forms.len() * MODES.len(), 1, |i| {
        let (form, mode) = (forms[i / MODES.len()], MODES[i % MODES.len()]);
        let library = format!("@trusted\n\nuse walk\n{RESTS}\npub foreign fn called_by_c(n: u32) -> u32 {{ walk.called(n) }}\n\npub foreign fn sum_by_c() -> u32 {{ walk.sum() }}\n\npub foreign fn rests_by_c(n: u32) -> u32 {{ rests(n) }}\n");
        let dir = fresh(&format!("library-{i}"), &[("dream.toml", OF_AN_OFFICIAL_PACKAGE), ("src/walk.dream", WALK), ("src/a.dream", &library), ("use.c", PROGRAM)]);
        succeeds(dream(&dir, &[&["build", "--accept-assume"], mode, &["src/a.dream", "-o", form]].concat()), form);
        succeeds(Command::new("cc").args(["-pthread", "use.c", form, origin, "-o", "in_c"]).current_dir(&dir).output().unwrap(), "cc");
        assert_eq!(succeeds(Command::new(dir.join("in_c")).output().unwrap(), "the program in C"), "2 11015 2\n", "{form} {mode:?}");
    });
}

#[test]
fn only_std_and_what_comes_with_the_compiler_leaves_calls_out() {
    let main = "use wander\n\nfn main() needs Out { Out.println(\"{wander.sum()}\") }\n";
    let dir = fresh("another", &[("dream.toml", OF_ANOTHER), ("src/wander.dream", WALK), ("src/main.dream", main), ("src/one.dream", "@only_with(main)\nfn one() {}\n\nfn main() { one() }\n")]);
    for (file, refused) in [("src/main.dream", 6), ("src/wander.dream", 6), ("src/one.dream", 1)] {
        let o = dream(&dir, &["check", file]);
        let said = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(o.status.code() == Some(1) && said.contains("`@only_with` can only be used inside std") && said.contains(&format!("\n{refused} error")), "{file}: {said}");
        assert!(!said.contains("@small"), "{file}: {said}");
    }
}

#[test]
fn a_function_that_gives_something_is_never_left_out() {
    let text = "pub fn asks() -> u32 { 1 }

struct Asker { n: u32 }

@only_with(asks)
fn gives() -> u32 { 2 }

@only_with(asks)
fn promises(mut n: u32)
    ensures n == 4
{
    n = 4
}

@only_with(asks)
fn fails_too()
    fails MacroError
{
}

@only_with(asks)
fn takes(move xs: Vec<u32>) {}

@only_with
fn names_nothing() {}

@only_with(1 + 2)
fn names_a_number() {}

@only_with(nowhere)
fn names_what_is_not_there() {}

@only_with(Asker)
fn names_a_type() {}

@only_with(asks)
fn good(mut n: u32) { n = 5 }

fn counts_on_the_call() -> u32
    ensures result == 5
{
    var n = 4u32
    good(mut n)
    n
}
";
    let dir = fresh("wrong", &[("dream.toml", OF_AN_OFFICIAL_PACKAGE), ("src/walk.dream", text)]);
    let o = dream(&dir, &["check", "src/walk.dream"]);
    let said = String::from_utf8_lossy(&o.stderr);
    let told = |what: &str| assert!(said.contains(what), "{what} is not in\n{said}");
    assert_eq!(o.status.code(), Some(1));
    ["walk.dream:5:1", "walk.dream:8:1", "walk.dream:15:1", "walk.dream:21:1", "only a function that gives and promises nothing can be `@only_with` others"].iter().for_each(|w| told(w));
    ["walk.dream:24:1", "walk.dream:27:1", "`@only_with` takes the names of functions, as in"].iter().for_each(|w| told(w));
    ["walk.dream:30:12", "walk.dream:33:12", "`@only_with` takes the names of functions that stand in modules", "E0701"].iter().for_each(|w| told(w));
}
