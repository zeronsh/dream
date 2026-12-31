#[allow(dead_code)]
#[path = "common/places.rs"]
mod places;
#[path = "common/skipped.rs"]
mod told;

use dream_base::par::par_map_large;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const PROGRAM: &str = "@noinline\nfn sum(xs: [u32]) -> u32 {\n    var s = 0u32\n    for x in xs { s = s +% twice(x) }\n    s\n}\n\nfn twice(x: u32) -> u32 { x *% 2 +% other(x) }\n\n@noinline\nfn other(x: u32) -> u32 { x ^ 5 }\n\nfn main() needs Out, Alloc {\n    var all: Vec<u32> = []\n    for i in 0..100u32 { all.push(i) }\n    Out.println(\"sum {sum(all[..])}\")\n}\n";
const SAYS: &str = "sum 14866\n";
const CELL: &str = "struct Cell { n: u32 }\nimpl Cell { fn place(mut self) -> mut u32 { self.n } }\n";
const STOPS: &str = "a compiler with debug assertions stops at the mistake";
const TOLD: &str = "warning: the compiler made a mistake while it optimized ";

struct Place(PathBuf);

impl Place {
    fn new(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fallback").join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        let place = Place(places::whole(&folder));
        place.write("a.dream", PROGRAM);
        place
    }
    fn write(&self, path: &str, text: &str) {
        let at = self.0.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    fn command(&self, args: &[&str], broken: Option<&str>) -> Command {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
        c.args(args).current_dir(&self.0).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("XDG_CACHE_HOME", self.0.join(".dream/of_user")).env_remove("DREAM_VERIFY").env_remove("DREAM_BREAK");
        broken.into_iter().for_each(|b| _ = c.env("DREAM_BREAK", b));
        c
    }
    fn dream(&self, args: &[&str], broken: Option<&str>) -> Output {
        self.command(args, broken).output().unwrap()
    }
    fn built(&self, args: &[&str], broken: Option<&str>) -> (Vec<u8>, String) {
        let output = self.0.join("made");
        let _ = std::fs::remove_file(&output);
        let made = self.dream(&[&["build", "a.dream", "-o", "made"], args].concat(), broken);
        let said = err(&made);
        assert!(made.status.success(), "{args:?} {broken:?}: {said}");
        let ran = Command::new(&output).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stdout), SAYS, "{args:?} {broken:?}");
        (std::fs::read(&output).unwrap(), said)
    }
}

fn err(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn is_told_once(said: &str, names: &str) -> bool {
    said.matches(TOLD).count() == 1 && said.contains(&format!("{TOLD}{names}, so ")) && said.matches("Please report it at https://").count() == 1 && said.lines().count() == 1
}

#[test]
fn a_function_that_breaks_the_optimizer_is_built_without_it() {
    let stages = ["middle:a.sum", "scan:a.sum", "complete:a.sum", "handover:a.sum", "code:a.sum", "middle:a.other", "code:a.other", "code:start"];
    let ways: Vec<(&str, &str)> = stages.iter().flat_map(|s| [(*s, "-O"), (*s, "--small")]).collect();
    par_map_large(ways.len(), |i| {
        let (broken, how) = ways[i];
        let place = Place::new(&format!("each{i}"));
        if cfg!(debug_assertions) {
            let made = place.dream(&["build", "a.dream", "-o", "made", how, "--no-cache"], Some(broken));
            assert!(!made.status.success() && err(&made).contains("internal compiler error"), "{}", err(&made));
            return told::skipped("builds behind a mistake of the optimizer", STOPS);
        }
        let name = broken.split_once(':').unwrap().1;
        let [one, many] = ["-j1", "-j8"].map(|jobs| place.built(&[how, "--no-cache", jobs], Some(broken)));
        assert!(is_told_once(&one.1, &format!("`{name}`")), "{broken} {how}: {}", one.1);
        assert!(one == many, "{broken} {how}: another program with more threads, or other words\n{}", many.1);
        let whole = place.built(&[how, "--no-cache"], None);
        assert!(whole.1.is_empty() && whole.0 != one.0, "{}", whole.1);
    });
}

#[test]
fn a_mistake_is_told_again_and_leaves_nothing_behind() {
    if cfg!(debug_assertions) {
        return told::skipped("builds behind a mistake of the optimizer", STOPS);
    }
    let place = Place::new("kept");
    let whole = place.built(&["-O", "--no-cache"], None).0;
    for _ in 0..3 {
        assert!(is_told_once(&place.built(&["-O"], Some("complete:a.sum")).1, "`a.sum`"));
    }
    let after = place.built(&["-O"], None);
    assert!(after.0 == whole && after.1.is_empty(), "{}", after.1);
    place.write("a.dream", &PROGRAM.replace("s +% twice(x)", "twice(x) +% s"));
    assert!(is_told_once(&place.built(&["-O"], Some("complete:a.sum")).1, "`a.sum`"));
    place.write("a.dream", PROGRAM);
    let after = place.built(&["-O"], None);
    assert!(after.0 == whole && after.1.is_empty(), "{}", after.1);
}

#[test]
fn a_mistake_that_belongs_to_no_function_leaves_the_whole_program_as_it_is_written() {
    if cfg!(debug_assertions) {
        return told::skipped("builds behind a mistake of the optimizer", STOPS);
    }
    for how in ["-O", "--small"] {
        let said = Place::new(&format!("whole{how}")).built(&[how, "--no-cache"], Some("whole:*")).1;
        assert!(is_told_once(&said, "this program"), "{said}");
    }
}

#[test]
fn the_same_mistake_stops_a_compiler_that_checks_itself() {
    let place = Place::new("strict");
    for checks in ["0", "1"] {
        let made = place.command(&["build", "a.dream", "-O", "--no-cache"], Some("complete:a.sum")).env("DREAM_VERIFY", checks).output().unwrap();
        assert_eq!(made.status.code(), Some(70), "{}", err(&made));
        assert!(err(&made).contains("internal compiler error: panicked at") && err(&made).contains("`a.sum` is broken on purpose"), "{}", err(&made));
    }
}

#[test]
fn what_was_said_before_a_mistake_is_not_said_again() {
    if cfg!(debug_assertions) {
        return told::skipped("builds behind a mistake of the optimizer", STOPS);
    }
    let place = Place::new("said");
    place.write("a.dream", &(CELL.to_owned() + &PROGRAM.replace("fn main() needs Out, Alloc {\n", "fn main() needs Out, Alloc {\n    var c = Cell { n: 1 }\n    let was = c.place()\n    c.n = 5\n    assert was < 9\n")));
    let whole = place.built(&["-O", "--no-cache"], None).1;
    let said = place.built(&["-O", "--no-cache"], Some("middle:a.sum")).1;
    let others: String = said.lines().filter(|l| !l.starts_with(TOLD)).map(|l| format!("{l}\n")).collect();
    assert!(said.contains(TOLD));
    assert!(whole.contains("W0528") && others == whole, "{said}\n--- instead of\n{whole}");
}

#[test]
fn programs_for_the_web_and_programs_of_a_workspace_are_built_too() {
    if cfg!(debug_assertions) {
        return told::skipped("builds behind a mistake of the optimizer", STOPS);
    }
    let place = Place::new("web");
    let made = place.dream(&["build", "a.dream", "-O", "--no-cache", "--target=wasm32-wasi", "-o", "a.wasm"], Some("middle:a.sum"));
    assert!(made.status.success() && is_told_once(&err(&made), "`a.sum`") && place.0.join("a.wasm").is_file(), "{}", err(&made));
    let place = Place::new("workspace");
    place.write("dream.toml", "[workspace]\nmembers = [\"apps\"]\n");
    place.write("apps/shop/main.dream", PROGRAM);
    place.write("apps/desk/main.dream", "fn main() needs Out { Out.println(\"desk\") }\n");
    std::fs::remove_file(place.0.join("a.dream")).unwrap();
    for new in ["built now", "1 built now"] {
        let made = place.dream(&["build", "-O"], Some("complete:main.sum"));
        assert!(String::from_utf8_lossy(&made.stdout).ends_with(&format!(": {new}\n")), "{}", String::from_utf8_lossy(&made.stdout));
        assert!(made.status.success() && is_told_once(&err(&made), "`main.sum`"), "{}", err(&made));
    }
    let made = place.dream(&["build", "-O"], None);
    assert!(made.status.success() && err(&made).is_empty(), "{}", err(&made));
}

fn names_of(ir: &str) -> Vec<String> {
    ir.lines().filter_map(|l| {
        let name = l.strip_prefix("func @")?;
        Some(match name.strip_prefix('"') {
            Some(quoted) => quoted.split_once('"')?.0.to_owned(),
            None => name.split_once('(')?.0.to_owned(),
        })
    }).collect()
}

const NEWER_CPU: &str = if cfg!(target_arch = "aarch64") { "--cpu=neoverse-n1" } else { "--cpu=x86-64-v3" };

#[test]
fn functions_on_the_plain_way_and_optimized_ones_call_each_other() {
    const EACH: usize = 24;
    let repository = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap();
    let mut all: Vec<PathBuf> = std::fs::read_dir(repository.join("tests/run")).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream") && std::fs::read_to_string(p.with_extension("expect")).is_ok_and(|t| !t.starts_with("== "))).collect();
    all.sort();
    let some: Vec<&PathBuf> = all.iter().step_by(EACH).collect();
    let place = Place::new("mixed");
    let failed: Vec<String> = par_map_large(some.len(), |i| {
        let (file, how) = (some[i].to_str().unwrap(), [NEWER_CPU, "--small", "--cpu=native"][i % 3]);
        let common = ["build", file, "--release", how, "--no-cache", "--locked", "--accept-assume"];
        let ir = place.command(&[&common[..], &["--emit=ir"]].concat(), None).env("DREAM_OPT_LEVEL", "0").output().unwrap();
        let names = names_of(&String::from_utf8_lossy(&ir.stdout));
        assert!(!names.is_empty(), "{file}: {}", err(&ir));
        let careful = names.iter().skip(i / 3 % 2).step_by(2).fold("none".to_owned(), |all, n| format!("{all}\n{n}\twanted"));
        let output = place.0.join(format!("mixed{i}{}", std::env::consts::EXE_SUFFIX));
        let made = place.command(&[&common[..], &["-o", output.to_str().unwrap()]].concat(), None).env("DREAM_VERIFY", "1").env("DREAM_CAREFUL", careful).output().unwrap();
        let wanted = std::fs::read_to_string(some[i].with_extension("expect")).unwrap();
        let ran = made.status.success().then(|| Command::new(&output).current_dir(&repository).output().unwrap());
        let _ = std::fs::remove_file(&output);
        match ran {
            Some(ran) if ran.status.success() && ran.stdout == wanted.as_bytes() => None,
            Some(ran) => Some(format!("{file} {how}: {:?} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), err(&ran))),
            None => Some(format!("{file} {how}: {}", err(&made))),
        }
    }).into_iter().flatten().collect();
    assert!(some.len() > 20 && failed.is_empty(), "{} of {}\n{}", failed.len(), some.len(), failed.join("\n"));
}

#[cfg(target_os = "linux")]
fn starts_nothing(c: &mut Command) {
    use std::os::unix::process::CommandExt;
    unsafe extern "C" {
        fn setrlimit(resource: i32, limits: *const [u64; 2]) -> i32;
    }
    const PROCESSES: i32 = 6;
    unsafe { c.pre_exec(|| if setrlimit(PROCESSES, &[1, 1]) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) }) };
}

#[test]
fn a_compiler_goes_on_with_the_threads_that_start() {
    const MACROS: &str = "@derive(Debug, Eq, Clone)\nstruct Point { x: i32, y: i32 }\nconst SIDES: usize = 3 * 4\nmacro deep(input: Tokens) -> Code { quote { $(down(20000)) } }\ncomptime fn down(n: i32) -> i32 { if n == 0 { 7 } else { down(n - 1) } }\nfn main() needs Out {\n    let p = Point { x: 1, y: deep! {} }\n    Out.println(\"{p:?} {SIDES}\")\n}\ntest \"equal\" { assert Point { x: 1, y: 2 } == Point { x: 1, y: 2 } }\ntest \"sides\" { assert [0; SIDES].len == 12 }\n";
    let orders: &[&[&str]] = &[
        &["build", "a.dream", "-O", "--no-cache", "-o", "made"],
        &["build", "a.dream", "--debug", "-o", "made"],
        &["run", "--no-cache", "a.dream"],
        &["run", "--interp", "--no-cache", "a.dream"],
        &["test", "a.dream", "--debug", "--no-cache"],
        &["test", "a.dream", "--interp", "--no-cache"],
        &["check", "a.dream", "--release", "--no-cache"],
        &["fmt", "a.dream"],
    ];
    let said = |o: &Output| (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned(), err(o));
    par_map_large(orders.len(), |i| {
        let order = orders[i];
        let ran = |limit: &dyn Fn(&mut Command)| {
            let place = Place::new(&format!("threads{i}"));
            place.write("a.dream", MACROS);
            let mut c = place.command(order, None);
            limit(&mut c);
            (said(&c.output().unwrap()), std::fs::read(place.0.join("made")).ok())
        };
        let expected = ran(&|_| {});
        assert_eq!(expected.0.0, Some(0), "{order:?}: {}", expected.0.2);
        for starts in [0, 1, 2, 3, 5] {
            let got = ran(&|c| _ = c.env("DREAM_THREADS_THAT_START", starts.to_string()));
            assert_eq!(got.0, expected.0, "{order:?} with {starts} threads");
            assert!(got.1 == expected.1, "{order:?} with {starts} threads makes another program");
        }
        #[cfg(target_os = "linux")]
        if order[0] != "test" && order[0] != "run" || order[1] == "--interp" || order[2] == "--interp" {
            let got = ran(&starts_nothing);
            assert_eq!(got.0, expected.0, "{order:?} with one process");
            assert!(got.1 == expected.1, "{order:?} with one process makes another program");
        }
    });
}
