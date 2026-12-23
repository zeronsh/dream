use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn text(o: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))
}

fn dream(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(repository()).env("NO_COLOR", "1").output().unwrap()
}

#[test]
fn a_broken_requirement_of_std_stops_the_program() {
    let program = "tests/promises/broken_requirements.dream";
    let cases = std::fs::read_to_string(repository().join(program)).unwrap().lines().filter(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit())).count();
    assert!(cases > 30);
    for mode in ["--debug", "-O"] {
        let output = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("broken{mode}"));
        let built = dream(&["build", program, mode, "-o", output.to_str().unwrap()]);
        assert!(built.status.success(), "{}", text(&built));
        for case in 0..=cases {
            let ran = Command::new(&output).arg(case.to_string()).output().unwrap();
            let said = text(&ran);
            let right = if case == cases { said == "none left\n" } else { ran.status.code() == Some(101) && said.contains(" requires `") && !said.contains("it went on") };
            assert!(right, "case {case} {mode}: {said}");
        }
    }
}

fn names_of_tests(module: &str) -> Vec<String> {
    let text = std::fs::read_to_string(repository().join(format!("std/{module}.dream"))).unwrap();
    text.lines().filter_map(|l| l.strip_prefix("test \"")?.split_once('"')).map(|(name, _)| name.to_string()).collect()
}

#[test]
fn std_does_nothing_undefined_in_its_tests() {
    let long = ["sort", "json", "alloc", "map", "glob", "index"];
    let takes_too_long = [
        "documents of a file", "the index judges as a careful walk does", "texts in every pattern", "sorting integers", "sorting integers whose digits are few, far apart or in clumps", "every small input is sorted", "every sequence of answers keeps every element",
        "sorting inside a sort",
    ];
    let short = [
        "address", "aes", "big", "btree", "bytes", "calendar", "char", "checksum", "collections", "derive", "dice", "digest", "flags", "float", "fmt", "gzip", "hash", "ignore", "io", "iter", "jsonindex", "math", "mem", "modular", "num", "option", "pack",
        "path", "patternexact", "patternliterals", "patternsteps", "patternsyntax", "places", "ptr", "rand", "range", "refs", "regex", "result", "ring", "room", "rt", "seal", "simd", "slice", "space", "special", "str", "string", "sync", "terminal", "time",
        "traits", "vdso", "vec", "wide",
    ];
    let mut runs: Vec<(&str, Option<String>)> = long.iter().flat_map(|m| names_of_tests(m).into_iter().map(move |name| (*m, Some(name)))).collect();
    let all = runs.len();
    runs.retain(|r| !takes_too_long.contains(&r.1.as_deref().unwrap()));
    assert_eq!(all - runs.len(), takes_too_long.len());
    assert!(long.iter().all(|m| runs.iter().filter(|r| r.0 == *m).count() > 1));
    runs.extend(short.map(|m| (m, None)));
    let ran = par_map(runs.len(), 1, |i| {
        let (module, name) = &runs[i];
        let file = format!("std/{module}.dream");
        dream(&["test", "--interp", &file].into_iter().chain(name.as_deref()).collect::<Vec<_>>())
    });
    for (run, ran) in runs.iter().zip(&ran) {
        let said = text(ran);
        assert!(ran.status.success() && said.contains(" passed, 0 failed") && !said.starts_with("0 passed"), "{run:?}: {said}");
    }
}
