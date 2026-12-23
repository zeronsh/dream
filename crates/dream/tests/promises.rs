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
    let text = std::fs::read_to_string(repository().join(format!("{module}.dream"))).unwrap();
    text.lines().filter_map(|l| l.strip_prefix("test \"")?.split_once('"')).map(|(name, _)| name.to_string()).collect()
}

#[test]
fn std_does_nothing_undefined_in_its_tests() {
    let long = ["std/sort", "std/json", "std/alloc", "std/map", "packages/regex/src/regex/glob", "std/index"];
    let takes_too_long = [
        "documents of a file", "the index judges as a careful walk does", "texts in every pattern", "sorting integers", "sorting integers whose digits are few, far apart or in clumps", "every small input is sorted", "every sequence of answers keeps every element",
        "sorting inside a sort",
    ];
    let short = [
        "std/address", "std/aes", "std/big", "std/btree", "std/bytes", "std/calendar", "std/char", "std/checksum", "std/collections", "std/derive", "std/dice", "std/digest", "std/flags", "std/float", "std/fmt", "std/gzip", "std/hash", "packages/walk/src/walk/ignore", "std/io", "std/iter", "std/jsonindex", "std/math", "std/mem", "std/modular", "std/num", "std/option", "std/pack", "std/path", "packages/regex/src/regex/patternexact", "packages/regex/src/regex/patternliterals", "packages/regex/src/regex/patternsteps", "packages/regex/src/regex/patternsyntax", "std/places", "std/ptr", "std/rand", "std/range", "std/refs", "packages/regex/src/regex", "std/result", "std/ring", "std/room", "std/rt", "std/seal", "std/simd", "std/slice", "std/space", "std/special", "std/str", "std/string", "std/sync", "packages/terminal/src/terminal", "std/time", "std/traits", "std/vdso", "std/vec", "std/wide", "std/url",
    ];
    let mut runs: Vec<(&str, Option<String>)> = long.iter().flat_map(|m| names_of_tests(m).into_iter().map(move |name| (*m, Some(name)))).collect();
    let all = runs.len();
    runs.retain(|r| !takes_too_long.contains(&r.1.as_deref().unwrap()));
    assert_eq!(all - runs.len(), takes_too_long.len());
    assert!(long.iter().all(|m| runs.iter().filter(|r| r.0 == *m).count() > 1));
    runs.extend(short.map(|m| (m, None)));
    let ran = par_map(runs.len(), 1, |i| {
        let (module, name) = &runs[i];
        let file = format!("{module}.dream");
        dream(&["test", "--interp", &file].into_iter().chain(name.as_deref()).collect::<Vec<_>>())
    });
    for (run, ran) in runs.iter().zip(&ran) {
        let said = text(ran);
        assert!(ran.status.success() && said.contains(" passed, 0 failed") && !said.starts_with("0 passed"), "{run:?}: {said}");
    }
}
