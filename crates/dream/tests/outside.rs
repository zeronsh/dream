#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]

use dream_base::par::par_for;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;

fn suites() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench/outside").canonicalize().unwrap()
}

fn built(source: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("outside");
    std::fs::create_dir_all(&dir).unwrap();
    let to = dir.join(source.replace(['/', '.'], "-"));
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--no-cache", source, "-o"]).arg(&to).current_dir(suites()).output().unwrap();
    assert!(o.status.success(), "{source}\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    to
}

fn output(program: &Path, args: &[&str], input: Option<&Path>) -> Vec<u8> {
    let input = input.map_or(Stdio::null(), |path| File::open(path).unwrap().into());
    let o = Command::new(program).args(args).stdin(input).output().unwrap();
    assert!(o.status.success(), "{} {args:?}: {}", program.display(), String::from_utf8_lossy(&o.stderr));
    o.stdout
}

#[test]
fn programs_of_other_suites_write_what_the_suites_expect() {
    const SMALL: [(&str, &str, Option<&str>); 18] = [
        ("game/binarytrees", "10", None),
        ("game/fannkuchredux", "7", None),
        ("game/fannkuchredux_vectors", "7", None),
        ("game/fasta", "1000", None),
        ("game/knucleotide", "0", Some("game/expect/fasta.txt")),
        ("game/mandelbrot", "200", None),
        ("game/mandelbrot_vectors", "200", None),
        ("game/nbody", "1000", None),
        ("game/nbody_vectors", "1000", None),
        ("game/pidigits", "30", None),
        ("game/regexredux", "0", Some("game/expect/fasta.txt")),
        ("game/revcomp", "0", Some("game/expect/fasta.txt")),
        ("game/spectralnorm", "100", None),
        ("game/spectralnorm_vectors", "100", None),
        ("plb2/nqueen", "8", None),
        ("plb2/matmul", "90", None),
        ("plb2/sudoku", "1", None),
        ("plb2/bedcov", "20000", None),
    ];
    let failures = Mutex::new(vec![]);
    par_for(SMALL.len(), 1, |i| {
        let (name, size, input) = SMALL[i];
        let found = output(&built(&format!("{name}.dream")), &[size], input.map(|p| suites().join(p)).as_deref());
        let (suite, problem) = name.split_once('/').unwrap();
        let wanted = suites().join(suite).join("expect").join(format!("{}.txt", problem.trim_end_matches("_vectors")));
        if found != std::fs::read(wanted).unwrap() {
            failures.lock().unwrap().push(name);
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(failures.is_empty(), "other output than expected: {failures:?}");
}

#[test]
fn the_benchmarks_of_are_we_fast_yet_find_their_results_right() {
    const SMALL: [(&str, &str); 14] = [
        ("Bounce", "1"),
        ("CD", "10"),
        ("DeltaBlue", "20"),
        ("Havlak", "15"),
        ("Json", "1"),
        ("List", "1"),
        ("Mandelbrot", "1"),
        ("NBody", "1"),
        ("Permute", "1"),
        ("Queens", "1"),
        ("Richards", "1"),
        ("Sieve", "1"),
        ("Storage", "1"),
        ("Towers", "1"),
    ];
    let harness = built("awfy/harness.dream");
    par_for(SMALL.len(), 1, |i| {
        let (name, inner) = SMALL[i];
        let text = String::from_utf8(output(&harness, &[name, "1", inner], None)).unwrap();
        assert!(text.contains(&format!("{name}: iterations=1 average")), "{text}");
    });
}
