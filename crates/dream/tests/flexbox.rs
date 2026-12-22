use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

fn example() -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/flexbox.dream")).unwrap()
}

fn written(name: &str, source: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("flexbox").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("flexbox.dream");
    std::fs::write(&file, source).unwrap();
    file
}

fn compiler(args: &[&str], file: &Path) -> (bool, String) {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("flexbox/proofs");
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_CACHE", cache).args(args).arg(file).output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stdout).into_owned() + &String::from_utf8_lossy(&ran.stderr))
}

const BROKEN: &[(&str, &str, &str)] = &[
    ("            if path.len == 1 {\n                n.resize = true\n", "            if path.len == 1 {\n", "`n.size == fit(n.style, totals(n.style.axis, n.kids))` unless `n.resize`"),
    ("            n.loose_below = true\n            if path", "            if path", "`!n.kids[j].loose` for every `j` in `0..n.kids.len` unless `n.loose_below`"),
    ("if measure(mut n.kids[i]) { changed = true }", "let _ = measure(mut n.kids[i])", "changed == (exists k in 0..i: old(n).kids[k].size != n.kids[k].size)"),
    ("            n.resize = true\n            n.loose = true\n        } else {", "            n.resize = true\n        } else {", "n.loose"),
    (" || n.kids[i].frame != r {", " {", "n.kids[k].frame == place(n.style, inside, t, old(n).kids, k)"),
    ("    if room(n.frame) != room(frame) { n.loose = true }\n", "", "room(old(n).frame) != room(n.frame)"),
    ("            at = after(n.style, at, r)\n", "", "at == offset(n.style, inside, t, old(n).kids[..i])"),
    ("        n.loose = false\n        n.loose_below = false\n        ghost n.placings", "        n.loose_below = false\n        ghost n.placings", "settled(n)"),
    ("        n.resize = false\n        ghost n.sizings += 1\n", "        n.resize = false\n", "n.sizings"),
    ("self.done + marks(self.root) <= 4 * self.edits", "self.done + marks(self.root) <= 3 * self.edits", "<= 3 * self.edits"),
    ("+ 2 * one(a[n].size != c[n].size) +", "+ one(a[n].size != c[n].size) +", "work_in(c)"),
    ("            n.kids.remove(at)\n", "            n.kids.remove(0)\n", "identical(n.kids[k], old(n).kids[k])"),
    ("    ensures laid_out(n, frame) && exact(old(n), n)\n", "    ensures laid_out(n, frame) && exact(old(n), n) && 1 == 2\n", "1 == 2"),
];

#[test]
fn a_broken_engine_is_not_proven() {
    let source = example();
    let (passed, told) = compiler(&["check"], &written("whole", &source));
    assert!(passed, "{told}");
    let wrong = par_map(BROKEN.len(), 4, |i| {
        let (from, to, missing) = BROKEN[i];
        assert!(source.contains(from), "the example has changed: {from}");
        let (passed, told) = compiler(&["check"], &written(&format!("broken{i}"), &source.replacen(from, to, 1)));
        let named = told.lines().any(|l| l.trim_start().starts_with("missing: ") && l.contains(missing));
        (passed || !named).then(|| format!("{from}\n->\n{to}\n{told}"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_proof_of_the_engine_is_checked_again() {
    let (passed, told) = compiler(&["check", "--check-proofs", "--no-cache"], &written("checked", &example()));
    assert!(passed && !example().contains("assume"), "{told}");
}

fn indent(line: &str) -> usize {
    line.len() - line.trim_start().len()
}

fn end_of_statement(lines: &[&str], from: usize) -> usize {
    let mut depth = 0;
    for (at, line) in lines.iter().enumerate().skip(from) {
        depth += line.matches(['(', '[', '{']).count() as i32 - line.matches([')', ']', '}']).count() as i32;
        let next = lines[at + 1];
        if depth == 0 && (next.is_empty() || indent(next) <= indent(lines[from])) {
            return at + 1;
        }
    }
    lines.len()
}

fn without_proofs(source: &str) -> String {
    let lines: Vec<&str> = source.lines().chain([""]).collect();
    let (mut out, mut at) = (String::new(), 0);
    while at + 1 < lines.len() {
        let text = lines[at].trim_start();
        let word = text.split(' ').next().unwrap();
        if ["ghost", "assert", "requires", "ensures", "invariant"].contains(&word) {
            at = end_of_statement(&lines, at);
            if text.starts_with("ghost fn") && lines[at].starts_with(['{', ' ']) {
                at += lines[at..].iter().position(|l| *l == "}").unwrap() + 1;
            }
            continue;
        }
        if !(text.contains("ings: 0")) {
            out += &lines[at].replace(", edits: 0, added, changed: 0, done: 0", "");
            out.push('\n');
        }
        at += 1;
    }
    out
}

#[test]
fn contracts_and_ghosts_leave_no_instruction_behind() {
    let (proven, plain) = (written("proven", &example()), written("plain", &without_proofs(&example())));
    let left = std::fs::read_to_string(&plain).unwrap();
    assert!(!["ghost", "invariant", "ensures", "assert"].iter().any(|w| left.contains(w)), "{left}");
    for mode in ["--debug", "--release"] {
        let code = |file: &Path| {
            let (built, listing) = compiler(&["build", mode, "--no-cache", "--emit=asm", "-o", file.with_extension(&mode[2..]).to_str().unwrap()], file);
            assert!(built, "{listing}");
            listing
        };
        let (a, b) = (code(&proven), code(&plain));
        assert!(a.lines().count() > 1000 && a == b, "{mode}: {} and {} lines", a.lines().count(), b.lines().count());
    }
}
