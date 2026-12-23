use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/spineless")
}

fn copied(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("spineless").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for file in example().read_dir().unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "dream")) {
        std::fs::copy(&file, folder.join(file.file_name().unwrap())).unwrap();
    }
    folder
}

fn compiler(args: &[&str], program: &Path) -> (bool, String) {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("spineless/proofs");
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_CACHE", cache).args(args).arg(program).output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stdout).into_owned() + &String::from_utf8_lossy(&ran.stderr))
}

const BROKEN: &[(&str, &str, &str)] = &[
    ("blocks.dream", "size[8 * b + 7] as i64\n", "0\n"),
    ("blocks.dream", "max(rule.least as i64, min(content, rule.most as i64)) as i32", "max(rule.least as i64, content) as i32"),
    ("tree.dream", "else { self.next[self.last[box]] = b }", "else {}"),
    ("side.dream", "a.late.mark(t.first[t.owner[box / 8]])", "a.late.mark(box / 8)"),
    ("side.dream", "    a.late.clear(list)\n", ""),
    ("side.dream", "    size[box] = v\n", "    size[box] = size[box]\n"),
    ("side.dream", "ghost a.trace.turns = trace.turns + 1\n", "\n"),
    ("share.dream", "if t.first[s] != 0 { r.low.mark(t.first[s]) }\n", "\n"),
    ("share.dream", "if r.asks[s] { r.asked.mark(s / 8) }\n", "\n"),
    ("level.dream", "if used <= room { low = t }", "if used < room { low = t }"),
    ("axis.dream", "if pull != 0 { a.share.bends[p] = true }", ""),
    ("styling.dream", "if kids == 0 || !a.side.rules[p].along { return }", "if !a.side.rules[p].along { return }"),
    ("marks.dream", "(63 - w.leading_zeros()) as usize", "w.trailing_zeros() as usize"),
    ("places.dream", "look.padding as i64 + margin as i64 + at\n", "look.padding as i64 + at\n"),
    ("layout.dream", "look.words.height,\n", "look.words.width,\n"),
    ("page.dream", "        self.seen[s] = room\n", ""),
    ("page.dream", "        self.measure()\n", ""),
    ("page.dream", "max(0, width - 2 * (look.margin + look.padding))", "max(0, width - 2 * look.padding)"),
    ("print.dream", "if next <= room as i64 {", "if next < room as i64 {"),
];

#[test]
fn a_mistake_in_the_engine_is_not_proven() {
    let (passed, told) = compiler(&["check"], &copied("right").join("main.dream"));
    assert!(passed, "{told}");
    let wrong = par_map(BROKEN.len(), 1, |i| {
        let (file, from, to) = BROKEN[i];
        let folder = copied(&format!("broken{i}"));
        let text = std::fs::read_to_string(folder.join(file)).unwrap();
        assert!(text.contains(from), "the example has changed: {from}");
        std::fs::write(folder.join(file), text.replacen(from, to, 1)).unwrap();
        let (passed, told) = compiler(&["check"], &folder.join("main.dream"));
        (passed || !told.contains("error E07")).then(|| format!("{from}\n->\n{to}\n{told}"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn no_check_is_left_in_the_engine() {
    let (passed, told) = compiler(&["check", "-O", "--emit=checks"], &example().join("main.dream"));
    assert!(passed, "{told}");
    assert!(told.lines().any(|l| l.starts_with("bounds") && l.ends_with("left")), "{told}");
    let left: Vec<&str> = told.lines().filter(|l| l.contains(".dream:") && !l.contains("/random.dream:")).collect();
    assert!(left.is_empty(), "{}", left.join("\n"));
}
