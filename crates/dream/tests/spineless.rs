use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "common/instructions.rs"]
mod instructions;
use instructions::counted;

const MOST_INSTRUCTIONS: u64 = 900_000_000_000;

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/spineless")
}

fn place(name: &str) -> PathBuf {
    Path::new(env!("CARGO_TARGET_TMPDIR")).join("spineless").join(name)
}

fn copy_all(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in from.read_dir().unwrap().map(|e| e.unwrap()) {
        let to = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() { copy_all(&entry.path(), &to) } else { _ = std::fs::copy(entry.path(), to).unwrap() }
    }
}

fn compiler(args: &[&str], program: &Path) -> (bool, String) {
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg(program).output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stdout).into_owned() + &String::from_utf8_lossy(&ran.stderr))
}

const BROKEN: &[(&str, &str, &str)] = &[
    ("blocks.dream", "size[8 * b + 7] as i64\n", "0\n"),
    ("blocks.dream", "max(rule.least as i64, min(content, rule.most as i64)) as i32", "max(rule.least as i64, content) as i32"),
    ("tree.dream", "            self.next[last] = b\n", ""),
    ("tree.dream", "            if self.below[up] == 0 { self.below[up] = b }\n", ""),
    ("side.dream", "all = max(all, up[c])", "all = max(all, 0)"),
    ("side.dream", "all += sum(size, b)", "all = sum(size, b)"),
    ("axis.dream", "was as i64 >= a.up[b] || ", ""),
    ("axis.dream", "(v as i64 - was as i64)", "(was as i64 - v as i64)"),
    ("axis.dream", "        if a.share.bends[s] { a.share.low.mark(t.first[s]) }\n", ""),
    ("axis.dream", "        if a.share.asks[s] { a.share.asked.mark(s / 8) }\n", ""),
    ("share.dream", "    if news { r.base[t.first[p]] = v }\n", ""),
    ("passes.dream", "    a.share.low.clear(b)\n", ""),
    ("passes.dream", "{ rest = t.after(b) }", "{ rest = 0 }"),
    ("passes.dream", "        ghost rise.turns = had.turns + 1\n", ""),
    ("level.dream", "        if now > free {\n", "        if now > free + 1 {\n"),
    ("level.dream", "        } else if next > free {\n", "        } else if next >= free {\n"),
    ("pulling.dream", "if v == 0 { who[b].clear(k) } else { who[b].mark(k) }", "if v != 0 { who[b].mark(k) }"),
    ("dressing.dream", "        bend_at(r.who, mut r.bends, mut r.quiet, r.pull, r.asks, p)\n", ""),
    ("quiet.dream", "    if v != 0 { quiet[s] = false }\n", ""),
    ("quiet.dream", "    quiet[p] = pull[p] == 0\n", "    quiet[p] = true\n"),
    ("axis.dream", "was >= a.up[above]", "was > a.up[above]"),
    ("dressing.dream", "            tell(mut a.late, t.owner.len, first)\n", ""),
    ("dressing.dream", "            a.up[first] = length(t, a.size, box)\n", ""),
    ("styling.dream", "if kids == 0 || !a.side.rules[p].along { return }", "if !a.side.rules[p].along { return }"),
    ("marks.dream", "(63 - w.leading_zeros()) as usize", "w.trailing_zeros() as usize"),
    ("places.dream", "look.padding as i64 + margin as i64 + at\n", "look.padding as i64 + at\n"),
    ("layout.dream", "look.words.height,\n", "look.words.width,\n"),
    ("page.dream", "        self.seen[s] = room\n", ""),
    ("page.dream", "        self.measure()\n", ""),
    ("page.dream", "max(0, width - 2 * (look.margin + look.padding))", "max(0, width - 2 * look.padding)"),
    ("print.dream", "if next <= room as i64 {", "if next < room as i64 {"),
    ("sums.dream", "        total[k] += d\n        k = b.up[k]\n", "        total[k] += d\n        k = 0\n"),
    ("sums.dream", "        sum += told[at] as i64\n        n += 1\n", "        n += 1\n"),
    ("telling.dream", "    tell(mut total, b, o, box, a.side.size[box], was)\n", ""),
    ("telling.dream", "    lighten(mut wide, b, o, x, s)\n", ""),
    ("shifting.dream", "    o.insert(p, left, s)", "    o.insert(p, 0, s)"),
    ("shifting.dream", "    welcome(mut b, mut wide, mut tall, o, x, y, p, s)\n", ""),
    ("layout.dream", "                least: tall.least - edge,", "                least: wide.least - edge,"),
    ("page.dream", "        if has_text {\n            self.write(t, text)", "        if false {\n            self.write(t, text)"),
    ("bringing.dream", "copy_on(mut page, c, place, last)", "copy_on(mut page, c, place, 0)"),
    ("bringing.dream", "    let next = next_kid(page, c)", "    let next = 0"),
    ("bringing.dream", "            give_back(mut page, trip)\n", ""),
    ("history.dream", "        for edit in edits { self.apply(edit) }\n        self.relayout()\n", "        for edit in edits { self.apply(edit) }\n"),
    ("growing.dream", "    tall[n] = tall[g]\n", ""),
    ("leaving.dream", "    if r != 0 { b.before[r] = l }\n", ""),
    ("bunches.dream", "            self.many[k] += 1\n", ""),
    ("places.dream", "    if pulls || b.over[s] == 0 { return walk_back", "    if b.over[s] == 0 { return walk_back"),
];

#[test]
fn a_mistake_in_the_engine_is_not_proven() {
    let right = place("right");
    let _ = std::fs::remove_dir_all(place(""));
    copy_all(&example(), &right);
    let ((passed, told), executed) = counted(|| {
        let _ = std::fs::remove_dir_all(right.join(".dream"));
        compiler(&["check"], &right.join("main.dream"))
    });
    assert!(passed, "{told}");
    println!("{executed:?} instructions of {MOST_INSTRUCTIONS}");
    assert!(executed.is_none_or(|n| n < MOST_INSTRUCTIONS), "the proof of the engine takes {executed:?} instructions, more than {MOST_INSTRUCTIONS}");
    let wrong = par_map(BROKEN.len(), 1, |i| {
        let (file, from, to) = BROKEN[i];
        let folder = place(&format!("broken{i}"));
        copy_all(&right, &folder);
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
    assert!(["bounds", "asserts"].iter().all(|kind| told.lines().any(|l| l.starts_with(kind) && l.ends_with("left"))), "{told}");
    let left: Vec<&str> = told.lines().filter(|l| l.contains(".dream:") && !l.contains("/random.dream:")).collect();
    assert!(left.is_empty(), "{}", left.join("\n"));
}

#[test]
fn no_check_is_left_in_the_machine_code_of_the_engine() {
    let program = place("without_checks");
    std::fs::create_dir_all(program.parent().unwrap()).unwrap();
    let (built, told) = compiler(&["build", "-O", "--emit=checks", "-o", program.to_str().unwrap()], &example().join("main.dream"));
    assert!(built && told.contains("left after optimizing"), "{told}");
    let left: Vec<&str> = told.lines().filter(|l| l.contains("spineless/") && !l.contains("/random.dream:")).collect();
    assert!(left.is_empty(), "{}", left.join("\n"));
}
