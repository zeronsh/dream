use dream_base::par::par_map;
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

#[path = "common/instructions.rs"]
mod instructions;
#[path = "common/taken.rs"]
mod taken;
#[path = "common/cases.rs"]
mod cases;
use instructions::counted_within;

const LEAST_INSTRUCTIONS: u64 = 20_000_000_000;
const MOST_INSTRUCTIONS: u64 = 2_500_000_000_000;

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/spineless")
}

fn place(name: &str) -> PathBuf {
    static OWN: LazyLock<(PathBuf, File)> = LazyLock::new(|| taken::that_nobody_uses(&Path::new(env!("CARGO_TARGET_TMPDIR")).join("spineless")));
    OWN.0.join(name)
}

fn copy_all(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in from.read_dir().unwrap().map(|e| e.unwrap()) {
        if entry.file_type().unwrap().is_file() {
            std::fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
        }
    }
}

fn compiler(args: &[&str], program: &Path) -> (bool, String) {
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).arg("--locked").arg(program).output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stdout).into_owned() + &String::from_utf8_lossy(&ran.stderr))
}

struct Proven {
    store: String,
    shared: String,
    executed: Option<u64>,
    checks: String,
}

fn proven() -> &'static Proven {
    static ONCE: LazyLock<Proven> = LazyLock::new(|| {
        let store = place("store").to_str().unwrap().to_owned();
        let _ = std::fs::remove_dir_all(place(""));
        copy_all(&example(), &place("right"));
        let main = place("right").join("main.dream");
        let ((passed, told), executed) = counted_within(LEAST_INSTRUCTIONS..MOST_INSTRUCTIONS, || {
            let _ = std::fs::remove_dir_all(&store);
            compiler(&["check", "--cache", &store], &main)
        });
        assert!(passed, "{told}");
        let released = cases::proven("examples/spineless/main.dream").unwrap();
        let (passed, checks) = compiler(&["check", "-O", "--emit=checks", &released.cache], &main);
        assert!(passed, "{checks}");
        Proven { store, shared: released.cache.clone(), executed, checks }
    });
    &ONCE
}

fn built(name: &str, options: &[&str]) -> (PathBuf, String) {
    let program = place(name);
    let store = if options.contains(&"--debug") { format!("--cache={}", proven().store) } else { proven().shared.clone() };
    let (built, told) = compiler(&[&["build", &store, "--locked", "-o", program.to_str().unwrap()], options].concat(), &place("right").join("main.dream"));
    assert!(built, "{told}");
    (program, told)
}

const BROKEN: &[(&str, &str, &str)] = &[
    ("bent.dream", "sum: (w + gap) * all,", "sum: (w - gap) * all,"),
    ("change.dream", "lane(cells, s, 3, 2 * j) as i64 + HALF * lane(cells, s, 3, 2 * j + 1) as i64", "lane(cells, s, 3, 2 + j) as i64 + HALF * lane(cells, s, 3, 2 * j + 1) as i64"),
    ("change.dream", "return if j < c { Some(j) } else { None }", "return if j <= c { Some(j) } else { None }"),
    ("clear.dream", "self.page.kids.tree.store.shape(0, self.page.kids.tree.store.slot(0, 0)) == 0", "self.page.kids.tree.store.shape(0, self.page.kids.tree.store.slot(0, 0)) != 0"),
    ("divide.dream", "let j = self.hold_here(m, r + 1, p)", "let j = self.hold_here(m, r - 1, p)"),
    ("edit.dream", "if own == v {", "if own != v {"),
    ("edit.dream", "k == 4 || k == 3 && v < HALF || k == 2 && v < 0x1_0000 || k == 1 && v < 0x100", "k == 4 || k == 3 && v <= HALF || k == 2 && v < 0x1_0000 || k == 1 && v < 0x100"),
    ("evenly.dream", "(low == 0 || low as i64 <= v) && (high == MOST || v <= high as i64)", "(low != 0 || low as i64 <= v) && (high == MOST || v <= high as i64)"),
    ("evenly.dream", "if z == 0 {", "if z != 0 {"),
    ("fill.dream", "let l = font.tall(link, i, max(0, b[p] - frame(s.parts[p].look)))", "let l = font.tall(link, i, max(0, b[p] + frame(s.parts[p].look)))"),
    ("grown.dream", "if sum <= room { low = at } else { high = at }", "if sum < room { low = at } else { high = at }"),
    ("grown.dream", "let inner = size[p] - frame(l)", "let inner = size[p] + frame(l)"),
    ("grown.dream", "if s.pull < 0 { shared(inner, s) - natural[q] } else { 0 }", "if s.pull < 0 { shared(inner, s) } else { 0 }"),
    ("shape.dream", "if !exact[p] || !free { stiff = false }", "if !exact[p] { stiff = false }"),
    ("herd.dream", "if h == 0 { self.lost = true; return 0 }", "if h != 0 { self.lost = true; return 0 }"),
    ("herd.dream", "if s != h || link != 0 || !self.page.kids.tree.open[h] { self.lost = true; return 0 }", "if s != h || link != 0 || !self.page.kids.tree.open[h] { self.lost = false; return 0 }"),
    ("insert.dream", "if d != ORDER && b.plan[d] % 8 != 0 { write(mut b, mut cells, d, j, cell(e, d)) }", "if d != ORDER || b.plan[d] % 8 != 0 { write(mut b, mut cells, d, j, cell(e, d)) }"),
    ("insert.dream", "let room = max(had, roomy(c + 1))", "let room = max(had, roomy(c))"),
    ("knowing.dream", "if n == 0 || c > FULL || self.page.kids.tree.store.batches[n].known {", "if n != 0 || c > FULL || self.page.kids.tree.store.batches[n].known {"),
    ("lanes.dream", "b[i + 1] = (v / 256 % 256) as u8", "b[i - 1] = (v / 256 % 256) as u8"),
    ("lanes.dream", "b[i + 2] = (v / 0x1_0000 % 256) as u8", "b[i - 2] = (v / 0x1_0000 % 256) as u8"),
    ("layout.dream", "max(0, min(height, LIMIT))", "max(0, max(height, LIMIT))"),
    ("leveled.dream", "if k > 0 {", "if k >= 0 {"),
    ("lines.dream", "Line { add: self.add + next.add, least: next.of(self.least), most: next.of(self.most) }", "Line { add: self.add - next.add, least: next.of(self.least), most: next.of(self.most) }"),
    ("lines.dream", "high - self.add", "high + self.add"),
    ("look.dream", "2 * (l.margin as i64 + l.padding as i64)", "2 * (l.margin as i64 - l.padding as i64)"),
    ("look.dream", "size + max(0, s.pull as i64) * level", "size - max(0, s.pull as i64) * level"),
    ("lose.dream", "if !self.uproot(m) { self.lost = true }", "if !self.uproot(m) { self.lost = false }"),
    ("lose.dream", "if link == 0 || !self.page.kids.tree.open[s] {", "if link != 0 || !self.page.kids.tree.open[s] {"),
    ("names.dream", "if run { seat } else { seat + (i - first) as u32 },", "if run { seat } else { seat - (i - first) as u32 },"),
    ("names.dream", "let blocks = (n + 15) / 16", "let blocks = (n - 15) / 16"),
    ("owned.dream", "if span(parts[q].look, true).pull != 0 || !fixed[q] {", "if span(parts[q].look, false).pull != 0 || !fixed[q] {"),
    ("owned.dream", "let taken = frame(l) + if line { max(0, kids - 1) * l.gap as i64 + sum } else { 0 }", "let taken = frame(l) - if line { max(0, kids - 1) * l.gap as i64 + sum } else { 0 }"),
    ("part.dream", "if name >= 16 * self.page.kids.tree.names.dir.len { return false }", "if name >= 16 + self.page.kids.tree.names.dir.len { return false }"),
    ("part.dream", "if z == 0 { self.make_room(m, false) } else { self.sprout_well(m, r, n) }", "if z != 0 { self.make_room(m, false) } else { self.sprout_well(m, r, n) }"),
    ("parts.dream", "let inside = if is_line(l, wide) { sum + max(0, kids - 1) * l.gap as i64 } else { top }", "let inside = if is_line(l, wide) { sum + max(0, kids - 1) + l.gap as i64 } else { top }"),
    ("parts.dream", "var q = p + 1", "var q = p - 1"),
    ("passing.dream", "if right { v.base[from] + v.size[from] } else { v.base[from] - k },", "if right { v.base[from] + v.size[from] } else { v.base[from] + k },"),
    ("place.dream", "self.page.kids.tree.store.batches[n].count == 0 ||", "self.page.kids.tree.store.batches[n].count != 0 ||"),
    ("placed.dream", "shift(l.along, room - all_used(parts, size, p) + l.gap as i64)", "shift(l.along, room - all_used(parts, size, p) - l.gap as i64)"),
    ("pool.dream", "if k == 1 { return cells[at + j] as u32 }", "if k != 1 { return cells[at + j] as u32 }"),
    ("pool.dream", "write(mut cells, s, 3, 2 * j + 1, b)", "write(mut cells, s, 3, 2 + j + 1, b)"),
    ("press.dream", "self.page.kids.tree.store.batches[n].count == 0", "self.page.kids.tree.store.batches[n].count != 0"),
    ("reach.dream", "let high = if f.of(FAR) <= hi { MOST } else { max(0, min(hi - f.add, MOST as i64 - 1)) as u32 }", "let high = if f.of(FAR) < hi { MOST } else { max(0, min(hi - f.add, MOST as i64 - 1)) as u32 }"),
    ("reach.dream", "let low = if f.of(-FAR) >= lo { 0u32 } else { max(0, lo - f.add) as u32 }", "let low = if f.of(-FAR) >= lo { 0u32 } else { min(0, lo - f.add) as u32 }"),
    ("remove.dream", "b.count = (c - 1) as u32", "b.count = (c + 1) as u32"),
    ("remove.dream", "if (d == DEEP || d == LOW || d == HIGH || d == LONG) && b.plan[d] % 8 != 0 {", "if (d != DEEP || d == LOW || d == HIGH || d == LONG) && b.plan[d] % 8 != 0 {"),
    ("rise.dream", "(max(0, h.sum + h.gap as i64 * h.count as i64 - gap), h.peak as i64)", "(min(0, h.sum + h.gap as i64 * h.count as i64 - gap), h.peak as i64)"),
    ("rise.dream", "self.tall.recall(s, false)", "self.tall.recall(s, true)"),
    ("rooted.dream", "var q = p + 1", "var q = p"),
    ("settled.dream", "let deep = (if row { e.tall } else if at.known { e.natural } else { 0 }) as u32", "let deep = (if row { e.tall } else if at.known { e.natural } else { 1 }) as u32"),
    ("settled.dream", "let low = if sturdy { 0 } else { e.low }", "let low = if sturdy { 1 } else { e.low }"),
    ("several.dream", "while i < n", "while i <= n"),
    ("sofar.dream", "if self.batches[n].count as usize > FULL {", "if self.batches[n].count as usize >= FULL {"),
    ("sofar.dream", "let j = self.slot(n, i - 1)", "let j = self.slot(n, i + 1)"),
    ("soft.dream", "let long = if open { max(0, h.sum + h.gap as i64 * h.count as i64 - gap) } else { 0 }", "let long = if open { max(0, h.sum - h.gap as i64 * h.count as i64 - gap) } else { 0 }"),
    ("soft.dream", "} else if s.w.pull == 0 {", "} else if s.w.pull != 0 {"),
    ("split.dream", "let j = self.hold_here(m, r + 1, p)", "let j = self.hold_here(m, r - 1, p)"),
    ("tally.dream", "if b.plan[LOW] % 8 == 0 {", "if b.plan[LOW] % 8 != 0 {"),
    ("tally.dream", "} else if was == y {", "} else if was != y {"),
    ("tree.dream", "if !self.names.fill(first, count, (64 * n) as u32, count > FULL, true) {", "if !self.names.fill(first, count, (64 + n) as u32, count > FULL, true) {"),
    ("tree.dream", "if !self.names.set(e.name as usize, (64 * n) as u32) {", "if !self.names.set(e.name as usize, (64 + n) as u32) {"),
    ("turn.dream", "cells[s + i] = cells[s + i + 1]", "cells[s - i] = cells[s + i + 1]"),
    ("turn.dream", "was[RANK][k] - 1", "was[RANK][k] + 1"),
    ("visit.dream", "let (wide, high) = (b.w - 2 * near, b.h - 2 * near)", "let (wide, high) = (b.w + 2 * near, b.h - 2 * near)"),
    ("visit.dream", "let (wide, high) = (b.w - 2 * near, b.h - 2 * near)", "let (wide, high) = (b.w - 2 + near, b.h - 2 * near)"),
    ("way.dream", "self.page.kids.tree.store.batches[steps[left - 1].m],", "self.page.kids.tree.store.batches[steps[left + 1].m],"),
    ("way.dream", "steps[steps.len - 1].m == m &&", "steps[steps.len - 1].m != m &&"),
];

const SEEN_IN_THEIR_FILE: [&str; 8] = ["lanes.dream", "lines.dream", "look.dream", "names.dream", "parts.dream", "pool.dream", "reach.dream", "turn.dream"];

#[test]
fn a_mistake_in_the_engine_is_not_proven() {
    let Proven { store, executed, .. } = proven();
    println!("{executed:?} instructions of {MOST_INSTRUCTIONS}");
    assert!(executed.is_none_or(|n| n < MOST_INSTRUCTIONS), "the proof of the engine takes {executed:?} instructions, more than {MOST_INSTRUCTIONS}");
    let wrong = par_map(BROKEN.len(), 1, |i| {
        let (file, from, to) = BROKEN[i];
        let folder = place("mistakes").join(format!("broken{i}"));
        copy_all(&place("right"), &folder);
        let text = std::fs::read_to_string(folder.join(file)).unwrap();
        assert!(text.contains(from), "the example has changed: {from}");
        std::fs::write(folder.join(file), text.replacen(from, to, 1)).unwrap();
        let seen_in = if SEEN_IN_THEIR_FILE.contains(&file) { file } else { "main.dream" };
        let (passed, told) = compiler(&["check", "--cache", store], &folder.join(seen_in));
        (passed || !told.contains("error E07")).then(|| format!("{from}\n->\n{to}\n{told}"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn left_in_the_engine<'a>(told: &'a str, within: &str) -> Vec<&'a str> {
    let is_of_the_engine = |l: &str| !["main", "random", "simple", "ink"].iter().any(|f| l.contains(&format!("/{f}.dream:")));
    told.lines().filter(|l| l.contains(within) && is_of_the_engine(l)).collect()
}

#[test]
fn no_check_is_left_in_the_engine() {
    let told = &proven().checks;
    assert!(["bounds", "asserts"].iter().all(|kind| told.lines().any(|l| l.starts_with(kind) && l.ends_with("left"))), "{told}");
    let left = left_in_the_engine(told, ".dream:");
    assert!(left.is_empty(), "{}", left.join("\n"));
}

#[test]
fn no_check_is_left_in_the_machine_code_of_the_engine() {
    let (_, told) = built("without_checks", &["-O", "--emit=checks"]);
    assert!(told.contains("left after optimizing"), "{told}");
    let left = left_in_the_engine(&told, "spineless/");
    assert!(left.is_empty(), "{}", left.join("\n"));
}

#[test]
fn the_engine_lays_out_what_the_plain_layout_does() {
    let (program, _) = built("random", &["-O"]);
    for (from, to, turns) in [("1", "200", "20"), ("22342", "22343", "30")] {
        let ran = Command::new(&program).args([from, to, turns]).output().unwrap();
        let told = String::from_utf8_lossy(&ran.stdout);
        assert!(ran.status.success() && told.trim_end().ends_with("right"), "{told}{}", String::from_utf8_lossy(&ran.stderr));
    }
}

#[test]
fn a_page_is_laid_out_alike_in_every_mode() {
    let wanted = std::fs::read_to_string(example().join("main.expect")).unwrap();
    for mode in [&["--debug"][..], &["--release"], &["--release", "--cpu=native"], &["--small"]] {
        let (program, _) = built(&format!("page{}", mode.concat()), mode);
        let ran = Command::new(&program).output().unwrap();
        assert!(ran.status.success() && String::from_utf8_lossy(&ran.stdout) == wanted, "{mode:?}: {ran:?}");
    }
}
