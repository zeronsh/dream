use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::Command;

type Files = Vec<(&'static str, String)>;
type Broken = (&'static str, &'static str, &'static str);

fn example(file: &str) -> String {
    std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(file)).unwrap()
}

fn by_hand() -> Files {
    vec![("main.dream", example("flexbox.dream"))]
}

fn by_rules() -> Files {
    vec![("rules.dream", example("layout/rules.dream")), ("main.dream", example("layout/main.dream"))]
}

fn written(name: &str, files: &Files) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("flexbox").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    files.iter().for_each(|(file, text)| std::fs::write(folder.join(file), text).unwrap());
    folder
}

fn compiler(args: &[&str], folder: &Path) -> (bool, String) {
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("flexbox/proofs");
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_CACHE", cache).args(args).arg(folder).output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stdout).into_owned() + &String::from_utf8_lossy(&ran.stderr))
}

const BROKEN_BY_HAND: &[Broken] = &[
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

const BROKEN_BY_RULES: &[Broken] = &[
    ("                        $if r.kid.contains(v) { n.loose = true }\n                    }\n                }\n            } else {", "                    }\n                }\n            } else {", "place_at("),
    ("                        $for w in r.readers(u, \"u\", false) { n.$(r.id(\"stale_\", w, \"\")) = true }\n", "", "n.made_size == old(n).made_size + one("),
    ("n.kids[i].loose || n.kids[i].loose_below || n.kids[i].place != next", "n.kids[i].loose || n.kids[i].loose_below", "`n.kids[k].place == place_at("),
    ("                        $for u in r.readers(v, \"u\", false) { n.$(r.id(\"stale_\", u, \"\")) = true }\n", "", "`n.totals == totals_in(n.style, n.kids)` unless `n.stale_totals`"),
    ("                            $for u in r.readers(v, \"f\", true) { n.$(r.id(\"stale_\", u, \"\")) = true }\n                            $if", "                            $if", "`n.totals == totals_in(n.style, n.kids)` unless `n.stale_totals`"),
    ("self.readers(v, \"u\", of_kid).len +\n", "0 +\n", "work(c) <= work(a) + marks(a) + changes(a, c)"),
    ("                    walk = $t.walk_next(", "                    let _ = $t.walk_next(", "walk == walk_in("),
    ("                    n.kids.remove(at)\n", "                    n.kids.remove(0)\n", "`identical(n.kids[k], old(n).kids[k])` for every `k`"),
    ("ensures $t.laid_out(self.root, self.place) &&", "ensures 1 == 2 && $t.laid_out(self.root, self.place) &&", "1 == 2"),
];

fn not_proven(name: &str, files: Files, broken: &[Broken]) {
    let (passed, told) = compiler(&["check"], &written(name, &files));
    assert!(passed, "{told}");
    let wrong = par_map(broken.len(), 4, |i| {
        let (from, to, missing) = broken[i];
        let mut files = files.clone();
        assert_eq!(files[0].1.matches(from).count(), 1, "the example has changed: {from}");
        files[0].1 = files[0].1.replace(from, to);
        let (passed, told) = compiler(&["check"], &written(&format!("{name}{i}"), &files));
        let named = told.lines().any(|l| l.trim_start().starts_with("missing: ") && l.contains(missing));
        (passed || !named).then(|| format!("{from}\n->\n{to}\n{told}"))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_broken_engine_is_not_proven() {
    not_proven("hand", by_hand(), BROKEN_BY_HAND);
}

#[test]
fn a_macro_that_writes_a_broken_engine_is_not_believed() {
    not_proven("rules", by_rules(), BROKEN_BY_RULES);
}

const BOX: &str = "\
use rules.layout

@derive(Eq)
struct Style { width: i64, gap: i64 }

layout! {
    Box {
        style: Style
        up total: i64 = 0, total + kid.size + style.gap
        up size: i64 = total + style.width
        run at: i64 = 0, at + kid.w
        down w: i64 = w - total + kid.size
        down x: i64 = at
    }
}

fn leaf(width: i64) -> Box { Box.new(Style { width, gap: 1 }, []) }

fn main()
    needs Alloc, Out
{
    var all = BoxLayout.new(Box.new(Style { width: 2, gap: 3 }, [leaf(5), leaf(7)]), BoxPlace { w: 100, x: 0 })
    all.update()
    Out.println(\"{all.root.size} {all.root.kids[1].place.w} {all.root.kids[1].place.x}\")
    all.change([0], SetStyle(Style { width: 6, gap: 1 }))
    all.update()
    Out.println(\"{all.root.size} {all.root.kids[1].place.w} {all.root.kids[1].place.x}\")
}
";

const FOLDER: &str = "\
use rules.layout

layout! {
    Folder {
        bytes: i64
        hidden: bool
        up all: i64 = bytes, all + (if kid.hidden { 0 } else { kid.all })
        up most: i64 = bytes, if kid.most > most { kid.most } else { most }
        up mean: i64 = (all + most) / 2
    }
}

fn file(bytes: i64) -> Folder { Folder.new(bytes, false, []) }

fn main()
    needs Alloc, Out
{
    let docs = Folder.new(1, false, [file(10), file(20)])
    var all = FolderLayout.new(Folder.new(2, false, [move docs, file(40)]), Default.default())
    all.update()
    Out.println(\"{all.root.all} {all.root.most} {all.root.mean}\")
    all.change([0, 1], SetBytes(50))
    all.change([1], SetHidden(true))
    all.change([0], Insert(0, file(5)))
    all.update()
    Out.println(\"{all.root.all} {all.root.most} {all.root.mean}\")
}
";

const LINE: &str = "\
use rules.layout

layout! {
    Line {
        text: i64
        run number: i64 = first, number + 1
        down first: i64 = number * 100
        down depth: i64 = depth + 1
    }
}

fn line(text: i64) -> Line { Line.new(text, []) }

fn main()
    needs Alloc, Out
{
    var all = LineLayout.new(Line.new(0, [line(1), Line.new(2, [line(3), line(4)])]), Default.default())
    all.update()
    let last = all.root.kids[1].kids[1].place
    Out.println(\"{last.first} {last.depth}\")
    all.change([], Insert(0, line(5)))
    all.update()
    let last = all.root.kids[2].kids[1].place
    Out.println(\"{last.first} {last.depth}\")
}
";

#[test]
fn an_engine_is_proven_for_quite_different_rules() {
    let missed = ("            n.place = place\n", "", "n.place == place");
    let stale = ("                        $for w in r.readers(u, \"u\", false) { n.$(r.id(\"stale_\", w, \"\")) = true }\n", "", "n.made_mean == old(n).made_mean + one(");
    let wrong = ("ensures $t.laid_out(self.root, self.place) &&", "ensures 1 == 2 && $t.laid_out(self.root, self.place) &&", "1 == 2");
    let rules = [("box", BOX, "20 89 87\n21 88 87\n", wrong), ("folder", FOLDER, "73 40 56\n68 50 59\n", stale), ("line", LINE, "10100 2\n20100 2\n", missed)];
    let failed = par_map(rules.len(), 3, |i| {
        let (name, main, printed, broken) = rules[i];
        let files = vec![("rules.dream", example("layout/rules.dream")), ("main.dream", main.to_string())];
        not_proven(name, files.clone(), &[broken]);
        let folder = written(name, &files);
        let (passed, told) = compiler(&["check", "--check-proofs", "--no-cache"], &folder);
        let (ran, output) = compiler(&["run", "--check-facts"], &folder);
        (!passed || !ran || output != printed).then(|| format!("{name}: {told}{output}"))
    });
    let failed: Vec<String> = failed.into_iter().flatten().collect();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn every_proof_of_the_engines_is_checked_again() {
    for (name, files) in [("hand_checked", by_hand()), ("rules_checked", by_rules())] {
        let (passed, told) = compiler(&["check", "--check-proofs", "--no-cache"], &written(name, &files));
        assert!(passed && !files.iter().any(|f| f.1.contains("assume")), "{told}");
    }
}

#[test]
fn rules_that_read_what_is_not_known_yet_are_rejected() {
    let wrong = [
        ("fit(style, totals)", "fit(style, totals, w)", "`size` reads `w`, which is known only after it"),
        ("with(totals, style.axis", "with(totals, size, style.axis", "`totals` reads `size`, which is known only after it"),
        ("down x: i64 = if style.axis == Axis.Row { at }", "down x: i64 = if kid.y > 0 { at }", "`x` reads `kid.y`, which is known only after it"),
        ("fit(style, totals)", "fit(style, kid.totals)", "a rule that goes over the kids has two expressions"),
        ("fit(style, totals)", "fit(style, kid)", "a kid is read field by field"),
    ];
    for (i, (from, to, message)) in wrong.into_iter().enumerate() {
        let mut files = by_rules();
        assert!(files[1].1.contains(from), "the example has changed: {from}");
        files[1].1 = files[1].1.replacen(from, to, 1);
        let (passed, told) = compiler(&["check"], &written(&format!("order{i}"), &files));
        assert!(!passed && told.contains(message), "{told}");
    }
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

fn first_statement(line: &str) -> &str {
    let text = line.trim_start();
    if text.starts_with("$for ") || text.starts_with("$if ") {
        for word in ["{ assert ", "{ ghost ", "{ ensures ", "{ invariant "] {
            if let Some(at) = text.find(word) {
                return &text[at + 2..];
            }
        }
    }
    text
}

fn without_proofs(source: &str) -> String {
    let lines: Vec<&str> = source.lines().chain([""]).collect();
    let (mut out, mut at) = (String::new(), 0);
    while at + 1 < lines.len() {
        let text = first_statement(lines[at]);
        let word = text.split(' ').next().unwrap();
        if ["ghost", "assert", "requires", "ensures", "invariant"].contains(&word) {
            let from = at;
            at = end_of_statement(&lines, at);
            if text.starts_with("ghost fn") && !lines[at].is_empty() && (indent(lines[at]) > indent(lines[from]) || lines[at].trim_start() == "{") {
                at += lines[at..].iter().position(|l| indent(l) == indent(lines[from]) && l.trim_start() == "}").unwrap() + 1;
            }
            continue;
        }
        if !(text.contains("ings: 0") || text == "placed: 0") {
            let line = lines[at].split(" else { assert ").next().unwrap();
            out += &line.replace(", edits: 0, added, changed: 0, done: 0", "").replace(", $(r.id(\"made_\", u, \"\")): 0", "");
            out.push('\n');
        }
        at += 1;
    }
    out
}

#[test]
#[cfg_attr(windows, ignore = "`--emit=asm` prints through objdump, which Windows does not bring")]
fn contracts_and_ghosts_leave_no_instruction_behind() {
    for (name, files) in [("hand", by_hand()), ("rules", by_rules())] {
        let plain: Files = files.iter().map(|(file, text)| (*file, without_proofs(text))).collect();
        assert!(!["ghost", "invariant", "ensures", "assert"].iter().any(|w| plain.iter().any(|f| f.1.contains(w))), "{}", plain[0].1);
        let (proven, plain) = (written(&format!("{name}_proven"), &files), written(&format!("{name}_simple"), &plain));
        for mode in ["--debug", "--release"] {
            let code = |folder: &Path| {
                let (built, listing) = compiler(&["build", mode, "--no-cache", "--emit=asm", "-o", folder.join(&mode[2..]).to_str().unwrap()], folder);
                assert!(built, "{listing}");
                listing
            };
            let (a, b) = (code(&proven), code(&plain));
            let (more, less) = (b.lines().count(), a.lines().count());
            assert!(less > 1000 && (a == b || mode == "--debug" && less < more), "{name} {mode}: {less} and {more} lines");
        }
    }
}
