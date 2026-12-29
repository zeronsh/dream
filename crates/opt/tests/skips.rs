use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const LETTERS: [u8; 5] = [b' ', b'*', b'+', b'a', 0];
const LONGEST: usize = 12;

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn line(&mut self, s: String) {
        writeln!(self.text, "{s}").unwrap();
    }
    fn named(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
}

fn in_range(r: &mut Rng, t: &mut Text, at: usize) -> (usize, bool) {
    match r.below(6) {
        0..=2 => (t.put(format!("cmp.ult v{at}, v1")), true),
        3 => (t.put(format!("cmp.ugt v1, v{at}")), true),
        4 => (t.put(format!("cmp.uge v{at}, v1")), false),
        _ => (t.put(format!("cmp.ule v1, v{at}")), false),
    }
}

fn byte(r: &mut Rng, t: &mut Text, at: usize) -> usize {
    let p = t.put(format!("addr v0 + v{at}*1 + 0"));
    match r.below(4) {
        0 => {
            let b = t.put(format!("load.i8 v{p} + 0 align 1"));
            t.put(format!("zext.i64 v{b}"));
            b
        }
        _ => t.put(format!("load.i8 v{p} + 0 align 1")),
    }
}

fn letter(r: &mut Rng, usual: usize) -> u8 {
    let among = if r.below(4) == 0 { LETTERS.len() } else { usual };
    LETTERS[r.below(among)]
}

fn question(r: &mut Rng, t: &mut Text, b: usize) -> (usize, bool) {
    let letter = letter(r, 2);
    let k = t.put(format!("iconst.i8 {letter}"));
    match r.below(8) {
        0..=3 => (t.put(format!("cmp.eq v{b}, v{k}")), true),
        4 | 5 => (t.put(format!("cmp.ne v{b}, v{k}")), false),
        6 => (t.put(format!("cmp.ule v{b}, v{k}")), true),
        _ => (t.put(format!("cmp.eq v{k}, v{b}")), true),
    }
}

fn branch(t: &mut Text, (c, holds): (usize, bool), yes: String, no: String) {
    let (then, els) = if holds { (yes, no) } else { (no, yes) };
    t.line(format!("  br v{c}, {then}, {els}"));
}

fn change(r: &mut Rng, t: &mut Text, at: usize, sum: usize) -> usize {
    if r.below(5) == 0 {
        let b = t.put(format!("trunc.i8 v{at}"));
        t.line(format!("  store v{b}, v2 + {} align 1", r.below(4)));
    }
    if r.below(9) == 0 {
        let letter = t.put(format!("iconst.i8 {}", LETTERS[r.below(5)]));
        let zero = t.put("iconst.i64 0".into());
        let k = t.put(format!("iconst.i64 {}", r.below(3)));
        let near = t.put(format!("sub v{at}, v{k}"));
        let ok = t.put(format!("cmp.ult v{near}, v1"));
        let safe = t.put(format!("select v{ok}, v{near}, v{zero}"));
        let p = t.put(format!("addr v0 + v{safe}*1 + 0"));
        t.line(format!("  store v{letter}, v{p} + 0 align 1"));
    }
    match r.below(3) {
        0 => sum,
        1 => t.put(format!("add v{sum}, v{at}")),
        _ => {
            let k = t.put(format!("iconst.i64 {}", 3 + r.below(9)));
            t.put(format!("mul v{sum}, v{k}"))
        }
    }
}

fn of_the_turn(r: &mut Rng, t: &mut Text, at: usize, last: usize) -> usize {
    let k = t.put(format!("iconst.i64 {}", 3 + r.below(9)));
    let more = t.put(format!("mul v{last}, v{k}"));
    t.put(format!("add v{more}, v{at}"))
}

fn handed_on(r: &mut Rng, more: usize, [last, sum, early]: [usize; 3]) -> (usize, usize) {
    match r.below(6) {
        0 | 1 => (more, early),
        2 => (last, more),
        3 => (more, sum),
        4 => (early, sum),
        _ => (more, last),
    }
}

fn program(r: &mut Rng) -> String {
    let stages = 2 + r.below(3);
    let mut t = Text { text: String::new(), next: 3 };
    t.line("func @scan(v0: ptr, v1: i64, v2: ptr) -> i64 export {\nb0:".into());
    let (zero, one) = (t.put("iconst.i64 0".into()), t.put("iconst.i64 1".into()));
    t.line(format!("  jump h0(v{zero}, v{one}, v{one})"));
    let mut seen = vec![];
    for k in 0..stages {
        let (at, sum, last) = (t.named(), t.named(), t.named());
        seen.extend([at, sum, last]);
        let is_joined = r.below(2) == 0;
        let behind = |at: usize, sum: usize| if k + 1 < stages { format!("h{}(v{at}, v{sum}, v{last})", k + 1) } else { format!("z(v{at}, v{sum})") };
        let next = |at: usize, sum: usize| if is_joined { format!("j{k}(v{sum})") } else { behind(at, sum) };
        t.line(format!("h{k}(v{at}: i64, v{sum}: i64, v{last}: i64):"));
        let early = if r.below(3) == 0 { of_the_turn(r, &mut t, at, last) } else { last };
        let ok = in_range(r, &mut t, at);
        branch(&mut t, ok, format!("c{k}"), next(at, sum));
        t.line(format!("c{k}:"));
        let early = if r.below(3) == 0 { of_the_turn(r, &mut t, at, early) } else { early };
        let b = byte(r, &mut t, at);
        let q = question(r, &mut t, b);
        branch(&mut t, q, format!("l{k}"), format!("x{k}"));
        t.line(format!("l{k}:"));
        let one = t.put("iconst.i64 1".into());
        let after = t.put(format!("add v{at}, v{one}"));
        let more = if r.below(3) == 0 { change(r, &mut t, at, sum) } else { sum };
        let (more, kept) = handed_on(r, more, [last, sum, early]);
        if r.below(2) == 0 {
            let ok = in_range(r, &mut t, after);
            branch(&mut t, ok, format!("p{k}"), next(after, more));
            t.line(format!("p{k}:"));
            let b = byte(r, &mut t, after);
            let q = question(r, &mut t, b);
            branch(&mut t, q, format!("h{k}(v{after}, v{more}, v{kept})"), format!("x{k}"));
        } else {
            t.line(format!("  jump h{k}(v{after}, v{more}, v{kept})"));
        }
        t.line(format!("x{k}:"));
        let more = if r.below(3) == 0 { change(r, &mut t, at, sum) } else { sum };
        let q = question(r, &mut t, b);
        branch(&mut t, q, format!("e{k}"), next(at, more));
        t.line(format!("e{k}:"));
        let one = t.put("iconst.i64 1".into());
        let after = t.put(format!("add v{at}, v{one}"));
        let more = change(r, &mut t, at, sum);
        let (more, kept) = handed_on(r, more, [last, sum, early]);
        t.line(format!("  jump h{}(v{after}, v{more}, v{kept})", r.below(k + 1)));
        if is_joined {
            let joined = t.named();
            t.line(format!("j{k}(v{joined}: i64):"));
            let sum = if r.below(2) == 0 { t.put(format!("add v{joined}, v{at}")) } else { joined };
            t.line(format!("  jump {}", behind(at, sum)));
        }
    }
    let (at, sum) = (t.named(), t.named());
    t.line(format!("z(v{at}: i64, v{sum}: i64):"));
    let mut all = t.put(format!("xor v{at}, v{sum}"));
    for v in seen {
        if r.below(2) == 0 {
            let k = t.put("iconst.i64 31".into());
            let m = t.put(format!("mul v{all}, v{k}"));
            all = t.put(format!("add v{m}, v{v}"));
        }
    }
    t.line(format!("  ret v{all}\n}}"));
    let mut names: Vec<String> = vec!["z".into()];
    (0..stages).for_each(|k| names.extend(["h", "c", "l", "x", "e", "j", "p"].map(|n| format!("{n}{k}"))));
    let mut text = t.text;
    for (i, name) in names.iter().enumerate() {
        for (from, to) in [(" ", " "), ("\n", "\n")] {
            for end in ["(", ":", ",", "\n"] {
                text = text.replace(&format!("{from}{name}{end}"), &format!("{to}b{}{end}", 100 + i));
            }
        }
    }
    text
}

fn run(m: &Module, input: u64) -> String {
    let mut r = Rng::new(input);
    let len = r.below(LONGEST + 1);
    let letters: Vec<u8> = (0..LONGEST).map(|_| letter(&mut r, 3)).collect();
    let mut machine = Machine::new(m);
    let (text, out) = (machine.buffer(&letters, 8).unwrap(), machine.buffer(&[0; 8], 8).unwrap());
    let end = machine.call(m.find("scan").unwrap(), &[text, Val::i64(len as i64), out]);
    assert!(matches!(end, Outcome::Returned(_)), "{end:?}");
    format!("{end:?} {:?} {:?}", machine.read(text, LONGEST as u64).unwrap().0, machine.read(out, 8).unwrap().0)
}

#[test]
fn a_loop_whose_first_questions_are_answered_is_not_entered() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (start, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 600));
    let mut skipped = 0;
    for seed in start..start + count {
        let text = program(&mut Rng::new(seed));
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&before).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let opts = Opts { verify: true, ..Opts::default() };
        let mut once = before.clone();
        optimize_with(&mut once, &opts, &[pass_named("skip-loops").unwrap()]);
        skipped += (once.to_string() != before.to_string()) as u64;
        let mut whole = before.clone();
        optimize(&mut whole, &opts);
        for k in 0..12 {
            let want = run(&before, seed * 100 + k);
            for m in [&once, &whole] {
                assert_eq!(want, run(m, seed * 100 + k), "seed {seed} {k}\n{text}\n{m}");
            }
        }
    }
    assert!(skipped > count / 4, "only {skipped} of {count} programs have a loop that is not entered");
}
