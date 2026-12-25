use dream_interp::{Machine, Outcome, Val, narrow::narrowed, rng::Rng};
use dream_ir::{Inst, Module, Type, parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const HELPERS: &str = "
func @look(v0: ptr readonly) -> i64 noinline {
b0:
  v1 = load.i64 v0 + 0 align 1
  ret v1
}
func @change(v0: ptr readonly, v1: ptr, v2: i64) -> i64 noinline {
b0:
  v3 = load.i64 v0 + 0 align 1
  store v2, v1 + 0 align 1
  ret v3
}
";
const WORDS: usize = 6;
const SLOTS: usize = 4;
const SHORT: usize = 12;
const NUMBERS: [i64; 5] = [7, 7, 7, 7, 1 << 33 | 9];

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
    fn number(&mut self, k: i64) -> usize {
        self.put(format!("iconst.i64 {k}"))
    }
    fn line(&mut self, s: String) {
        writeln!(self.text, "{s}").unwrap();
    }
}

struct Taste {
    steady: [[bool; WORDS]; SLOTS],
    given: usize,
    turn: usize,
}

fn change(r: &mut Rng, t: &mut Text, taste: &Taste) {
    let slot = r.below(SLOTS);
    let base = 10 + slot;
    let word = r.below(WORDS);
    let own = |r: &mut Rng, w: usize| if taste.steady[slot][w] { 7 } else { NUMBERS[r.below(5)] };
    match r.below(18) {
        0 | 1 => {
            let k = own(r, word);
            let v = if !taste.steady[slot][word] && r.below(3) == 0 { taste.given } else { t.number(k) };
            t.line(format!("  store v{v}, v{base} + {} align 8", 8 * word));
        }
        2 => {
            let at = r.below(WORDS - 1);
            let bytes: String = (0..2).flat_map(|w| own(r, at + w).to_le_bytes()).map(|b| format!("{b:02x}")).collect();
            let v = t.put(format!("vconst.i64x2 x{bytes}"));
            t.line(format!("  store v{v}, v{base} + {} align 8", 8 * at));
        }
        3..=7 => {
            let from = 10 + (slot + 1 + r.below(SLOTS - 1)) % SLOTS;
            let n = t.number(8 * WORDS as i64);
            t.line(format!("  {} v{base}, v{from}, v{n} align 8", ["memcopy", "memmove"][r.below(2)]));
        }
        8 => {
            let (from, len) = (10 + (slot + 1) % SLOTS, 8 * (1 + r.below(WORDS - 2)) + [0, 0, 4, 1][r.below(4)]);
            let n = t.number(len as i64);
            let shift = if r.below(3) == 0 { [1, 4, 8][r.below(3)].min(8 * WORDS - len) } else { 0 };
            let at = t.put(format!("addr v{from} + {shift}"));
            t.line(format!("  memcopy v{base}, v{at}, v{n} align 1"));
        }
        9 => {
            let p = t.put(format!("addr v{base} + {}", 8 * word));
            let q = t.put(format!("load.i64 v{} + {} align 8", 10 + r.below(SLOTS), 8 * r.below(WORDS)));
            t.line(format!("  store v{q}, v{p} + 0 align 8"));
        }
        10 if r.below(3) == 0 => {
            let (n, byte) = (t.number([8, 12, 24][r.below(3)]), r.below(2));
            let b = t.put(format!("iconst.i8 {byte}"));
            t.line(format!("  memset v{base}, v{b}, v{n} align 1"));
        }
        11 if r.below(3) == 0 => {
            let small = t.put(format!("iconst.i32 {}", r.below(9)));
            t.line(format!("  store v{small}, v{base} + {} align 1", r.below(8 * WORDS - 4)));
        }
        12 if r.below(3) == 0 => {
            let p = t.put(format!("addr v{base} + v{} * 8 + 0", taste.turn));
            t.line(format!("  store v{}, v{p} + 0 align 8", taste.given));
        }
        13 => {
            t.put(format!("call @look(v{base})"));
        }
        14 if r.below(3) == 0 => {
            let from = 10 + (slot + 1) % SLOTS;
            t.put(format!("call @change(v{from}, v{base}, v{})", taste.given));
        }
        15 if r.below(4) == 0 => {
            t.line(format!("  store v{base}, v0 + 0 align 8"));
            let p = t.put("load.ptr v0 + 0 align 8".into());
            t.line(format!("  store v{}, v{p} + 8 align 8", taste.given));
        }
        16 if r.below(3) == 0 => {
            let v = t.number(7);
            t.line(format!("  store v{v}, v{base} + {} align 1", 8 * r.below(WORDS - 1) + 1 + r.below(7)));
        }
        17 if r.below(3) == 0 => {
            let n = t.number(SHORT as i64);
            t.line(format!("  memcopy v{base}, v{}, v{n} align 4", 10 + SLOTS));
        }
        _ => {}
    }
}

fn program(r: &mut Rng) -> String {
    let mut t = Text { text: format!("{HELPERS}func @f(v0: ptr, v1: i64, v2: i64) -> i64 export {{\n"), next: 10 };
    t.line(format!("  slot s0 {SHORT} align 8"));
    for k in 1..=SLOTS {
        t.line(format!("  slot s{k} {} align 8", 8 * WORDS + [0, 0, 0, 5][r.below(4)]));
    }
    t.line("b0:".into());
    for k in 1..=SLOTS {
        t.put(format!("slotaddr s{k}+0"));
    }
    let short = t.put("slotaddr s0+0".into());
    let (seven, nine) = (t.number(7), t.put("iconst.i32 9".into()));
    t.line(format!("  store v{seven}, v{short} + 0 align 8\n  store v{nine}, v{short} + 8 align 4"));
    let even: [bool; WORDS] = std::array::from_fn(|_| r.below(3) > 0);
    let mut taste = Taste { steady: std::array::from_fn(|_| even), given: 1, turn: 0 };
    for (k, row) in taste.steady.iter().enumerate() {
        for (w, s) in row.iter().enumerate() {
            let v = t.number(if *s { 7 } else { NUMBERS[r.below(5)] });
            t.line(format!("  store v{v}, v{} + {} align 8", 10 + k, 8 * w));
        }
    }
    let (zero, one) = (t.number(0), t.number(1));
    let most = t.number(WORDS as i64);
    t.next += 2;
    let (i, sum) = (t.next - 2, t.next - 1);
    taste.turn = i;
    t.line(format!("  jump b1(v{zero}, v{zero})\nb1(v{i}: i64, v{sum}: i64):"));
    (0..r.below(5)).for_each(|_| change(r, &mut t, &taste));
    let bit = t.put(format!("lshr v2, v{i}"));
    let bit = t.put(format!("and v{bit}, v{one}"));
    let on = t.put(format!("cmp.ne v{bit}, v{zero}"));
    t.line(format!("  br v{on}, b2, b3\nb2:"));
    (0..r.below(4)).for_each(|_| change(r, &mut t, &taste));
    t.line("  jump b3\nb3:".into());
    let mut all = sum;
    let three = t.number(3);
    for k in 0..SLOTS {
        for w in 0..WORDS {
            if r.below(2) == 0 {
                let x = t.put(format!("load.i64 v{} + {} align 8", 10 + k, 8 * w));
                let y = t.put(format!("mul v{all}, v{three}"));
                all = t.put(format!("add v{x}, v{y}"));
            }
        }
    }
    let next = t.put(format!("add v{i}, v{one}"));
    let less = t.put(format!("cmp.ult v{next}, v{most}"));
    t.line(format!("  br v{less}, b1(v{next}, v{all}), b4\nb4:\n  ret v{all}\n}}"));
    t.text
}

fn run(m: &Module, seed: u64) -> Outcome {
    let mut r = Rng::new(seed);
    let mut machine = Machine::new(m);
    let room = machine.buffer(&[0; 64], 8).unwrap();
    machine.call(m.find("f").unwrap(), &[room, Val::i64(r.below(1000) as i64), Val::i64(r.below(64) as i64)])
}

fn words_that_stand(is_narrow: bool) {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (start, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 600));
    let (mut found, mut left) = (0, 0);
    let loads = |m: &Module| m.bodies.iter().flatten().flat_map(|f| f.blocks.iter().flat_map(|b| b.insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Load(Type::I64, ..))))).count();
    let cpus = if is_narrow { vec![dream_cpu::CpuName::WASM.get()] } else { vec![Opts::default().cpu, dream_cpu::Cpu::named("rva23").unwrap()] };
    for seed in start..start + count {
        let text = program(&mut Rng::new(seed));
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let before = if is_narrow { narrowed(before) } else { before };
        verify::module(&before).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let opts = |cpu| Opts { verify: true, cpu, ..Opts::default() };
        let mut once = before.clone();
        optimize_with(&mut once, &opts(cpus[0]), &[pass_named("standing-words").unwrap()]);
        found += loads(&before) - loads(&once);
        left += loads(&once);
        let mut after = vec![once];
        for cpu in &cpus {
            let mut whole = before.clone();
            optimize(&mut whole, &opts(cpu));
            after.push(whole);
        }
        for k in 0..4 {
            let input = seed * 100 + k;
            let want = run(&before, input);
            assert!(matches!(want, Outcome::Returned(_)), "seed {seed}: {want:?}\n{text}");
            for m in &after {
                assert_eq!(format!("{want:?}"), format!("{:?}", run(m, input)), "seed {seed} {k}\n{text}\n{m}");
            }
        }
    }
    assert!(found as u64 > count && left as u64 > count, "{found} words stand, {left} do not");
}

#[test]
fn a_word_of_records_that_change_places_is_known_where_every_write_agrees() {
    words_that_stand(false);
}

#[test]
fn a_word_of_records_with_short_pointers_is_known_where_every_write_agrees() {
    words_that_stand(true);
}
