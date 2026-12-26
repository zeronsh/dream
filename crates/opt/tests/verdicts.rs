use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, narrow::narrowed, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, pack::PACK};
use std::fmt::Write;

const PLACES: usize = 64;
const TURNS: usize = 24;

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
}

fn verdicts(r: &mut Rng) -> String {
    let (one, size) = [("f32", 4), ("f32", 4), ("f64", 8)][r.below(3)];
    let mut t = Text { text: "func @f(v0: ptr, v1: ptr) -> i64 {\nb0:\n".into(), next: 2 };
    let inside = r.below(3) > 0;
    let held: Vec<usize> = (0..PLACES).map(|k| t.put(format!("load.{one} v0 + {} align {size}", k * size))).collect();
    let zero = t.put("iconst.i64 0".into());
    let step = t.put("iconst.i64 1".into());
    let last = t.put(format!("iconst.i64 {TURNS}"));
    let (turn, sum) = (t.next, t.next + 1);
    t.next += 2;
    writeln!(t.text, " jump b1(v{zero}, v{zero})\nb1(v{turn}: i64, v{sum}: i64):").unwrap();
    let here: Vec<usize> = (0..4)
        .map(|k| {
            let p = t.put(format!("addr v0 + v{turn} * {size} + {}", k * 5 * size));
            t.put(format!("load.{one} v{p} + 0 align {size}"))
        })
        .collect();
    let count = 2 + r.below(18);
    let shape: Vec<(usize, usize)> = (0..1 + r.below(4)).map(|_| (r.below(5), r.below(4))).collect();
    let cc = ["olt", "ole", "ogt", "oge", "oeq", "une"][r.below(6)];
    let odd = if r.below(3) == 0 { r.below(count) } else { count };
    let known = r.below(4) == 0;
    let value = |r: &mut Rng, t: &mut Text| if known && r.below(2) == 0 { t.put(format!("fconst.{one} {}", if size == 4 { ["0x3f000000", "0xbf800000", "0x40000000"] } else { ["0x3fe0000000000000", "0xbff0000000000000", "0x4000000000000000"] }[r.below(3)])) } else { held[r.below(PLACES)] };
    let mut said = vec![];
    let mut earlier: Vec<Vec<usize>> = vec![vec![]; shape.len()];
    let shared = r.below(2) == 0;
    for k in 0..count {
        let mut acc = here[r.below(if inside { 1 } else { 4 })];
        for ((kind, from), earlier) in shape.iter().zip(&mut earlier) {
            if shared && !earlier.is_empty() && r.below(3) == 0 {
                acc = earlier[r.below(earlier.len())];
                continue;
            }
            let other = value(r, &mut t);
            acc = match kind {
                0 => t.put(format!("fadd v{acc}, v{other}")),
                1 => t.put(format!("fmul v{other}, v{acc}")),
                2 => t.put(format!("fsub v{}, v{acc}", here[*from])),
                3 => t.put(format!("fneg v{acc}")),
                _ => {
                    let x = t.put(format!("fmul v{}, v{other}", here[*from]));
                    t.put(format!("fadd v{acc}, v{x}"))
                }
            };
            earlier.push(acc);
        }
        let limit = value(r, &mut t);
        said.push(t.put(format!("fcmp.{} v{acc}, v{limit}", if k == odd { "oge" } else { cc })));
    }
    if r.below(4) == 0 {
        let bits = t.put(format!("cmp.slt v{turn}, v{step}"));
        said.insert(r.below(said.len()), bits);
    }
    let twice = if r.below(4) == 0 { Some(said[r.below(said.len())]) } else { None };
    let join = ["and", "or"][r.below(2)];
    while said.len() > 1 {
        let (a, b) = if r.below(2) == 0 { (said.remove(0), said.remove(0)) } else { (said.pop().unwrap(), said.remove(0)) };
        let op = if r.below(24) == 0 { "xor" } else { join };
        said.insert(if r.below(2) == 0 { 0 } else { said.len() }, t.put(format!("{op} v{a}, v{b}")));
    }
    let mut now = sum;
    for x in said.into_iter().chain(twice) {
        let two = t.put(format!("add v{now}, v{now}"));
        let bit = t.put(format!("zext.i64 v{x}"));
        now = t.put(format!("add v{two}, v{bit}"));
    }
    let next = t.put(format!("add v{turn}, v{step}"));
    let more = t.put(format!("cmp.slt v{next}, v{last}"));
    write!(t.text, " br v{more}, b1(v{next}, v{now}), b2\nb2:\n ret v{now}\n}}").unwrap();
    t.text
}

#[test]
fn comparisons_joined_by_one_word_are_made_at_once() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(2000);
    let start: u64 = std::env::var("DREAM_FUZZ_FROM").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let cpus = ["znver5", "x86-64-v3", "armv8-a", "apple-m1", "rva23", "wasm"];
    let mut joined = [0; 6];
    for seed in start..start + count {
        let text = verdicts(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let short = narrowed(m.clone());
        verify::module(&short).unwrap();
        let f = m.find("f").unwrap();
        let run = |m: &Module, from: u64| {
            let mut machine = Machine::new(m);
            let mut r = Rng::new(seed ^ from);
            let number = |r: &mut Rng| match r.below(24) {
                0 => f64::NAN,
                1 => -0.0,
                2 => f64::INFINITY,
                _ => (r.below(32) as f64 - 12.0) * 0.25,
            };
            let data: Vec<u8> = if text.contains("f64") { (0..PLACES).flat_map(|_| number(&mut r).to_le_bytes()).collect() } else { (0..PLACES).flat_map(|_| (number(&mut r) as f32).to_le_bytes()).collect() };
            let p = machine.buffer(&data, 64).unwrap();
            match machine.call(f, &[p, p]) {
                Outcome::Returned(v) => v,
                o => panic!("seed {seed}: {o:?}\n{text}"),
            }
        };
        for (k, cpu) in cpus.iter().enumerate() {
            let m = if *cpu == "wasm" { &short } else { &m };
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, cpu: Cpu::named(cpu).unwrap(), ..Opts::default() }, &[PACK]);
            joined[k] += after.to_string().contains("movemask") as u64;
            for from in [77, 78, 79] {
                assert!(run(m, from) == run(&after, from), "seed {seed} for {cpu}\n{text}\n{after}");
            }
        }
    }
    assert!(joined.iter().all(|j| j * 4 > count), "{joined:?} of {count} were joined");
}
