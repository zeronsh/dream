use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Inst, Module, parse::parse_module, verify};
use std::fmt::Write;

const ROOM: usize = 1 << 15;
const MIDDLE: usize = 64;
const CPUS: [&str; 5] = ["znver5", "x86-64-v3", "apple-m1", "rva23", "cascadelake"];

struct Loop {
    text: String,
    bytes: usize,
    is_apart: bool,
}

struct Text(String, usize);

impl Text {
    fn put(&mut self, op: String) -> usize {
        writeln!(self.0, "  v{} = {op}", self.1).unwrap();
        self.1 += 1;
        self.1 - 1
    }
}

fn places(r: &mut Rng) -> Vec<i64> {
    let mut out = vec![];
    for _ in 0..1 + r.below(2) {
        let first = r.below(12) as i64 - 4;
        out.extend((0..1 + r.below(9) as i64).filter(|_| r.below(12) > 0).map(|k| first + k));
    }
    (1..out.len()).for_each(|k| out.swap(k, r.below(k + 1)));
    if out.is_empty() { vec![0] } else { out }
}

fn neighbours(r: &mut Rng) -> Loop {
    let (ty, bytes) = [("i8", 1), ("i16", 2), ("i16", 2), ("i32", 4), ("f32", 4), ("i64", 8), ("f64", 8)][r.below(7)];
    let is_apart = r.below(4) > 0;
    let share = if is_apart { "noalias " } else { "" };
    let bits = 6 + r.below(5);
    let short = r.below(4) == 0;
    let place = if short { "i32" } else { "i64" };
    let mut t = Text(format!("func @f(v0: ptr {share}nonnull, v1: ptr {share}nonnull, v2: i64, v3: {place}, v4: i64) {{\nb0:\n"), 5);
    let zero = t.put("iconst.i64 0".into());
    let one = t.put("iconst.i64 1".into());
    let far = t.put(format!("iconst.{place} {}", if short { 32 } else { 64 } - bits));
    let mask = t.put(format!("iconst.{place} {}", (1 << bits) - 1));
    let step = if short || r.below(4) == 0 { t.put(format!("iconst.{place} {}", (1i64 << [0, 8, 20, 27][r.below(4)]) + r.below(100) as i64)) } else { 4 };
    let some = r.below(4) == 0;
    let (i, at) = (t.1, t.1 + 1);
    t.1 += 2;
    writeln!(t.0, "  jump b1(v{zero}, v3)\nb1(v{i}: i64, v{at}: {place}):").unwrap();
    let mut from = at;
    if r.below(3) == 0 {
        let turn = if short { t.put(format!("trunc.i32 v{i}")) } else { i };
        let far = t.put(format!("mul v{turn}, v{step}"));
        from = t.put(format!("add v{far}, v3"));
    }
    let mut index = t.put(if r.below(3) == 0 { format!("and v{from}, v{mask}") } else { format!("lshr v{from}, v{far}") });
    if short {
        index = t.put(format!("zext.i64 v{index}"));
    } else if r.below(4) == 0 {
        let cut = t.put(format!("trunc.i32 v{index}"));
        index = t.put(format!("zext.i64 v{cut}"));
    } else if r.below(6) == 0 {
        index = t.put(format!("xor v{index}, v{one}"));
    }
    let home = t.put(format!("addr v0 + v{index} * {bytes} + 0"));
    let (own, same) = (t.put(format!("addr v0 + v{i} * {bytes} + 0")), t.put(format!("addr v1 + v{i} * {bytes} + 0")));
    let first = t.put(format!("load.{ty} v{own} + {MIDDLE} align 1"));
    let after = if some { 4 } else { 0 };
    if some {
        let bit = t.put(format!("and v{i}, v{one}"));
        let odd = t.put(format!("cmp.ne v{bit}, v{zero}"));
        writeln!(t.0, "  br v{odd}, b2, b{after}(v{first})\nb2:").unwrap();
    }
    let mut values: Vec<usize> = places(r).into_iter().map(|k| t.put(format!("load.{ty} v{home} + {} align 1", MIDDLE as i64 + k * bytes as i64))).collect();
    values.push(first);
    let ops: &[&str] = if ty.starts_with('f') { &["fadd", "fsub", "fmul"] } else { &["add", "sub", "xor", "smax"] };
    let mut all = values[0];
    for v in &values[1..] {
        all = t.put(format!("{} v{all}, v{v}", ops[r.below(ops.len())]));
    }
    if some {
        writeln!(t.0, "  jump b{after}(v{all})\nb{after}(v{}: {ty}):", t.1).unwrap();
        all = t.1;
        t.1 += 1;
    }
    writeln!(t.0, "  store v{all}, v{same} + 0 align 1").unwrap();
    let next = t.put(format!("add v{at}, v{step}"));
    let turn = t.put(format!("add v{i}, v{one}"));
    let again = t.put(format!("cmp.ult v{turn}, v2"));
    write!(t.0, "  br v{again}, b1(v{turn}, v{next}), b3\nb3:\n  ret\n}}").unwrap();
    Loop { text: t.0, bytes, is_apart }
}

fn run(m: &Module, l: &Loop, turns: usize, seed: u64) -> Vec<u8> {
    let r = &mut Rng::new(seed);
    let data: Vec<u8> = (0..ROOM).map(|_| 1 + r.below(120) as u8).collect();
    let mut k = Machine::new(m);
    let p = k.buffer(&data, 64).unwrap();
    let to = if l.is_apart { ROOM / 2 + r.below(9) } else { r.below(400) * l.bytes };
    let mut q = p;
    q.w[0] = p.w[0] + to as u64;
    let start = r.next();
    let step = [r.next(), 1 + r.below(1 << 20) as u64, 1 << (40 + r.below(20)), (r.below(1 << 30) as u64).wrapping_neg()][r.below(4)];
    let place = if l.text.contains("v3: i32") { Val::i32(start as i32) } else { Val::i64(start as i64) };
    match k.call(m.find("f").unwrap(), &[p, q, Val::i64(turns as i64), place, Val::i64(step as i64)]) {
        Outcome::Returned(_) => k.read(p, ROOM as u64).unwrap().0,
        o => panic!("seed {seed}: {o:?}\n{}", l.text),
    }
}

#[test]
fn what_lies_side_by_side_at_places_that_are_computed_is_read_as_one_after_the_other() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 400));
    let (mut vectors, mut together) = (0, 0);
    for seed in first..first + count {
        let l = neighbours(&mut Rng::new(seed));
        let m = parse_module(&l.text).unwrap_or_else(|e| panic!("{e}\n{}", l.text));
        verify::module(&m).unwrap();
        let id = m.find("f").unwrap();
        for name in CPUS {
            let mut after = m.clone();
            let mut f = after.bodies[id].take().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(name).unwrap());
            f.compact();
            verify::function(&m, &f).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", l.text));
            vectors += f.values.iter().any(|v| v.ty.is_vector()) as u64;
            together += f.insts.iter().any(|i| matches!(i.op, Inst::Load(ty, ..) if ty.is_int() && !ty.is_vector() && ty.bytes() > l.bytes as u32)) as u64;
            after.bodies[id] = Some(f);
            for turns in [1, 19, 70, 150] {
                let input = seed * 8 + turns as u64;
                assert!(run(&m, &l, turns, input) == run(&after, &l, turns, input), "seed {seed}, {turns} turns, {name}\n{}\n{after}", l.text);
            }
        }
    }
    assert!(vectors > count && together > count / 2, "only {vectors} and {together} of {} were vectorized", CPUS.len() as u64 * count);
}
