use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Inst, Module, parse::parse_module, verify};
use std::fmt::Write;

const ROOM: usize = 1 << 13;
const MIDDLE: usize = 1024;
const CPUS: [&str; 5] = ["znver5", "x86-64-v3", "apple-m1", "rva23", "cascadelake"];
const TYPES: [(&str, usize); 6] = [("i8", 1), ("i16", 2), ("i32", 4), ("f32", 4), ("i64", 8), ("f64", 8)];

#[derive(Clone, Copy, PartialEq)]
enum Shares {
    Nothing,
    AtMost,
    Known(i64),
}

struct Loop {
    text: String,
    shares: Shares,
    size: usize,
}

struct Text(String, usize);

impl Text {
    fn put(&mut self, op: String) -> usize {
        writeln!(self.0, "  v{} = {op}", self.1).unwrap();
        self.1 += 1;
        self.1 - 1
    }
}

fn parts_of_a_record(r: &mut Rng) -> Loop {
    let mut fields = vec![];
    let mut size = 0;
    for _ in 0..1 + r.below(5) {
        let (ty, bytes) = TYPES[r.below(6)];
        if r.below(30) > 0 {
            fields.push((ty, bytes, size, size));
        }
        size += bytes;
    }
    let what = r.below(12);
    if what == 0 && fields.len() > 1 {
        let (a, b) = (r.below(fields.len()), r.below(fields.len()));
        if fields[a].1 == fields[b].1 {
            (fields[a].3, fields[b].3) = (fields[b].3, fields[a].3);
        }
    }
    if what == 1 && !fields.is_empty() {
        let k = r.below(fields.len());
        fields[k].3 += 1;
    }
    if what == 2 && fields.len() > 1 {
        let (from, to) = (fields[r.below(fields.len())].2, r.below(fields.len()));
        (fields[to].2, fields[to].3) = (from, from);
    }
    (1..fields.len()).for_each(|k| fields.swap(k, r.below(k + 1)));
    let sizes = size as i64;
    let shares = match r.below(6) {
        0 | 1 => Shares::Nothing,
        2 => Shares::AtMost,
        3 => Shares::Known(r.below(6 * size + 1) as i64 - 3 * sizes),
        _ => Shares::Known((r.below(9) as i64 - 4) * sizes),
    };
    let share = if shares == Shares::Nothing { "noalias " } else { "" };
    let mut t = Text(format!("func @f(v0: ptr {share}nonnull, v1: ptr {share}nonnull, v2: i64) -> i64 {{\nb0:\n"), 3);
    let down = r.below(3) == 0;
    let (zero, one, wide) = (t.put("iconst.i64 0".into()), t.put("iconst.i64 1".into()), t.put(format!("iconst.i64 {}", if down { -sizes } else { sizes })));
    let from = if let Shares::Known(far) = shares { t.put(format!("addr v0 + {far}")) } else { 1 };
    let i = t.1;
    t.1 += 1;
    writeln!(t.0, "  jump b1(v{zero})\nb1(v{i}: i64):").unwrap();
    let far = t.put(format!("mul v{i}, v{wide}"));
    let (to, from) = (t.put(format!("addr v0 + v{far} * 1 + 0")), t.put(format!("addr v{from} + v{far} * 1 + 0")));
    let fills = r.below(6) == 0;
    let byte = r.below(3) as i64 * 0x5555;
    let all = r.below(2) == 0;
    let mut loaded = vec![];
    for (k, &(ty, bytes, at, _)) in fields.iter().enumerate() {
        let value = if fills && (ty.starts_with('i') || byte == 0) {
            let c = [byte, byte << 16 | byte, byte << 48 | byte << 32 | byte << 16 | byte][bytes.ilog2().max(1) as usize - 1];
            t.put(if ty.starts_with('f') { format!("fconst.{ty} 0x0") } else { format!("iconst.{ty} {}", if bytes == 1 { c & 0x7f } else { c }) })
        } else {
            t.put(format!("load.{ty} v{from} + {} align 1", MIDDLE + fields[k].3))
        };
        loaded.push((value, at));
        while !loaded.is_empty() && !all && r.below(2) == 0 {
            let (v, at) = loaded.swap_remove(r.below(loaded.len()));
            writeln!(t.0, "  store v{v}, v{to} + {} align 1", MIDDLE + at).unwrap();
        }
    }
    for (v, at) in loaded {
        writeln!(t.0, "  store v{v}, v{to} + {} align 1", MIDDLE + at).unwrap();
    }
    let turn = t.put(format!("add v{i}, v{one}"));
    let again = t.put(format!("cmp.ult v{turn}, v2"));
    write!(t.0, "  br v{again}, b1(v{turn}), b2\nb2:\n  ret v{far}\n}}").unwrap();
    Loop { text: t.0, shares, size }
}

fn run(m: &Module, l: &Loop, turns: usize, seed: u64) -> (String, Vec<u8>) {
    let r = &mut Rng::new(seed);
    let data: Vec<u8> = (0..2 * ROOM).map(|_| 1 + r.below(120) as u8).collect();
    let mut k = Machine::new(m);
    let start = k.buffer(&data, 64).unwrap();
    let (mut to, mut from) = (start, start);
    to.w[0] += MIDDLE as u64 * 2;
    from.w[0] += match l.shares {
        Shares::Nothing => ROOM + MIDDLE * 2 + r.below(9),
        _ => (MIDDLE * 2 + r.below(8 * l.size)).saturating_sub(4 * l.size),
    } as u64;
    match k.call(m.find("f").unwrap(), &[to, from, Val::i64(turns as i64)]) {
        Outcome::Returned(v) => (format!("{v:?}"), k.read(start, 2 * ROOM as u64).unwrap().0),
        o => panic!("seed {seed}: {o:?}\n{}", l.text),
    }
}

#[test]
fn records_that_are_copied_part_by_part_arrive_whole() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1000));
    let (mut copies, mut moves, mut fills) = (0, 0, 0);
    for seed in first..first + count {
        let l = parts_of_a_record(&mut Rng::new(seed));
        let m = parse_module(&l.text).unwrap_or_else(|e| panic!("{e}\n{}", l.text));
        verify::module(&m).unwrap();
        let id = m.find("f").unwrap();
        for name in CPUS {
            let mut after = m.clone();
            let mut f = after.bodies[id].take().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(name).unwrap());
            f.compact();
            verify::function(&m, &f).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", l.text));
            let has = |is: fn(&Inst) -> bool| f.insts.iter().any(|i| is(&i.op)) as u64;
            copies += has(|i| matches!(i, Inst::MemCopy(..)));
            moves += has(|i| matches!(i, Inst::MemMove(..)));
            fills += has(|i| matches!(i, Inst::MemSet(..)));
            after.bodies[id] = Some(f);
            for turns in [1, 2, 7, 25] {
                let input = seed * 8 + turns as u64;
                assert!(run(&m, &l, turns, input) == run(&after, &l, turns, input), "seed {seed}, {turns} turns, {name}\n{}\n{after}", l.text);
            }
        }
    }
    eprintln!("{copies} copies, {moves} moves, {fills} fills");
    let least = count * CPUS.len() as u64;
    assert!(copies > least / 8 && moves > least / 12 && fills > least / 60, "{copies} copies, {moves} moves, {fills} fills in {least}");
}
