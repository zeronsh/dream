use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use std::fmt::Write;

const ROOM: usize = 1 << 14;
const CPUS: [&str; 4] = ["znver5", "znver4", "cascadelake", "x86-64-v3"];

struct Loop {
    text: String,
    columns: Vec<usize>,
    others: usize,
    limited: bool,
}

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
}

fn appends(r: &mut Rng) -> Loop {
    let wide = r.below(3) == 0;
    let kinds: &[(&str, usize)] = if wide { &[("i64", 8), ("f64", 8), ("i32", 4), ("f32", 4)] } else { &[("i32", 4), ("f32", 4)] };
    let columns: Vec<(&str, usize)> = (0..1 + r.below(5)).map(|_| kinds[r.below(kinds.len())]).collect();
    let others = r.below(3);
    let count = columns.len() + others + 1;
    let params: String = (0..count).map(|k| format!(", v{}: i64", k + 4)).collect();
    let mut t = Text { text: format!("func @f(v0: ptr nonnull, v1: i64, v2: i64, v3: i64{params}) -> i64 {{\nb0:\n"), next: count + 4 };
    let zero = t.put("iconst.i64 0".into());
    let one = t.put("iconst.i64 1".into());
    let starts: Vec<usize> = (0..count).map(|k| t.put(format!("addr v0 + v{} * 1 + 0", k + 4))).collect();
    let limited = r.below(2) == 0;
    let from = if r.below(3) == 0 { 2 } else { zero };
    let (i, kept) = (t.next, t.next + 1);
    t.next += 2;
    writeln!(t.text, "  jump b1(v{zero}, v{from})\nb1(v{i}: i64, v{kept}: i64):").unwrap();
    let flags = r.below(2) == 0;
    let mut values: Vec<(usize, &str)> = vec![];
    let mut stores = vec![];
    if limited {
        let fits = t.put(format!("cmp.ult v{kept}, v3"));
        writeln!(t.text, "  check.bounds v{fits}").unwrap();
    }
    for (k, (ty, size)) in columns.iter().enumerate() {
        let source = if r.below(4) == 0 { r.below(count - 1) } else { k };
        let at = t.put(format!("addr v{} + v{i} * {size} + 0", starts[source]));
        let own = t.put(format!("load.{ty} v{at} + 0 align {size}"));
        values.push((own, ty));
        let same: Vec<usize> = values.iter().filter(|v| v.1 == *ty).map(|v| v.0).collect();
        let x = match r.below(6) {
            0 => {
                let op = if ty.starts_with('f') { ["fadd", "fsub", "fmul"][r.below(3)] } else { ["add", "sub", "xor", "and"][r.below(4)] };
                t.put(format!("{op} v{own}, v{}", same[r.below(same.len())]))
            }
            1 if *ty == "i64" => i,
            1 if *ty == "i32" => t.put(format!("trunc.i32 v{i}")),
            2 => same[r.below(same.len())],
            _ => own,
        };
        let to = t.put(format!("addr v{} + v{kept} * {size} + 0", starts[k]));
        let store = format!("  store v{x}, v{to} + 0 align {size}");
        if r.below(3) == 0 { stores.push(store) } else { writeln!(t.text, "{store}").unwrap() }
    }
    let by = if flags {
        let at = t.put(format!("addr v{} + v{i} * 1 + 0", starts[count - 1]));
        t.put(format!("load.i8 v{at} + 0 align 1"))
    } else {
        let (v, ty) = values[r.below(values.len())];
        let limit = if ty.starts_with('f') { "fconst" } else { "iconst" };
        let bits = match ty {
            "f32" => "0x3f800000",
            "f64" => "0x3ff0000000000000",
            _ => "1000000000",
        };
        let k = t.put(format!("{limit}.{ty} {bits}"));
        let one = t.put(format!("{} v{v}, v{k}", if ty.starts_with('f') { "fcmp.olt" } else { ["cmp.slt", "cmp.ult"][r.below(2)] }));
        if r.below(3) == 0 {
            let (v, ty) = values[r.below(values.len())];
            let other = t.put(format!("{} v{v}, v{}", if ty.starts_with('f') { "fcmp.une" } else { "cmp.ne" }, values.iter().find(|x| x.1 == ty).unwrap().0));
            t.put(format!("{} v{one}, v{other}", ["and", "or", "xor"][r.below(3)]))
        } else {
            one
        }
    };
    stores.iter().for_each(|s| writeln!(t.text, "{s}").unwrap());
    let by = t.put(format!("zext.i64 v{by}"));
    let more = if r.below(2) == 0 { t.put(format!("add v{by}, v{kept}")) } else { t.put(format!("add v{kept}, v{by}")) };
    let after = t.put(format!("add v{i}, v{one}"));
    let again = t.put(format!("cmp.ult v{after}, v1"));
    write!(t.text, "  br v{again}, b1(v{after}, v{more}), b2\nb2:\n  ret v{more}\n}}").unwrap();
    Loop { text: t.text, columns: columns.iter().map(|c| c.1).collect(), others, limited }
}

fn run(m: &Module, l: &Loop, turns: usize, near: bool, seed: u64) -> (Option<Vec<Val>>, Vec<u8>) {
    let r = &mut Rng::new(seed);
    let mut data: Vec<u8> = (0..ROOM).map(|_| r.below(256) as u8).collect();
    for k in (0..ROOM).step_by(4) {
        if r.below(2) == 0 {
            data[k..k + 4].copy_from_slice(&((r.below(16) as f32) * 0.25).to_le_bytes());
        }
    }
    let first = if r.below(2) == 0 { 0 } else { r.below(3) };
    let odd = r.below(3) == 0;
    let mut at = 0;
    let mut starts = vec![];
    for size in l.columns.iter().copied().chain(vec![8; l.others]) {
        starts.push(at);
        let whole = 8 * (turns + 3);
        at += if near && r.below(2) == 0 { [size, 16, 64, whole / 2][r.below(4)] / 8 * 8 } else { whole };
    }
    let flags = at + 8 * (turns + 3);
    let share = [1, 4, 8, 15, 16][r.below(5)];
    for k in 0..turns {
        data[flags + k] = if odd && r.below(40) == 0 { 2 } else { (r.below(16) < share) as u8 };
    }
    starts.push(flags);
    if r.below(3) == 0 {
        starts[0] = (flags + turns).next_multiple_of(8);
        data.truncate(starts[0] + ((turns << odd as u32) + first) * l.columns.iter().max().unwrap());
    } else if r.below(2) == 0 {
        data.truncate(flags + turns);
    }
    let limit = if l.limited && r.below(3) == 0 { r.below(turns + 1) } else { turns * 2 + 8 };
    let mut k = Machine::new(m);
    let p = k.buffer(&data, 64).unwrap();
    let args: Vec<Val> = [p, Val::i64(turns as i64), Val::i64(first as i64), Val::i64(limit as i64)].into_iter().chain(starts.iter().map(|s| Val::i64(*s as i64))).collect();
    let end = match k.call(m.find("f").unwrap(), &args) {
        Outcome::Returned(v) => Some(v),
        Outcome::Trapped(..) => None,
        o => panic!("seed {seed}: {o:?}\n{}", l.text),
    };
    (end, k.read(p, data.len() as u64).unwrap().0)
}

#[test]
fn what_a_loop_keeps_is_written_one_after_the_other() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 400));
    let mut packed = 0;
    for seed in first..first + count {
        let l = appends(&mut Rng::new(seed));
        let m = parse_module(&l.text).unwrap_or_else(|e| panic!("{e}\n{}", l.text));
        verify::module(&m).unwrap();
        let id = m.find("f").unwrap();
        for name in CPUS {
            let mut after = m.clone();
            let mut f = after.bodies[id].take().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(name).unwrap());
            f.compact();
            verify::function(&m, &f).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", l.text));
            after.bodies[id] = Some(f);
            packed += after.to_string().contains("packlanes") as u64;
            for (turns, near) in [(1, false), (17, true), (33, false), (70, true), (150, false), (150, true)] {
                let input = seed * 8 + turns as u64;
                assert!(run(&m, &l, turns, near, input) == run(&after, &l, turns, near, input), "seed {seed}, {turns} turns, near {near}, {name}\n{}\n{after}", l.text);
            }
        }
    }
    assert!(packed > count * 3 / 2, "only {packed} of {} write by blocks", 3 * count);
}
