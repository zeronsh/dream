use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use std::fmt::Write;

const ROOM: usize = 1 << 16;
const CPUS: [&str; 5] = ["znver5", "x86-64-v3", "apple-m1", "rva23", "cascadelake"];

struct Loop {
    text: String,
    members: Vec<usize>,
    bytes: usize,
}

fn columns(r: &mut Rng, is_narrow: bool) -> Loop {
    let (ty, bytes) = [("i8", 1), ("i16", 2), ("i32", 4), ("f32", 4), ("i64", 8), ("f64", 8)][r.below(6)];
    let float = ty.starts_with('f');
    let records = bytes <= 4 && r.below(3) != 0;
    let read = 1 + r.below(if records { 3 } else { 5 });
    let written = r.below(if records { 3 } else { 6 });
    let mut members = vec![1; read + written];
    if records || written == 0 {
        members.push(if bytes <= 4 { [5, 7][r.below(2)] } else { 1 });
    }
    let count = members.len();
    let params: String = (0..count).map(|k| format!(", v{}: i64", k + 2)).collect();
    let mut t = format!("{}func @f(v0: {} nonnull, v1: i64{params}) {{\nb0:\n", if is_narrow { "narrow\n\n" } else { "" }, if is_narrow { "ptr32" } else { "ptr" });
    let mut next = count + 2;
    let mut put = |t: &mut String, op: String| {
        writeln!(t, "  v{next} = {op}").unwrap();
        next += 1;
        next - 1
    };
    let zero = put(&mut t, "iconst.i64 0".into());
    let one = put(&mut t, "iconst.i64 1".into());
    if is_narrow {
        let room = put(&mut t, format!("iconst.i64 {ROOM}"));
        for v in 1..count + 2 {
            let fits = put(&mut t, format!("cmp.ult v{v}, v{room}"));
            writeln!(t, "  assume v{fits}").unwrap();
        }
    }
    let starts: Vec<usize> = (0..count).map(|k| put(&mut t, format!("addr v0 + v{} * 1 + 0", k + 2))).collect();
    let i = put(&mut t, "iconst.i64 0".into()) + 1;
    writeln!(t, "  jump b1(v{zero})\nb1(v{i}: i64):").unwrap();
    let mut next = i + 1;
    let mut put = |t: &mut String, op: String| {
        writeln!(t, "  v{next} = {op}").unwrap();
        next += 1;
        next - 1
    };
    let mut values: Vec<usize> = vec![];
    for from in &starts[..read] {
        let at = put(&mut t, format!("addr v{from} + v{i} * {bytes} + 0"));
        values.push(put(&mut t, format!("load.{ty} v{at} + 0 align 1")));
    }
    for _ in 0..1 + r.below(5) {
        let (a, b) = (values[r.below(values.len())], values[r.below(values.len())]);
        let op = if float { ["fadd", "fsub", "fmul"][r.below(3)] } else { ["add", "sub", "xor", "mul", "smax"][r.below(5)] };
        values.push(put(&mut t, format!("{op} v{a}, v{b}")));
    }
    let late = r.below(2) == 0;
    let mut stores = vec![];
    for k in read..count {
        let at = put(&mut t, format!("addr v{} + v{i} * {} + 0", starts[k], members[k] * bytes));
        for m in 0..members[k] {
            let store = format!("  store v{}, v{at} + {} align 1", values[r.below(values.len())], m * bytes);
            if late { stores.insert(r.below(stores.len() + 1), store) } else { writeln!(t, "{store}").unwrap() }
        }
    }
    stores.iter().for_each(|s| writeln!(t, "{s}").unwrap());
    let after = put(&mut t, format!("add v{i}, v{one}"));
    let again = put(&mut t, format!("cmp.ult v{after}, v1"));
    write!(t, "  br v{again}, b1(v{after}), b2\nb2:\n  ret\n}}").unwrap();
    Loop { text: t, members, bytes }
}

fn run(m: &Module, l: &Loop, turns: usize, near: bool, seed: u64) -> Vec<u8> {
    let r = &mut Rng::new(seed);
    let data: Vec<u8> = (0..ROOM).map(|_| 1 + r.below(120) as u8).collect();
    let mut at = 0;
    let mut starts = vec![];
    for n in &l.members {
        starts.push(at);
        let whole = n * l.bytes * turns;
        at += if near && r.below(2) == 0 { [l.bytes, 16, 64, whole / 2][r.below(4)] / l.bytes * l.bytes } else { whole + r.below(3) * l.bytes };
    }
    (1..starts.len()).for_each(|k| starts.swap(k, r.below(k + 1)));
    if !near {
        let mut end = 0;
        starts.iter_mut().zip(&l.members).for_each(|(s, n)| {
            *s = end;
            end += n * l.bytes * turns;
        });
    }
    let mut k = Machine::new(m);
    let p = k.buffer(&data, 64).unwrap();
    let args: Vec<Val> = [p, Val::i64(turns as i64)].into_iter().chain(starts.iter().map(|s| Val::i64(*s as i64))).collect();
    match k.call(m.find("f").unwrap(), &args) {
        Outcome::Returned(_) => k.read(p, ROOM as u64).unwrap().0,
        o => panic!("seed {seed}: {o:?}\n{}", l.text),
    }
}

fn written_as_one_after_the_other(is_narrow: bool) {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 400));
    let (mut vectors, mut wide) = (0, 0);
    for seed in first..first + count {
        let l = columns(&mut Rng::new(seed), is_narrow);
        let m = parse_module(&l.text).unwrap_or_else(|e| panic!("{e}\n{}", l.text));
        verify::module(&m).unwrap();
        let id = m.find("f").unwrap();
        for name in CPUS {
            let mut after = m.clone();
            let mut f = after.bodies[id].take().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(name).unwrap());
            f.compact();
            verify::function(&m, &f).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", l.text));
            let has = f.values.iter().any(|v| v.ty.is_vector());
            vectors += has as u64;
            wide += (has && l.members.last().is_some_and(|n| *n > 1)) as u64;
            after.bodies[id] = Some(f);
            for (turns, near) in [(1, false), (37, true), (70, true), (150, false), (150, true)] {
                let input = seed * 8 + turns as u64;
                assert!(run(&m, &l, turns, near, input) == run(&after, &l, turns, near, input), "seed {seed}, {turns} turns, near {near}, {name}\n{}\n{after}", l.text);
            }
        }
    }
    assert!(vectors > count && wide > count / 4, "only {vectors} and {wide} of {} were vectorized", CPUS.len() as u64 * count);
}

#[test]
fn columns_and_records_that_may_overlap_are_written_as_one_after_the_other() {
    written_as_one_after_the_other(false);
}

#[test]
fn columns_and_records_behind_short_pointers_are_written_as_one_after_the_other() {
    written_as_one_after_the_other(true);
}
