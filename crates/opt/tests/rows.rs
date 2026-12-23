use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, optimize_with, pack::PACK};
use std::fmt::Write;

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

const PLACES: usize = 512;

fn rows(r: &mut Rng) -> String {
    let (one, size) = [("f32", 4), ("f32", 4), ("f64", 8), ("i32", 4), ("i16", 2), ("i8", 1)][r.below(6)];
    let bytes = if r.below(5) == 0 { 32 } else { 16 };
    let lanes = bytes / size;
    let ty = format!("{one}x{lanes}");
    let count = [2, 4, 4, 8][r.below(4)];
    let mut t = Text { text: format!("func @f(v0: ptr, v1: {}) -> i64 {{\nb0:\n", if one.starts_with('f') { one } else { "i8" }), next: 2 };
    let from = |r: &mut Rng| r.below((PLACES - count * bytes) / size + 1) * size;
    let float = one.starts_with('f');
    let mut made: Vec<Vec<usize>> = vec![];
    let near = from(r);
    if r.below(2) == 0 {
        let start = near / bytes * bytes;
        let all: Vec<usize> = (0..count * lanes).map(|k| t.put(format!("load.{one} v0 + {} align {size}", (start + k * size).min(PLACES - size)))).collect();
        let columns = 1 + r.below(lanes.min(4));
        for _ in 0..columns {
            let j = r.below(lanes);
            made.push((0..count).map(|k| t.put(format!("splat.{ty} v{}", all[k * lanes + j]))).collect());
        }
    }
    let steps = 2 + r.below(12);
    let turns_from = if r.below(3) == 0 { r.below(steps) } else { steps };
    let mut turn = None;
    for step in 0..steps {
        if step >= turns_from && turn.is_none() && !made.is_empty() {
            let carried: Vec<Vec<usize>> = (0..1 + r.below(2)).map(|_| made[r.below(made.len())].clone()).collect();
            let zero = t.put("iconst.i64 0".into());
            let given: String = carried.iter().flatten().map(|v| format!(", v{v}")).collect();
            write!(t.text, " jump b1(v{zero}{given})\nb1(v{}: i64", t.next).unwrap();
            let count_of_turns = t.next;
            t.next += 1;
            for row in &carried {
                made.push((0..row.len()).map(|k| t.next + k).collect());
                t.next += row.len();
                for v in made.last().unwrap() {
                    write!(t.text, ", v{v}: {ty}").unwrap();
                }
            }
            t.text.push_str("):\n");
            turn = Some((count_of_turns, carried.len()));
        }
        let old = |r: &mut Rng, made: &[Vec<usize>]| made[made.len() - 1 - r.below(made.len().min(4))].clone();
        let kind = if made.is_empty() { r.below(4) } else { r.below(12) };
        let start = if r.below(2) == 0 { near } else { from(r) };
        let odd = r.below(12) == 0;
        let row = match kind {
            0 => {
                let v = t.put(format!("load.{ty} v0 + {start} align {size}"));
                vec![v; count]
            }
            1 => (0..count).map(|k| t.put(format!("load.{ty} v0 + {} align {size}", start + k * bytes))).collect(),
            2 => {
                let v = match one {
                    "i16" | "i32" => t.put(format!("sext.{one} v1")),
                    _ => 1,
                };
                let v = t.put(format!("splat.{ty} v{v}"));
                vec![v; count]
            }
            3 => {
                let step = if odd { size } else { bytes };
                let first = r.below((PLACES - count * step) / size) * size;
                let all: Vec<usize> = (0..count).map(|k| t.put(format!("load.{one} v0 + {} align {size}", first + k * step))).collect();
                all.iter().map(|x| t.put(format!("splat.{ty} v{x}"))).collect()
            }
            4 => {
                let a = old(r, &made);
                let mask: String = (0..lanes).map(|_| format!("{:02x}", r.below(2 * lanes))).collect();
                a.iter().map(|x| t.put(format!("shuffle v{x}, v{x}, x{mask}"))).collect()
            }
            5 => {
                let a = old(r, &made);
                for (k, x) in a.iter().enumerate() {
                    writeln!(t.text, " store v{x}, v0 + {} align {size}", start + k * bytes).unwrap();
                }
                continue;
            }
            _ => {
                let (a, b) = (old(r, &made), old(r, &made));
                let ops: &[&str] = if float { &["fadd", "fsub", "fmul", "fmul", "fdiv"] } else { &["add", "sub", "xor", "and", "smax", "umin"] };
                let op = ops[r.below(ops.len())];
                (0..count)
                    .map(|k| {
                        let (x, y) = if r.below(5) == 0 { (b[k], a[k]) } else { (a[k], b[k]) };
                        t.put(format!("{} v{x}, v{y}", if odd && k == 1 { ops[0] } else { op }))
                    })
                    .collect()
            }
        };
        made.push(row);
    }
    let out = from(r);
    for (k, x) in made.last().unwrap().iter().enumerate() {
        writeln!(t.text, " store v{x}, v0 + {} align {size}", out + k * bytes).unwrap();
    }
    if r.below(3) == 0 {
        let row = &made[r.below(made.len())];
        writeln!(t.text, " store v{}, v0 + {} align {size}", row[r.below(count)], from(r)).unwrap();
    }
    if let Some((turn, carried)) = turn {
        let one = t.put("iconst.i64 1".into());
        let next = t.put(format!("add v{turn}, v{one}"));
        let last = t.put(format!("iconst.i64 {}", 1 + r.below(4)));
        let more = t.put(format!("cmp.slt v{next}, v{last}"));
        let given: String = (0..carried).flat_map(|_| made[made.len() - 1 - r.below(made.len().min(3))].clone()).map(|v| format!(", v{v}")).collect();
        writeln!(t.text, " br v{more}, b1(v{next}{given}), b2\nb2:").unwrap();
    }
    let zero = t.put("iconst.i64 0".into());
    write!(t.text, " ret v{zero}\n}}").unwrap();
    t.text
}

#[test]
fn rows_side_by_side_become_wider_rows() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(3000);
    let widths = [("znver5", "64"), ("x86-64-v3", "32")];
    let mut joined = [0; 2];
    for seed in 0..count {
        let text = rows(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let f = m.find("f").unwrap();
        let run = |m: &Module| {
            let mut machine = Machine::new(m);
            let mut r = Rng::new(seed ^ 77);
            let data: Vec<u8> = if text.contains("f64") {
                (0..PLACES / 8).flat_map(|_| ((r.below(64) as f64 - 20.0) * 0.375).to_le_bytes()).collect()
            } else {
                (0..PLACES / 4).flat_map(|_| ((r.below(64) as f32 - 20.0) * 0.25).to_le_bytes()).collect()
            };
            let p = machine.buffer(&data, 64).unwrap();
            let x = if text.contains("v1: f32") { Val::f32(1.5) } else if text.contains("v1: f64") { Val::f64(-2.5) } else { Val::i8(3) };
            match machine.call(f, &[p, x]) {
                Outcome::Returned(_) => machine.read(p, PLACES as u64).unwrap(),
                o => panic!("seed {seed}: {o:?}\n{text}"),
            }
        };
        let before = run(&m);
        for (k, (cpu, _)) in widths.iter().enumerate() {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, cpu: Cpu::named(cpu).unwrap(), ..Opts::default() }, &[PACK]);
            joined[k] += (after.to_string() != m.to_string()) as u64;
            let got = run(&after);
            assert!(before == got, "seed {seed} for {cpu}\n{text}\n{after}");
        }
    }
    assert!(joined.iter().all(|j| j * 8 > count), "{joined:?} of {count} were joined");
}
