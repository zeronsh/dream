use dream_cpu::Cpu;
use dream_interp::{Machine, Outcome, Val, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, abreast::ABREAST, optimize_with};
use std::fmt::Write;

const SHAPES: [(&str, u32, u32); 7] = [("f32", 4, 4), ("f32", 4, 4), ("i32", 4, 4), ("f64", 8, 2), ("i64", 8, 2), ("f32", 4, 8), ("i32", 4, 8)];
const FLOATS: [&str; 4] = ["fadd", "fmul", "fsub", "fmin"];
const NUMBERS: [&str; 4] = ["add", "xor", "sub", "and"];

struct Text {
    out: String,
    next: usize,
}
impl Text {
    fn ins(&mut self, what: &str) -> usize {
        self.next += 1;
        writeln!(self.out, " v{} = {what}", self.next).unwrap();
        self.next
    }
}

#[derive(Clone)]
enum Tree {
    Row(usize, u32),
    Lane(usize, u32, u32),
    Same(usize, u32),
    Fixed,
    Pair(&'static str, Box<Tree>, Box<Tree>),
}

fn tree(r: &mut Rng, float: bool, whole: u32, each: u32, depth: u32) -> Tree {
    let near = |r: &mut Rng| 16 * r.below(8) as u32;
    if depth == 0 || r.below(5) == 0 {
        return match r.below(6) {
            0 => Tree::Row(r.below(3), near(r)),
            1 => Tree::Same(r.below(3), near(r)),
            2 => Tree::Fixed,
            _ => Tree::Lane(r.below(3), near(r) / whole * whole, each * r.below((whole / each) as usize) as u32),
        };
    }
    let op = if float { FLOATS } else { NUMBERS }[r.below(4)];
    Tree::Pair(op, Box::new(tree(r, float, whole, each, depth - 1)), Box::new(tree(r, float, whole, each, depth - 1)))
}

fn row(r: &mut Rng, t: &mut Text, tree: &Tree, k: u32, (scalar, each, lanes): (&str, u32, u32)) -> usize {
    let whole = each * lanes;
    match tree {
        Tree::Row(p, at) => t.ins(&format!("load.{scalar}x{lanes} v{p} + {} align {each}", at + k * whole)),
        Tree::Lane(p, at, lane) => {
            let x = t.ins(&format!("load.{scalar} v{p} + {} align {each}", at + k * whole + lane));
            t.ins(&format!("splat.{scalar}x{lanes} v{x}"))
        }
        Tree::Same(p, at) => t.ins(&format!("load.{scalar}x{lanes} v{p} + {at} align {each}")),
        Tree::Fixed => t.ins(&format!("vconst.{scalar}x{lanes} x{}", "00".repeat(whole as usize))),
        Tree::Pair(op, a, b) => {
            let (x, y) = (row(r, t, a, k, (scalar, each, lanes)), row(r, t, b, k, (scalar, each, lanes)));
            let turned = r.below(4) == 0 && !op.ends_with("sub") && *op != "fmin";
            t.ins(&if turned { format!("{op} v{y}, v{x}") } else { format!("{op} v{x}, v{y}") })
        }
    }
}

fn program(r: &mut Rng) -> String {
    let shape = SHAPES[r.below(SHAPES.len())];
    let (scalar, each, lanes) = shape;
    let whole = each * lanes;
    let mut t = Text { out: String::new(), next: 2 };
    let share = ["", " noalias"][(r.below(4) > 0) as usize];
    writeln!(t.out, "func @f(v0: ptr{share}, v1: ptr{share}, v2: ptr{share}) export {{\nb0:").unwrap();
    for lane in (0..if r.below(3) == 0 { 0 } else { 64 / each * 2 }).filter(|_| r.below(80) > 0) {
        t.ins(&format!("load.{scalar} v{} + {} align {each}", lane & 1, lane * each));
    }
    for _ in 0..1 + r.below(2) {
        let depth = 1 + r.below(3) as u32;
        let tree = tree(r, scalar.starts_with('f'), whole, each, depth);
        let (rows, to, at) = (2 + r.below(4) as u32, r.below(3), 16 * r.below(8) as u32);
        let down = r.below(5) == 0;
        for k in 0..rows {
            let k = if down { rows - 1 - k } else { k };
            let x = row(r, &mut t, &tree, k, shape);
            writeln!(t.out, " store v{x}, v{to} + {} align {each}", at + k * whole).unwrap();
            if r.below(12) == 0 {
                let y = t.ins(&format!("load.i32 v{} + {} align 4", r.below(3), 4 * r.below(80)));
                writeln!(t.out, " store v{y}, v{} + {} align 4", r.below(3), 4 * r.below(80)).unwrap();
            }
        }
    }
    t.out + " ret\n}"
}

#[test]
fn rows_of_vectors_joined_keep_what_they_store() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(4000);
    let mut joined = [0; 2];
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = program(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        verify::module(&m).unwrap();
        let apart = text.contains("noalias");
        for (way, cpu) in ["x86-64-v3", "znver5"].into_iter().enumerate() {
            let mut after = m.clone();
            optimize_with(&mut after, &Opts { verify: true, cpu: Cpu::named(cpu).unwrap(), ..Opts::default() }, &[ABREAST]);
            if after.to_string() == m.to_string() {
                continue;
            }
            joined[way] += 1;
            for _ in 0..3 {
                let floats = text.contains("f32") || text.contains("f64");
                let cells: Vec<u8> = (0..400).flat_map(|_| if !floats || r.below(8) == 0 { (r.int(32) as u32).to_le_bytes() } else { (r.below(64) as f32 / 4.0).to_le_bytes() }).collect();
                let places: Vec<usize> = (0..3).map(|k| if apart { k * 512 } else { 16 * r.below(24) }).collect();
                let run = |m| {
                    let mut x = Machine::new(m);
                    let at = x.buffer(&cells, 16).unwrap();
                    let start = at.w[0];
                    let args: Vec<Val> = places.iter().map(|p| { let mut v = at.clone(); v.w[0] = start + *p as u64; v }).collect();
                    match x.call(m.find("f").unwrap(), &args) {
                        Outcome::Returned(_) => x.read(at, cells.len() as u64).unwrap().0,
                        o => panic!("seed {seed}: {o:?}\n{text}"),
                    }
                };
                assert_eq!(run(&m), run(&after), "seed {seed} {cpu}\n{text}\n{after}");
            }
        }
    }
    assert!(joined.iter().all(|n| n * 12 > count), "{joined:?} of {count}");
}
