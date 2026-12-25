use dream_interp::{Machine, Outcome, Val, narrow::narrowed, rng::Rng};
use dream_ir::{Inst, Module, parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const COUNT: usize = 20;
const ROOM: usize = COUNT + 4;

fn program(r: &mut Rng) -> String {
    let (ty, size) = [("i32", 4), ("f32", 4), ("i64", 8), ("i8", 1)][r.below(4)];
    let float = ty == "f32";
    let mut text = "func @f(v0: ptr, v1: ptr, v2: ptr, v3: i64, v4: i64) -> i64 export {\nb0:\n  v5 = iconst.i64 0\n  v6 = iconst.i64 1\n".to_string();
    let mut next = 7;
    let mut put = |text: &mut String, op: String| {
        writeln!(text, "  v{next} = {op}").unwrap();
        next += 1;
        next - 1
    };
    let one = put(&mut text, if float { "fconst.f32 0x3f800000".into() } else { format!("iconst.{ty} 3") });
    let i = put(&mut text, "iconst.i64 0".into()) + 1;
    put(&mut text.clone(), String::new());
    writeln!(text, "  jump b1(v5)\nb1(v{i}: i64):").unwrap();
    let places: Vec<usize> = (0..3).map(|k| put(&mut text, format!("addr v{k} + v{i} * {size} + 0"))).collect();
    let read: Vec<usize> = places.iter().map(|p| put(&mut text, format!("load.{ty} v{p} + 0 align {size}"))).collect();
    let less = |x: usize, y: usize| if float { format!("fcmp.olt v{x}, v{y}") } else { format!("cmp.slt v{x}, v{y}") };
    let first = put(&mut text, less(read[0], read[1]));
    let either = r.below(2) == 0;
    writeln!(text, "  br v{first}, b2, b{}", if either { 4 } else { 3 }).unwrap();
    if either {
        let second = put(&mut text.clone(), String::new());
        writeln!(text, "b4:\n  v{second} = {}\n  br v{second}, b2, b3", less(read[1], read[2])).unwrap();
    }
    let given = 1 + r.below(2);
    let places_written: Vec<(usize, usize)> = (0..1 + r.below(3)).map(|_| (places[r.below(3)], size * r.below(2))).collect();
    for arm in 0..2 {
        writeln!(text, "b{}:", arm + 2).unwrap();
        let mut known = read.clone();
        known.push(one);
        for (p, off) in &places_written {
            for _ in 0..r.below(3) {
                let (x, y) = (known[r.below(known.len())], known[r.below(known.len())]);
                known.push(put(&mut text, format!("{} v{x}, v{y}", if float { "fadd" } else { "add" })));
            }
            let (p, off) = if r.below(6) == 0 { (places[r.below(3)], 0) } else { (*p, *off) };
            writeln!(text, "  store v{}, v{p} + {off} align {size}", known[r.below(known.len())]).unwrap();
            if r.below(6) == 0 {
                known.push(put(&mut text, format!("load.{ty} v{} + 0 align {size}", places[r.below(3)])));
            }
            if r.below(10) == 0 {
                let fits = put(&mut text, format!("cmp.ult v{i}, v4"));
                writeln!(text, "  check.bounds v{fits}").unwrap();
            }
        }
        let args: Vec<String> = (0..given).map(|_| format!("v{}", known[r.below(known.len())])).collect();
        writeln!(text, "  jump b5({})", args.join(", ")).unwrap();
    }
    let params: Vec<usize> = (0..given).map(|_| put(&mut text.clone(), String::new())).collect();
    writeln!(text, "b5({}):", params.iter().map(|v| format!("v{v}: {ty}")).collect::<Vec<_>>().join(", ")).unwrap();
    for (k, v) in params.iter().enumerate() {
        writeln!(text, "  store v{v}, v{} + 0 align {size}", places[k]).unwrap();
    }
    let on = put(&mut text, format!("add v{i}, v6"));
    let again = put(&mut text, format!("cmp.ult v{on}, v3"));
    write!(text, "  br v{again}, b1(v{on}), b6\nb6:\n  ret v{on}\n}}").unwrap();
    text
}

fn run(m: &Module, seed: u64) -> (Outcome, Vec<u8>) {
    let mut r = Rng::new(seed);
    let mut machine = Machine::new(m);
    let bytes: Vec<Vec<u8>> = (0..3).map(|_| (0..8 * ROOM).map(|_| if r.below(4) == 0 { 0 } else { r.below(256) as u8 & 0xbf }).collect()).collect();
    let mut args: Vec<Val> = bytes.iter().map(|b| machine.buffer(b, 8).unwrap()).collect();
    if r.below(4) == 0 {
        args[1] = args[0];
    }
    let count = 1 + r.below(COUNT);
    args.push(Val::i64(count as i64));
    args.push(Val::i64((if r.below(3) == 0 { count / 2 } else { COUNT }) as i64));
    let out = machine.call(m.find("f").unwrap(), &args);
    let left = (0..3).flat_map(|k| machine.read(args[k], 8 * ROOM as u64).unwrap().0).collect();
    (out, left)
}

fn made_once_with_the_same_bytes(is_narrow: bool) {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (start, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 600));
    let (mut joined, mut panics, mut answers) = (0, 0, 0);
    let stores = |m: &Module| m.bodies.iter().flatten().flat_map(|f| f.blocks.iter().flat_map(|b| b.insts.iter().filter(|i| matches!(f.insts[**i].op, Inst::Store(..))))).count();
    for seed in start..start + count {
        let text = program(&mut Rng::new(seed));
        let before = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let before = if is_narrow { narrowed(before) } else { before };
        verify::module(&before).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let cpu = if is_narrow { dream_cpu::CpuName::WASM.get() } else { Opts::default().cpu };
        let opts = Opts { verify: true, cpu, ..Opts::default() };
        let mut once = before.clone();
        optimize_with(&mut once, &opts, &[pass_named("join-stores").unwrap()]);
        joined += (stores(&once) < stores(&before)) as u64;
        let mut whole = before.clone();
        optimize(&mut whole, &opts);
        for k in 0..6 {
            let input = seed * 100 + k;
            let (want, left) = run(&before, input);
            let returned = matches!(want, Outcome::Returned(_));
            assert!(returned || matches!(want, Outcome::Trapped(..)), "seed {seed}: {want:?}\n{text}");
            panics += !returned as u64;
            answers += returned as u64;
            for (after, precise) in [(&once, true), (&whole, returned)] {
                let (got, now) = run(after, input);
                assert_eq!(format!("{want:?}"), format!("{got:?}"), "seed {seed} {k}\n{text}\n{after}");
                assert!(!precise || left == now, "seed {seed} {k}: other bytes were written\n{text}\n{after}");
            }
        }
    }
    assert!(joined * 3 > count && panics > count / 20 && answers > count, "{joined} joined, {panics} panics, {answers} answers");
}

#[test]
fn stores_made_on_every_way_are_made_once_and_leave_the_same_bytes() {
    made_once_with_the_same_bytes(false);
}

#[test]
fn stores_behind_short_pointers_are_made_once_and_leave_the_same_bytes() {
    made_once_with_the_same_bytes(true);
}
