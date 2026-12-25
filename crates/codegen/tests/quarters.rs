#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const LANES: [(&str, usize); 6] = [("f32", 4), ("i32", 4), ("f64", 8), ("i64", 8), ("i16", 2), ("i8", 1)];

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

fn number(r: &mut Rng, t: &mut Text, ty: &str, size: usize) -> usize {
    let at = size * r.below(400 / size);
    match (r.below(7), ty) {
        (6, _) => {
            let v = t.put(format!("load.{ty}x{} v0 + {at} align 1", 16 / size));
            t.put(format!("extract v{v}, {}", if r.below(3) == 0 { 16 / size - 1 } else { 0 }))
        }
        (0, "f32") => t.put(["fconst.f32 0x3f800000", "fconst.f32 0x00000000", "fconst.f32 0x80000000"][r.below(3)].into()),
        (0, "f64") => t.put(["fconst.f64 0x3ff0000000000000", "fconst.f64 0x0000000000000000"][r.below(2)].into()),
        (0, _) => t.put(format!("iconst.{ty} {}", [0, 1, 77][r.below(3)])),
        (1..=3, "i32" | "i64") => {
            let x = t.put(format!("load.f{} v0 + {at} align {size}", 8 * size));
            t.put(format!("bitcast.{ty} v{x}"))
        }
        _ => t.put(format!("load.{ty} v0 + {at} align {size}")),
    }
}

fn lanes_put_one_by_one(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let (ty, size) = LANES[[0, 0, 0, 1, 1, 2, 3, 4, 5][r.below(9)]];
    let bytes = [16, 32, 32, 32, 64][r.below(5)];
    let count = bytes / size;
    let whole = format!("{ty}x{count}");
    let mut v = match r.below(5) {
        0 | 1 => t.put(format!("vconst.{whole} x{}", "00".repeat(bytes))),
        2 => t.put(format!("vconst.{whole} x{}", (0..bytes).map(|k| if size > 2 && k % size == size - 1 { "3f".into() } else { format!("{:02x}", r.below(256)) }).collect::<String>())),
        3 => {
            let x = number(r, &mut t, ty, size);
            t.put(format!("splat.{whole} v{x}"))
        }
        _ => t.put(format!("load.{whole} v0 + {} align 1", r.below(64))),
    };
    let mut order: Vec<usize> = (0..count).collect();
    for k in (1..count).rev() {
        order.swap(k, r.below(k + 1));
    }
    if r.below(2) == 0 {
        order.sort_unstable();
    }
    let kept = [count, count, count * 3 / 4, count / 2, 2, 3][r.below(6)];
    let mut beside = vec![];
    let given: Vec<usize> = (0..4).map(|_| number(r, &mut t, ty, size)).collect();
    for lane in order.into_iter().take(kept) {
        let x = if r.below(3) == 0 { given[r.below(4)] } else { number(r, &mut t, ty, size) };
        v = t.put(format!("insert v{v}, v{x}, {lane}"));
        if r.below(24) == 0 {
            beside.push(v);
        }
        if r.below(24) == 0 {
            let x = number(r, &mut t, ty, size);
            v = t.put(format!("insert v{v}, v{x}, {lane}"));
        }
        if r.below(count * 4) == 0 {
            writeln!(t.text, "  jump b{0}\nb{0}:", t.next).unwrap();
        }
    }
    let mut at = 448;
    let mut write = |t: &mut Text, v: usize, bytes: usize| {
        writeln!(t.text, "  store v{v}, v0 + {at} align 1").unwrap();
        at += bytes;
    };
    let shuffle = |t: &mut Text, v: usize, from: usize, to: usize| {
        let lanes: String = (0..to).map(|k| format!("{:02x}", from + k)).collect();
        t.put(format!("shuffle v{v}, v{v}, x{lanes}"))
    };
    if bytes > 16 && r.below(3) > 0 {
        let row = 16 / size;
        let low = shuffle(&mut t, v, 0, row);
        let high = shuffle(&mut t, v, count - row, row);
        let half = shuffle(&mut t, v, 0, count / 2);
        if r.below(2) == 0 {
            v = t.put(format!("insert v{v}, v{}, {}", given[0], r.below(count)));
        }
        let one = r.below(bytes / 16);
        let rows: String = (0..count).map(|k| format!("{:02x}", one * row + k % row)).collect();
        let again = t.put(format!("shuffle v{v}, v{v}, x{rows}"));
        let sum = if ty.starts_with('f') { "fadd" } else { "add" };
        let both = t.put(format!("{sum} v{low}, v{high}"));
        write(&mut t, low, 16);
        write(&mut t, half, bytes / 2);
        write(&mut t, both, 16);
        write(&mut t, again, bytes);
    }
    for v in beside.into_iter().take(3).chain([v]) {
        write(&mut t, v, bytes);
    }
    writeln!(t.text, "  v{0} = iconst.i64 1\n  ret v{0}\n}}", t.next).unwrap();
    t.text
}

#[test]
fn a_vector_made_of_numbers_holds_each_in_its_lane() {
    let setting = |name: &str, usual: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(usual);
    let (start, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 300));
    for seed in start..start + count {
        let r = &mut Rng::new(seed);
        let text = lanes_put_one_by_one(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 8 == 0 {
            valid(&m);
        }
        let mem: Vec<u8> = (0..1024).map(|k| if k % 4 == 3 { 0x40 } else { r.below(256) as u8 }).collect();
        agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
    }
}
