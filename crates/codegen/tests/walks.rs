#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const STRIDES: [i64; 16] = [3, 5, 6, 7, 12, 12, 12, 16, 16, 20, 24, 24, 32, 40, 48, 64];
const KINDS: [(&str, i64); 4] = [("i8", 1), ("i16", 2), ("i32", 4), ("i64", 8)];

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
    fn fresh(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
    fn number(&mut self, k: i64) -> usize {
        self.put(format!("iconst.i64 {k}"))
    }
}

fn field(r: &mut Rng, t: &mut Text, at: usize, stride: i64) -> usize {
    let (ty, size) = KINDS[r.below(4)];
    let off = r.below((stride + 8) as usize) as i64;
    let x = t.put(format!("load.{ty} v{at} + {off} align 1"));
    if size == 8 { x } else { t.put(format!("zext.i64 v{x}")) }
}

fn over_records(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let stride = STRIDES[r.below(16)];
    let most = 900 / stride;
    let start = [0, 0, 0, 1, 2][r.below(5)];
    let first = t.number(start);
    let zero = t.number(0);
    let known = r.below(4) == 0;
    let limit = if known {
        t.number(start + 1 + r.below((most - start - 1) as usize) as i64)
    } else {
        let x = t.put("load.i64 v0 + 0 align 8".into());
        let k = t.number(most);
        t.put(format!("urem v{x}, v{k}"))
    };
    let never = r.below(6) == 0;
    let limit = if never && !known {
        let far = t.number([i64::MAX, -1, 1 << 62 | 3, 1 << 61 | 4, 1 << 60 | 5, i64::MIN + 9][r.below(6)]);
        let odd = t.put(format!("cmp.ne v{limit}, v{zero}"));
        t.put(format!("select v{odd}, v{far}, v{limit}"))
    } else {
        limit
    };
    let leaves = never || r.below(3) == 0;
    let unequal = r.below(3) == 0;
    let guarded = unequal || r.below(2) == 0;
    let base = if r.below(3) == 0 { t.put("addr v0 + 8".into()) } else { 0 };
    if guarded {
        let any = if start == 0 && r.below(2) == 0 { t.put(format!("cmp.ne v{limit}, v{zero}")) } else { t.put(format!("cmp.ult v{first}, v{limit}")) };
        writeln!(t.text, "  br v{any}, b1, b9(v{zero})\nb1:").unwrap();
    }
    let (i, sum, left) = (t.fresh(), t.fresh(), t.fresh());
    let room = t.number(most - 2 - start);
    writeln!(t.text, "  jump b2(v{first}, v{zero}, v{room})\nb2(v{i}: i64, v{sum}: i64, v{left}: i64):").unwrap();
    let place = |t: &mut Text, disp: i64| t.put(format!("addr v{base} + v{i} * {stride} + {disp}"));
    let at = place(&mut t, [0, 0, 4, 8][r.below(4)]);
    let mut got = field(r, &mut t, at, stride);
    if leaves {
        let k = t.number(251);
        let byte = t.number(255);
        let low = t.put(format!("and v{got}, v{byte}"));
        let on = t.put(format!("cmp.ult v{low}, v{k}"));
        let near = t.put(format!("cmp.ne v{left}, v{zero}"));
        let on = if never || r.below(2) == 0 { t.put(format!("and v{on}, v{near}")) } else { on };
        if r.below(2) == 0 || never {
            writeln!(t.text, "  br v{on}, b3, b9(v{sum})\nb3:").unwrap();
        } else {
            writeln!(t.text, "  br v{on}, b3, b8\nb3:").unwrap();
        }
    }
    let arms = r.below(2) == 0;
    if arms {
        let one = t.number(1);
        let odd = t.put(format!("and v{got}, v{one}"));
        let odd = t.put(format!("cmp.eq v{odd}, v{one}"));
        let had = t.fresh();
        writeln!(t.text, "  br v{odd}, b4, b5(v{got})\nb4:").unwrap();
        let more = if r.below(2) == 0 { place(&mut t, 4) } else { at };
        let more = field(r, &mut t, more, stride);
        let more = t.put(format!("mul v{more}, v{got}"));
        writeln!(t.text, "  jump b5(v{more})\nb5(v{had}: i64):").unwrap();
        got = had;
    }
    if r.below(3) == 0 {
        writeln!(t.text, "  store v{got}, v{at} + {} align 1", r.below(stride as usize)).unwrap();
    }
    if r.below(12) == 0 {
        got = t.put(format!("xor v{got}, v{i}"));
    }
    let three = t.number(3);
    let new = t.put(format!("mul v{sum}, v{three}"));
    let new = t.put(format!("add v{new}, v{got}"));
    let one = t.number(1);
    let next = t.put(format!("add v{i}, v{one}"));
    let fewer = t.put(format!("sub v{left}, v{one}"));
    let turned = r.below(3) == 0;
    let cc = match (unequal, turned) {
        (true, false) => "ne",
        (true, true) => "eq",
        (false, false) => "ult",
        (false, true) => "uge",
    };
    let more = if !turned && !unequal && r.below(3) == 0 { t.put(format!("cmp.ugt v{limit}, v{next}")) } else { t.put(format!("cmp.{cc} v{next}, v{limit}")) };
    let out = if r.below(10) == 0 { next } else { new };
    let (back, leave) = (format!("b2(v{next}, v{new}, v{fewer})"), format!("b9(v{out})"));
    writeln!(t.text, "  br v{more}, {}, {}", if turned { &leave } else { &back }, if turned { &back } else { &leave }).unwrap();
    let end = t.fresh();
    if t.text.contains(", b8\n") {
        let k = t.next;
        t.next += 1;
        writeln!(t.text, "b8:\n  v{k} = iconst.i64 77\n  jump b9(v{k})").unwrap();
    }
    t.text + &format!("b9(v{end}: i64):\n  ret v{end}\n}}\n")
}

#[test]
fn a_walk_through_records_visits_each_of_them() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(200);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = over_records(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 16 == 0 {
            valid(&m);
        }
        for round in 0..4 {
            let mut mem: Vec<u8> = (0..1024).map(|_| if r.below(24) == 0 { 255 } else { r.below(250) as u8 }).collect();
            if round == 0 {
                mem[..8].fill(0);
            }
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}

const WINDOWS: &str = "
func @f(v0: ptr, v1: i64) -> i32x4 noinline {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i32 0
  v4 = splat.i32x4 v3
  jump b1(v2, v4)
b1(v5: i64, v6: i32x4):
  v7 = addr v0 + v5 * 1 + 0
  v8 = load.i8x16 v7 + 0 align 1
  v9 = load.i8x16 v7 + 64 align 1
  v10 = shuffle v8, v9, xFIRST
  v11 = zext.i16x8 v10
  v12 = load.i16x8 v7 + 128 align 1
  v13 = shuffle v11, v12, xSECOND
  v14 = zext.i32x4 v13
  v15 = xor v6, v14
  v16 = iconst.i64 32
  v17 = add v5, v16
  v18 = cmp.ne v17, v1
  br v18, b1(v17, v15), b2
b2:
  ret v15
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 96
  v2 = call @f(v0, v1)
  v3 = bitcast.i64x2 v2
  v4 = extract v3, 0
  v5 = extract v3, 1
  store v5, v0 + 0 align 8
  ret v4
}
";

#[test]
fn a_window_over_two_rows_takes_from_both() {
    for first in [0, 4, 8, 9, 12, 16, 20] {
        for second in [0, 4, 8, 12] {
            let window = |from: usize, lanes: usize| (from..from + lanes).map(|k| format!("{k:02x}")).collect::<String>();
            let m = parse_module(&WINDOWS.replace("FIRST", &window(first, 8)).replace("SECOND", &window(second, 4))).unwrap();
            agree(m.clone(), m.find("main").unwrap(), (0..1024).map(|k| (k * 7 % 251) as u8).collect()).unwrap();
        }
    }
}

const FAR: &str = "
func @f(v0: ptr, v1: i64) -> i64 noinline {
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  jump b1(v2, v2)
b1(v4: i64, v5: i64):
  v6 = addr v0 + v4 * 8 + 0
  v7 = load.i64 v6 + -2147483640 align 8
  v8 = load.i64 v6 + -2147483648 align 8
  v9 = sub v7, v8
  v10 = xor v5, v9
  v11 = add v4, v3
  v12 = cmp.ne v11, v1
  br v12, b1(v11, v10), b2
b2:
  ret v10
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 5
  v2 = ptrtoint.i64 v0
  v3 = iconst.i64 2147483648
  v4 = add v2, v3
  v5 = inttoptr.ptr v4
  v6 = call @f(v5, v1)
  ret v6
}
";

#[test]
fn a_walk_reads_as_far_back_as_an_offset_goes() {
    let m = parse_module(FAR).unwrap();
    agree(m.clone(), m.find("main").unwrap(), (0..1024).map(|k| (k * 7 % 251) as u8).collect()).unwrap();
}
