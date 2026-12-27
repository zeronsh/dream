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

fn over_rows(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let (zero, one, seven) = (t.number(0), t.number(1), t.number(7));
    let (rows, first) = (t.number(1 + r.below(5) as i64), t.number(r.below(3) as i64));
    let mut turns = t.number(1 + r.below(7) as i64);
    if r.below(3) == 0 {
        let x = t.put("load.i64 v0 + 24 align 8".into());
        turns = t.put(format!("and v{x}, v{seven}"));
    }
    let bases = [0, t.put("addr v0 + 64".into()), t.put(format!("addr v0 + v{turns} * 8 + 40"))];
    let mut wide = vec![];
    for _ in 0..3 {
        wide.push(t.number(1 + r.below(6) as i64));
    }
    let (y, sum) = (t.fresh(), t.fresh());
    writeln!(t.text, "  jump b1(v{zero}, v{zero})\nb1(v{y}: i64, v{sum}: i64):").unwrap();
    let mut starts = vec![y];
    for w in &wide {
        starts.push(t.put(format!("mul v{y}, v{w}")));
    }
    let x = t.put("load.i64 v0 + 16 align 8".into());
    starts.push(t.put(format!("and v{x}, v{seven}")));
    let record = t.put(format!("addr v0 + v{y} * {} + {}", [12, 20, 24, 40, 56][r.below(5)], 8 * r.below(20)));
    let (i, inner, out) = (t.fresh(), t.fresh(), t.fresh());
    if r.below(2) == 0 {
        let any = t.put(format!("cmp.ult v{first}, v{turns}"));
        writeln!(t.text, "  br v{any}, b2(v{first}, v{sum}), b5(v{sum})").unwrap();
    } else {
        writeln!(t.text, "  jump b2(v{first}, v{sum})").unwrap();
    }
    writeln!(t.text, "b2(v{i}: i64, v{inner}: i64):").unwrap();
    let mut sums: Vec<usize> = vec![];
    let mut got = inner;
    let places = 1 + r.below(5);
    let arm = if r.below(3) == 0 { r.below(places) } else { places };
    for k in 0..places {
        let had = got;
        if k == arm {
            let odd = t.put(format!("and v{got}, v{one}"));
            let odd = t.put(format!("cmp.eq v{odd}, v{one}"));
            writeln!(t.text, "  br v{odd}, b3, b4(v{got})\nb3:").unwrap();
        }
        let scale = 1 << r.below(4);
        let at = if r.below(4) == 0 {
            t.put(format!("addr v{record} + v{i} * {scale} + {}", r.below(3) * 8))
        } else {
            let index = if !sums.is_empty() && k != arm && r.below(3) == 0 {
                sums[r.below(sums.len())]
            } else {
                let start = starts[r.below(starts.len())];
                let sum = t.put(if r.below(2) == 0 { format!("add v{start}, v{i}") } else { format!("add v{i}, v{start}") });
                if k != arm {
                    sums.push(sum);
                }
                sum
            };
            let index = if r.below(3) == 0 { t.put(format!("add v{index}, v{one}")) } else { index };
            t.put(format!("addr v{} + v{index} * {scale} + {}", bases[r.below(3)], r.below(40)))
        };
        let (ty, size) = KINDS[r.below(4)];
        let mut x = t.put(format!("load.{ty} v{at} + {} align 1", r.below(20)));
        if size < 8 {
            x = t.put(format!("zext.i64 v{x}"));
        }
        let three = t.number(3);
        got = t.put(format!("mul v{got}, v{three}"));
        got = t.put(format!("add v{got}, v{x}"));
        if r.below(3) == 0 {
            writeln!(t.text, "  store v{got}, v{at} + {} align 1", r.below(20)).unwrap();
        }
        if k == arm {
            let joined = t.fresh();
            writeln!(t.text, "  jump b4(v{got})\nb4(v{joined}: i64):").unwrap();
            assert!(had != joined);
            got = joined;
        }
    }
    if !sums.is_empty() && r.below(5) == 0 {
        got = t.put(format!("xor v{got}, v{}", sums[r.below(sums.len())]));
    }
    let next = t.put(format!("add v{i}, v{one}"));
    let more = t.put(format!("cmp.ult v{next}, v{turns}"));
    writeln!(t.text, "  br v{more}, b2(v{next}, v{got}), b5(v{got})\nb5(v{out}: i64):").unwrap();
    let next = t.put(format!("add v{y}, v{one}"));
    let more = t.put(format!("cmp.ult v{next}, v{rows}"));
    writeln!(t.text, "  br v{more}, b1(v{next}, v{out}), b6\nb6:\n  ret v{out}\n}}").unwrap();
    t.text
}

fn runs_alike(make: fn(&mut Rng) -> String) {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(200);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = make(r);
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

#[test]
fn a_walk_through_records_visits_each_of_them() {
    runs_alike(over_records);
}

#[test]
fn places_in_rows_are_found_from_where_the_row_begins() {
    runs_alike(over_rows);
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

const TRIED_AGAIN: &str = "
func @asked(v0: i64) chain -> i64 fails i64 noinline {
b0:
  v1 = iconst.i64 9
  v2 = cmp.ult v0, v1
  br v2, b1, b2
b1:
  ret v0
b2:
  fail v0
}
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 2
  v2 = iconst.i64 5
  v3 = iconst.i64 0
  jump b1(v1)
b1(v4: i64):
  v5 = add v2, v4
  v6 = addr v0 + v5 * 8 + 0
  v7 = load.i64 v6 + 0 align 8
  v8 = iconst.i64 15
  v9 = and v7, v8
  v10 = cmp.eq v9, v3
  br v10, b3(v5), b2
b2:
  invoke @asked(v9) ok b1 err b3
b3(v11: i64):
  ret v11
}
";

#[test]
fn a_loop_that_a_call_goes_on_with_keeps_its_places() {
    let m = parse_module(TRIED_AGAIN).unwrap_or_else(|e| panic!("{e}"));
    dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("{e}"));
    for seed in 0..50 {
        let r = &mut Rng::new(seed);
        agree(m.clone(), m.find("main").unwrap(), (0..1024).map(|k| if k % 8 == 0 && k >= 40 && r.below(9) > 0 { (k / 8 - 4 + r.below(2)) as u8 } else { 0 }).collect()).unwrap();
    }
}
