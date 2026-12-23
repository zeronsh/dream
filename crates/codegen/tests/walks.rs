#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const STRIDES: [i64; 12] = [3, 5, 6, 7, 12, 12, 12, 20, 24, 24, 40, 48];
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
    let stride = STRIDES[r.below(12)];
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
