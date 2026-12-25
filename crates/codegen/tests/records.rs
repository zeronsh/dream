#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const STRIDES: [i64; 9] = [16, 16, 24, 12, 32, 40, 48, 20, 64];
const BESIDE: [i64; 6] = [1, 2, 4, 8, 16, 24];
const FAR: [i64; 7] = [i64::MAX, -1, 1 << 58, (1 << 58) + 1, 1 << 60 | 2, 1 << 62, i64::MIN + 3];

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn fresh(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
    fn put(&mut self, op: String) -> usize {
        let v = self.fresh();
        writeln!(self.text, "  v{v} = {op}").unwrap();
        v
    }
    fn number(&mut self, k: i64) -> usize {
        self.put(format!("iconst.i64 {k}"))
    }
    fn line(&mut self, s: String) {
        writeln!(self.text, "{s}").unwrap();
    }
    fn read(&mut self, base: usize, index: usize, scale: i64, at: i64) -> usize {
        let p = self.put(format!("addr v{base} + v{index} * {scale} + {at}"));
        let x = self.put(format!("load.i32 v{p} + 0 align 1"));
        self.put(format!("zext.i64 v{x}"))
    }
}

fn pairs_of_records(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let stride = STRIDES[r.below(9)];
    let beside = BESIDE[r.below(6)];
    let scale = if beside == 24 && stride != 24 { 4 } else { beside };
    let most = 960 / stride.max(scale) - 2;
    let (zero, one) = (t.number(0), t.number(1));
    let room = t.number(most);
    let count = match r.below(4) {
        0 => t.number(1 + r.below(most as usize - 1) as i64),
        1 => {
            let x = t.put("load.i8 v0 + 0 align 1".into());
            let x = t.put(format!("zext.i64 v{x}"));
            t.put(format!("umin v{x}, v{room}"))
        }
        _ => {
            let x = t.put("load.i64 v0 + 0 align 8".into());
            t.put(format!("urem v{x}, v{room}"))
        }
    };
    let far = r.below(3) == 0;
    let end = if far {
        let huge = t.number(FAR[r.below(7)]);
        let x = t.put("load.i8 v0 + 3 align 1".into());
        let x = t.put(format!("zext.i64 v{x}"));
        let some = t.put(format!("cmp.ugt v{x}, v{room}"));
        t.put(format!("select v{some}, v{huge}, v{count}"))
    } else {
        count
    };
    let first_of = r.below(4);
    t.line(format!("  jump b1(v{zero}, v{zero})"));
    let (i, sum) = (t.fresh(), t.fresh());
    t.line(format!("b1(v{i}: i64, v{sum}: i64):"));
    let go = t.put(format!("cmp.ult v{i}, v{count}"));
    t.line(format!("  br v{go}, b2, b9\nb2:"));
    let limit = t.read(0, i, stride, 4);
    let after = t.put(format!("add v{i}, v{one}"));
    let from = match first_of {
        0 | 1 => after,
        2 => i,
        _ => t.number(r.below(3) as i64),
    };
    let down = r.below(4) == 0;
    let header = r.below(2) == 0;
    let (j, had) = (t.fresh(), t.fresh());
    if down {
        t.line(format!("  jump b3(v{i}, v{sum})\nb3(v{j}: i64, v{had}: i64):"));
        let some = t.put(match r.below(3) {
            0 => format!("cmp.ne v{j}, v{zero}"),
            1 => format!("cmp.sgt v{j}, v{zero}"),
            _ => format!("cmp.ugt v{j}, v{zero}"),
        });
        t.line(format!("  br v{some}, b4, b8(v{had})\nb4:"));
    } else if header {
        t.line(format!("  jump b3(v{from}, v{sum})\nb3(v{j}: i64, v{had}: i64):"));
        let some = t.put(match r.below(3) {
            0 => format!("cmp.ugt v{end}, v{j}"),
            _ => format!("cmp.ult v{j}, v{end}"),
        });
        t.line(format!("  br v{some}, b4, b8(v{had})\nb4:"));
    } else {
        let some = t.put(format!("cmp.ult v{from}, v{end}"));
        t.line(format!("  br v{some}, b3(v{from}, v{sum}), b8(v{sum})\nb3(v{j}: i64, v{had}: i64):\n  jump b4\nb4:"));
    }
    let back = if down { stride } else { 0 };
    let low = t.read(0, j, stride, -back);
    let mut got = t.put(format!("add v{had}, v{low}"));
    if far && !down || r.below(2) == 0 {
        let inside = t.put(format!("cmp.ult v{j}, v{room}"));
        t.line(format!("  br v{inside}, b5, b8(v{got})\nb5:"));
    }
    if r.below(2) == 0 {
        let checked = t.number(most + 1 + r.below(3) as i64);
        let fine = t.put(format!("cmp.ule v{j}, v{checked}"));
        t.line(format!("  check.bounds v{fine}"));
    }
    let next = if down {
        let less = t.number(-1);
        t.put(format!("add v{j}, v{less}"))
    } else {
        t.put(format!("add v{j}, v{one}"))
    };
    let own = t.fresh();
    let meets = t.put(format!("cmp.ult v{low}, v{limit}"));
    t.line(format!("  br v{meets}, b6, b7(v{got})\nb6:"));
    let x = t.read(0, j, scale, r.below(12) as i64);
    let y = t.read(0, if r.below(3) == 0 { next } else { j }, stride, 8);
    let x = t.put(format!("mul v{x}, v{y}"));
    got = t.put(format!("xor v{got}, v{x}"));
    if r.below(3) == 0 {
        let p = t.put(format!("addr v0 + v{j} * {stride} + 8"));
        t.line(format!("  store v{got}, v{p} + 0 align 1"));
    }
    if r.below(16) == 0 {
        got = t.put(format!("xor v{got}, v{j}"));
    }
    t.line(format!("  jump b7(v{got})\nb7(v{own}: i64):"));
    if header || down {
        t.line(format!("  jump b3(v{next}, v{own})"));
    } else {
        let more = t.put(match r.below(3) {
            0 => format!("cmp.ugt v{end}, v{next}"),
            _ => format!("cmp.ult v{next}, v{end}"),
        });
        t.line(format!("  br v{more}, b3(v{next}, v{own}), b8(v{own})"));
    }
    let left = t.fresh();
    t.line(format!("b8(v{left}: i64):\n  jump b1(v{after}, v{left})\nb9:\n  ret v{sum}\n}}"));
    t.text
}

#[test]
fn pairs_of_records_are_visited_as_often_as_before() {
    let from = std::env::var("DREAM_FUZZ_FROM").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let count: u64 = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    for seed in from..from + count {
        let r = &mut Rng::new(seed);
        let text = pairs_of_records(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 16 == 0 {
            valid(&m);
        }
        for _ in 0..3 {
            let mem: Vec<u8> = (0..1024).map(|_| if r.below(24) == 0 { 255 } else { r.below(250) as u8 }).collect();
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}
