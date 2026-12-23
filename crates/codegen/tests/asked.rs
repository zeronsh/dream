#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, compile_all, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_obj::Target;
use std::fmt::Write;

const TREE: &str = "
func @main(v0: ptr) -> i64 export {
b0:
  v1 = iconst.i64 -1
  v2 = iconst.i64 0
  v3 = load.i64 v0 + 0 align 8
  v4 = addr v0 + 64
  jump b1(v2, v2)
b1(v5: i64, v6: i64):
  v7 = addr v4 + v5*8
  v8 = load.i64 v7 + 0 align 8
  v9 = cmp.eq v3, v8
  br v9, b4(v5), b2
b2:
  v10 = addr v7 + 8
  v11 = addr v7 + 16
  v12 = cmp.ult v3, v8
  v13 = select v12, v10, v11
  v14 = load.i64 v13 + 0 align 8
  v15 = cmp.ne v14, v1
  br v15, b1(v14, v8), b3
b3:
  jump b4(v1)
b4(v16: i64):
  ret v16
}
";

#[test]
fn a_node_of_a_tree_is_compared_once() {
    let m = parse_module(TREE).unwrap();
    valid(&m);
    let mut full = vec![0u8; 1024];
    for (k, x) in [40u64, 3, 6, 20, u64::MAX, u64::MAX, 60, u64::MAX, u64::MAX].into_iter().enumerate() {
        full[64 + 8 * k..72 + 8 * k].copy_from_slice(&x.to_le_bytes());
    }
    for key in [0u64, 20, 30, 40, 50, 60, 70, u64::MAX] {
        full[..8].copy_from_slice(&key.to_le_bytes());
        agree(m.clone(), m.find("main").unwrap(), full.clone()).unwrap();
    }
    let code = compile_all(&m, Target::host().baseline(), 0)[0].clone().unwrap();
    let compares = match Target::host().arch {
        dream_obj::Arch::A64 => code.bytes.chunks(4).filter(|w| w[3] == 0xeb && w[0] & 0x1f == 0x1f).count(),
        _ => code.bytes.windows(3).filter(|w| w[0] & 0xf8 == 0x48 && matches!(w[1], 0x39 | 0x3b) && w[2] >= 0xc0).count(),
    };
    assert_eq!(compares, 1, "{:02x?}", code.bytes);
}

const KINDS: [(&str, i64); 6] = [("i8", 1), ("i16", 2), ("i32", 4), ("i64", 8), ("f32", 4), ("f64", 8)];
const WHOLE: [&str; 10] = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"];
const BROKEN: [&str; 6] = ["oeq", "une", "olt", "ole", "ogt", "oge"];

struct Text {
    text: String,
    next: usize,
    block: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn between(&mut self, r: &mut Rng, sum: usize) -> usize {
        match r.below(10) {
            0 => {
                let k = self.put(format!("iconst.i64 {}", [1, 8, 128, -128, 4096, 1i64 << 40][r.below(6)]));
                self.put(format!("add v{sum}, v{k}"))
            }
            1 => self.put("iconst.i64 0".into()),
            2 => {
                let x = self.put(format!("load.i64 v0 + {} align 8", 8 * r.below(64)));
                self.put(format!("add v{sum}, v{x}"))
            }
            3 => {
                let x = self.put(format!("load.i64 v0 + {} align 8", 8 * r.below(64)));
                self.put(format!("xor v{sum}, v{x}"))
            }
            4 => {
                writeln!(self.text, "  store v{sum}, v0 + {} align 8", 512 + 8 * r.below(32)).unwrap();
                sum
            }
            5 => {
                let k = self.put(format!("iconst.i64 {}", 1 + r.below(9)));
                self.put(format!("mul v{sum}, v{k}"))
            }
            6 => {
                let x = self.put(format!("load.i32 v0 + {} align 4", 4 * r.below(64)));
                let x = self.put(format!("zext.i64 v{x}"));
                let sum = self.put(format!("add v{x}, v{sum}"));
                let k = self.put("iconst.i64 24".into());
                self.put(format!("add v{sum}, v{k}"))
            }
            _ => sum,
        }
    }
}

struct Pair {
    a: usize,
    b: usize,
    kind: usize,
}

fn asks(r: &mut Rng, t: &mut Text, p: &Pair) -> usize {
    let (a, b) = if r.below(8) == 0 { (p.b, p.a) } else { (p.a, p.b) };
    t.put(if p.kind < 4 { format!("cmp.{} v{a}, v{b}", WHOLE[r.below(10)]) } else { format!("fcmp.{} v{a}, v{b}", BROKEN[r.below(6)]) })
}

fn asked(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1, block: 0 };
    let mut sum = t.put("load.i64 v0 + 0 align 8".into());
    let mut pairs: Vec<Pair> = vec![];
    for n in 0..4 + r.below(8) {
        if pairs.is_empty() || r.below(4) == 0 {
            let kind = [0, 1, 2, 2, 3, 3, 3, 4, 5][r.below(9)];
            let (ty, size) = KINDS[kind];
            let a = t.put(format!("load.{ty} v0 + {} align {size}", 16 * n));
            let b = if kind < 4 && r.below(3) == 0 { t.put(format!("iconst.{ty} {}", [0, 1, -1, 5][r.below(4)])) } else { t.put(format!("load.{ty} v0 + {} align {size}", 16 * n + 8)) };
            pairs.push(Pair { a, b, kind });
        }
        let last = pairs.len() - 1;
        let p = &pairs[if r.below(6) == 0 { r.below(pairs.len()) } else { last }];
        for _ in 0..r.below(3) {
            sum = t.between(r, sum);
        }
        let v = asks(r, &mut t, p);
        match r.below(6) {
            0 => {
                let other = t.between(r, sum);
                sum = t.put(format!("select v{v}, v{sum}, v{other}"));
            }
            1 => {
                let x = t.put(format!("zext.i64 v{v}"));
                sum = t.put(format!("add v{sum}, v{x}"));
            }
            2 => {
                let (a, b) = (t.block + 1, t.block + 2);
                let param = t.next;
                t.next += 1;
                writeln!(t.text, "  br v{v}, b{a}, b{b}(v{sum})\nb{a}:").unwrap();
                let v = asks(r, &mut t, p);
                let other = t.between(r, sum);
                let more = t.put(format!("select v{v}, v{other}, v{sum}"));
                writeln!(t.text, "  jump b{b}(v{more})\nb{b}(v{param}: i64):").unwrap();
                (t.block, sum) = (b, param);
            }
            _ => {
                t.block += 1;
                let on = t.block;
                let (then, els) = (format!("b{on}"), format!("b99(v{sum})"));
                let (then, els) = if r.below(2) == 0 { (then, els) } else { (els, then) };
                writeln!(t.text, "  br v{v}, {then}, {els}\nb{on}:").unwrap();
            }
        }
    }
    let end = t.next;
    t.text + &format!("  jump b99(v{sum})\nb99(v{end}: i64):\n  ret v{end}\n}}\n")
}

#[test]
fn what_was_asked_is_still_known() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let text = asked(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 8 == 0 {
            valid(&m);
        }
        for _ in 0..3 {
            let mut mem = vec![0u8; 1024];
            for cell in mem[..512].chunks_mut(8) {
                cell.copy_from_slice(&[0u64, 1, 1, 5, u64::MAX, 1 << 63, 128, 1 << 32, 1 << 31, 0x7ff8_0000_7fc0_0000, 0x3ff0_0000_3f80_0000][r.below(11)].to_le_bytes());
            }
            for k in 0..32 {
                if r.below(3) == 0 {
                    mem.copy_within(16 * k..16 * k + 8, 16 * k + 8);
                }
            }
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}
