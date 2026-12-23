#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, compile_all, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_obj::Target;
use std::fmt::Write;

const ANY: [&str; 10] = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"];
const TYPES: [&str; 4] = ["i8", "i16", "i32", "i64"];

struct Text {
    text: String,
    next: usize,
    ty: &'static str,
    pairs: Vec<(usize, usize)>,
    signed: bool,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn asks(&mut self, r: &mut Rng) -> usize {
        let (a, b) = self.pairs[if r.below(20) == 0 { r.below(self.pairs.len()) } else { 0 }];
        let (a, b) = if r.below(3) == 0 { (b, a) } else { (a, b) };
        let k = match r.below(6) + if self.signed { 4 } else { 0 } {
            k if self.signed && k < 6 => k - 4,
            _ if r.below(30) == 0 => r.below(10),
            k => k,
        };
        self.put(format!("cmp.{} v{a}, v{b}", ANY[k]))
    }
    fn tree(&mut self, r: &mut Rng, depth: usize) -> usize {
        let ty = self.ty;
        match if depth == 0 { 0 } else { r.below(7) } {
            0 | 1 => self.put(format!("iconst.{ty} {}", [0, 1, -1, 2, 0, 1][r.below(6)])),
            2 | 3 => {
                let c = self.asks(r);
                self.put(format!("{}.{ty} v{c}", ["zext", "sext"][r.below(2)]))
            }
            4 => {
                let (a, b) = (self.tree(r, depth - 1), self.tree(r, depth - 1));
                self.put(format!("{} v{a}, v{b}", ["add", "sub"][r.below(2)]))
            }
            _ => self.choice(r, depth),
        }
    }
    fn choice(&mut self, r: &mut Rng, depth: usize) -> usize {
        let c = self.asks(r);
        let (a, b) = (self.tree(r, depth - 1), self.tree(r, depth - 1));
        self.put(format!("select v{c}, v{a}, v{b}"))
    }
}

fn program(r: &mut Rng) -> (String, usize) {
    let of = TYPES[r.below(4)];
    let size = [1, 2, 4, 8][TYPES.iter().position(|t| *t == of).unwrap()];
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1, ty: "i64", pairs: vec![], signed: r.below(2) == 0 };
    for k in 0..2 {
        let a = t.put(format!("load.{of} v0 + {} align {size}", 16 * k));
        let b = t.put(format!("load.{of} v0 + {} align {size}", 16 * k + 8));
        t.pairs.push((a, b));
    }
    let mut sum = t.put("iconst.i64 0".into());
    for _ in 0..12 {
        t.ty = TYPES[r.below(4)];
        let mut v = t.choice(r, 3);
        if t.ty != "i64" {
            v = t.put(format!("{}.i64 v{v}", ["zext", "sext"][r.below(2)]));
        }
        let k = t.put("iconst.i64 37".into());
        let more = t.put(format!("mul v{sum}, v{k}"));
        sum = t.put(format!("add v{more}, v{v}"));
    }
    (t.text + &format!("  ret v{sum}\n}}\n"), size)
}

#[test]
fn trees_of_comparisons_know_less_equal_and_more() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    for seed in 0..count {
        let r = &mut Rng::new(seed);
        let (text, size) = program(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 8 == 0 {
            valid(&m);
        }
        let top = 1u64 << (8 * size - 1);
        for (a, b) in [(1, 1), (1, 2), (2, 1), (top, 1), (1, top), (top - 1, top), (u64::MAX, 0), (0, u64::MAX), (top, top)] {
            let mem: Vec<u8> = [a, b, b, a, r.next(), r.next()].iter().flat_map(|x: &u64| x.to_le_bytes()).collect();
            agree(m.clone(), m.find("main").unwrap(), mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}

const ORDERS: [&str; 3] = [
    "  v3 = cmp.ult v1, v2\n  v4 = cmp.eq v2, v1\n  v5 = sext.i64 v4\n  v6 = iconst.i64 2\n  v7 = add v5, v6\n  v8 = iconst.i64 0\n  v9 = select v3, v8, v7\n",
    "  v3 = cmp.slt v1, v2\n  v4 = cmp.eq v1, v2\n  v5 = iconst.i64 -1\n  v6 = iconst.i64 1\n  v7 = select v3, v5, v6\n  v8 = iconst.i64 0\n  v9 = select v4, v8, v7\n",
    "  v3 = cmp.ugt v1, v2\n  v4 = cmp.ult v1, v2\n  v5 = iconst.i64 -1\n  v6 = iconst.i64 1\n  v7 = iconst.i64 0\n  v8 = select v4, v6, v7\n  v9 = select v3, v5, v8\n",
];

#[test]
fn an_order_is_one_comparison() {
    for text in ORDERS {
        let m = parse_module(&format!("func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = load.i64 v0 + 0 align 8\n  v2 = load.i64 v0 + 8 align 8\n{text}  ret v9\n}}\n")).unwrap();
        valid(&m);
        for (a, b) in [(1u64, 1u64), (1, 2), (2, 1), (u64::MAX, 3), (3, u64::MAX)] {
            agree(m.clone(), m.find("main").unwrap(), [a, b].iter().flat_map(|x| x.to_le_bytes()).collect()).unwrap();
        }
        let code = compile_all(&m, Target::host().baseline(), 0)[0].clone().unwrap();
        let most = if Target::host().arch == dream_obj::Arch::A64 { 24 } else { 28 };
        assert!(code.bytes.len() <= most, "{} bytes for\n{text}{:02x?}", code.bytes.len(), code.bytes);
    }
}
