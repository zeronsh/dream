use crate::fuzz::Case;
use crate::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const BYTES: usize = 1024;
const FLOATS: usize = 0;
const NUMBERS: usize = 256;
const LIMITS: usize = 384;
const OUT: usize = 512;
const PLACES: usize = 16;
const INTS: [(&str, u32); 4] = [("i8", 8), ("i16", 16), ("i32", 32), ("i64", 64)];

struct Text {
    r: Rng,
    s: String,
    next: u32,
    block: u32,
    sum: String,
    turn: Option<String>,
    guards: Vec<(String, String, String, &'static str, u32)>,
}

impl Text {
    fn def(&mut self, op: &str) -> String {
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "  {v} = {op}");
        v
    }
    fn line(&mut self, text: &str) {
        _ = writeln!(self.s, "  {text}");
    }
    fn blocks<const N: usize>(&mut self) -> [u32; N] {
        let first = self.block + 1;
        self.block += N as u32;
        std::array::from_fn(|k| first + k as u32)
    }
    fn add(&mut self, v: &str, ty: &str) {
        let v = if ty == "i64" { v.to_string() } else { self.def(&format!("zext.i64 {v}")) };
        let op = self.r.pick(&["add", "xor", "sub"]);
        let sum = self.sum.clone();
        self.sum = self.def(&format!("{op} {sum}, {v}"));
    }
    fn place(&mut self, from: usize) -> (String, usize) {
        let k = from + 8 * self.r.below(PLACES - 4);
        match self.turn.clone().filter(|_| self.r.chance(50)) {
            Some(turn) => (self.def(&format!("addr v0 + {turn} * 8")), k),
            None => ("v0".into(), k),
        }
    }
    fn number(&mut self, from: usize, ty: &str, bits: u32) -> String {
        let (p, k) = self.place(from);
        self.def(&format!("load.{ty} {p} + {k} align {}", bits / 8))
    }
    fn floats(&mut self) {
        let (from, to, bytes, lanes) = self.r.pick(&[("f32x4", "i32x4", 16, 4), ("f32x8", "i32x8", 32, 8), ("f32x8", "i32x8", 32, 8), ("f64x2", "i64x2", 16, 2), ("f64x4", "i64x4", 32, 4), ("f32", "i32", 4, 1), ("f64", "i64", 8, 1)]);
        let count = self.r.range(1, 5);
        let mut whole = vec![];
        for _ in 0..count {
            let at = FLOATS + 8 * self.r.below((NUMBERS - FLOATS - bytes) / 8);
            let v = self.def(&format!("load.{from} v0 + {at} align 4"));
            let op = if self.r.chance(80) { "fptosi" } else { "fptoui" };
            whole.push(self.def(&format!("{op}.{to} {v}")));
            if self.r.chance(15) {
                self.store();
            }
        }
        for v in whole {
            if lanes > 1 && self.r.chance(70) {
                let at = OUT + 8 * self.r.below(((BYTES - OUT) - bytes) / 8);
                self.line(&format!("store {v}, v0 + {at} align 4"));
            } else if lanes > 1 {
                let lane = self.r.below(lanes);
                let one = self.def(&format!("extract {v}, {lane}"));
                self.add(&one, if to.starts_with("i64") { "i64" } else { "i32" });
            } else {
                self.add(&v, to);
            }
        }
    }
    fn store(&mut self) {
        let at = OUT + 8 * self.r.below((BYTES - OUT) / 8);
        let sum = self.sum.clone();
        self.line(&format!("store {sum}, v0 + {at} align 8"));
    }
    fn holds(&mut self, wanted: &str, code: &str) -> Option<u32> {
        match self.r.below(10) {
            0..6 => {
                self.line(&format!("check.{code} {wanted}"));
                None
            }
            6 | 7 => {
                let [ends, goes] = self.blocks();
                let last = if self.r.chance(50) { format!("trap.{code}") } else { format!("ret {}", self.sum) };
                let hint = self.r.pick(&["", " likely"]);
                _ = writeln!(self.s, "  br {wanted}, b{goes}, b{ends}{hint}\nb{ends}:\n  {last}\nb{goes}:");
                None
            }
            _ => {
                let [goes, on] = self.blocks();
                let (sum, out) = (self.sum.clone(), on);
                _ = writeln!(self.s, "  br {wanted}, b{goes}, b{out}({sum})\nb{goes}:");
                Some(on)
            }
        }
    }
    fn meets(&mut self, on: Option<u32>) {
        let Some(on) = on else { return };
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "  jump b{on}({})\nb{on}({v}: i64):", self.sum);
        self.sum = v;
    }
    fn between(&mut self) {
        match self.r.below(6) {
            0 => self.store(),
            1 | 2 => self.floats(),
            3 => {
                let v = self.number(NUMBERS, "i64", 64);
                self.add(&v, "i64");
            }
            _ => {}
        }
    }
    fn division(&mut self) {
        let (ty, bits) = self.r.pick(&INTS);
        let signed = self.r.chance(50);
        let (x, y) = (self.number(NUMBERS, ty, bits), self.number(LIMITS, ty, bits));
        let zero = self.def(&format!("iconst.{ty} 0"));
        if self.r.chance(30) {
            self.between();
        }
        let sound = self.def(&format!("cmp.ne {y}, {zero}"));
        let on = self.holds(&sound, "divzero");
        if signed {
            let (least, less) = (self.def(&format!("iconst.{ty} {}", i64::MIN >> (64 - bits))), self.def(&format!("iconst.{ty} -1")));
            let (a, b) = (self.def(&format!("cmp.ne {x}, {least}")), self.def(&format!("cmp.ne {y}, {less}")));
            let sound = self.def(&format!("or {a}, {b}"));
            self.line(&format!("check.overflow {sound}"));
        }
        if self.r.chance(30) {
            self.between();
        }
        let op = match signed {
            true => self.r.pick(&["sdiv", "srem"]),
            false => self.r.pick(&["udiv", "urem"]),
        };
        let v = self.def(&format!("{op} {x}, {y}"));
        self.add(&v, ty);
        if on.is_none() {
            let op = if signed { "sdiv" } else { "udiv" };
            self.guards.push((op.into(), x, y, ty, bits));
        }
        self.meets(on);
    }
    fn element(&mut self) {
        let (index, most) = (self.number(LIMITS, "i64", 64), self.r.pick(&[8i64, 16]));
        let most = self.def(&format!("iconst.i64 {most}"));
        if self.r.chance(30) {
            self.between();
        }
        let sound = self.def(&format!("cmp.ult {index}, {most}"));
        let on = self.holds(&sound, "bounds");
        if self.r.chance(30) {
            self.between();
        }
        let (ty, bits) = self.r.pick(&INTS);
        let from = self.r.pick(&[NUMBERS, OUT]);
        let at = self.def(&format!("addr v0 + {index} * 8 + {from}"));
        let v = self.def(&format!("load.{ty} {at} + 0 align {}", bits / 8));
        self.add(&v, ty);
        if self.r.chance(30) {
            let to = self.def(&format!("addr v0 + {index} * 8 + {OUT}"));
            let sum = self.sum.clone();
            self.line(&format!("store {sum}, {to} + 0 align 8"));
        }
        self.meets(on);
    }
    fn shift(&mut self) {
        let (ty, bits) = self.r.pick(&INTS[2..]);
        let (x, by) = (self.number(NUMBERS, ty, bits), self.number(LIMITS, ty, bits));
        let most = self.def(&format!("iconst.{ty} {bits}"));
        let sound = self.def(&format!("cmp.ult {by}, {most}"));
        let on = self.holds(&sound, "overflow");
        let op = self.r.pick(&["shl", "lshr", "ashr"]);
        let v = self.def(&format!("{op} {x}, {by}"));
        self.add(&v, ty);
        self.meets(on);
    }
    fn total(&mut self) {
        let (ty, bits) = self.r.pick(&INTS[2..]);
        let (x, y) = (self.number(NUMBERS, ty, bits), self.number(LIMITS, ty, bits));
        let op = self.r.pick(&["ck.sadd", "ck.uadd", "ck.ssub", "ck.smul"]);
        let v = self.def(&format!("{op} {x}, {y}"));
        self.add(&v, ty);
    }
    fn either(&mut self) {
        let word = self.number(LIMITS, "i64", 64);
        let (one, zero) = (self.def("iconst.i64 1"), self.def("iconst.i64 0"));
        let row = self.def(&format!("lshr {word}, {one}"));
        let kind = if self.r.chance(80) { word } else { self.number(NUMBERS, "i64", 64) };
        let bit = self.def(&format!("and {kind}, {one}"));
        let first = self.def(&format!("cmp.eq {bit}, {zero}"));
        let bases: [String; 4] = std::array::from_fn(|k| self.def(&format!("addr v0 + {}", [NUMBERS, NUMBERS + 64, OUT, OUT + 128][k])));
        let (ty, bits) = self.r.pick(&INTS);
        let (checked, two, stores, both) = (self.r.chance(80), self.r.chance(50), self.r.chance(20), self.r.chance(30));
        let [yes, no, on] = self.blocks();
        let hint = self.r.pick(&["", "", "", " likely"]);
        self.line(&format!("br {first}, b{yes}, b{no}{hint}"));
        let sum = self.sum.clone();
        for (arm, block) in [yes, no].into_iter().enumerate() {
            _ = writeln!(self.s, "b{block}:");
            let most = self.r.pick(&[4, 8, 8, 16]);
            let most = self.def(&format!("iconst.i64 {most}"));
            let row = if both && self.r.chance(50) { bit.clone() } else { row.clone() };
            let sound = self.def(&format!("cmp.ult {row}, {most}"));
            if checked {
                self.line(&format!("check.bounds {sound}"));
            }
            let row = if checked { row } else { bit.clone() };
            let at = self.def(&format!("addr {} + {row} * 8", bases[arm]));
            let align = if self.r.chance(80) { bits / 8 } else { 1 };
            let mut v = self.def(&format!("load.{ty} {at} + 0 align {align}"));
            if two {
                let at = self.def(&format!("addr {} + {row} * 8", bases[3 - arm]));
                let other = self.def(&format!("load.{ty} {at} + 0 align {align}"));
                v = self.def(&format!("sub {v}, {other}"));
            }
            if stores {
                let at = self.def(&format!("addr {} + {row} * 8", bases[2 + arm]));
                self.line(&format!("store {sum}, {at} + 0 align 8"));
            }
            self.line(&format!("jump b{on}({v})"));
        }
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "b{on}({v}: {ty}):");
        self.add(&v, ty);
    }
    fn again(&mut self) {
        if self.guards.is_empty() {
            return;
        }
        let k = self.r.below(self.guards.len());
        let (op, x, y, ty, _) = self.guards[k].clone();
        let v = self.def(&format!("{op} {x}, {y}"));
        self.add(&v, ty);
    }
    fn steps(&mut self) {
        for _ in 0..self.r.range(3, 12) {
            match self.r.weighted(&[30, 10, 30, 14, 6, 6, 12, 8]) {
                0 => self.floats(),
                1 => self.store(),
                2 => self.division(),
                3 => self.element(),
                4 => self.shift(),
                5 => self.total(),
                6 => self.either(),
                _ => self.again(),
            }
        }
    }
}

fn memory(r: &mut Rng) -> Vec<u8> {
    let mut mem = vec![0; BYTES];
    let double = r.chance(30);
    for at in (FLOATS..NUMBERS).step_by(if double { 8 } else { 4 }) {
        let v = if r.chance(4) { r.pick(&[f64::NAN, 2147483648.0, -1e20, f64::INFINITY]) } else { r.below(4000) as f64 / 8.0 - 200.0 };
        match double {
            true => mem[at..at + 8].copy_from_slice(&v.to_le_bytes()),
            false => mem[at..at + 4].copy_from_slice(&(v as f32).to_le_bytes()),
        }
    }
    let rare = r.pick(&[0, 3, 10, 40]);
    for k in 0..PLACES {
        let x = if r.chance(12) { r.pick(&[i64::MIN, i32::MIN as i64, i16::MIN as i64, -128]) } else { r.next() as i64 >> r.below(60) };
        mem[NUMBERS + 8 * k..][..8].copy_from_slice(&x.to_le_bytes());
        let y = if r.chance(rare) { r.pick(&[0, 0, 0, -1, 1 << 40, 256, 77, i64::MIN]) } else { 1 + r.below(7) as i64 };
        mem[LIMITS + 8 * k..][..8].copy_from_slice(&y.to_le_bytes());
    }
    mem
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6775_6172);
    let mem = memory(&mut r);
    let mut t = Text { r, s: format!("func @main(v0: ptr nonnull deref {BYTES} align 32) -> i64 noinline export {{\nb0:\n"), next: 1, block: 0, sum: String::new(), turn: None, guards: vec![] };
    t.sum = t.def("iconst.i64 1");
    if t.r.chance(40) {
        t.steps();
    }
    if t.r.chance(50) {
        let turns = t.r.range(1, 5);
        let [head] = t.blocks();
        let (zero, one, end) = (t.def("iconst.i64 0"), t.def("iconst.i64 1"), t.def(&format!("iconst.i64 {turns}")));
        let (turn, sum) = (format!("v{}", t.next), format!("v{}", t.next + 1));
        t.next += 2;
        _ = writeln!(t.s, "  jump b{head}({zero}, {})\nb{head}({turn}: i64, {sum}: i64):", t.sum);
        (t.sum, t.turn) = (sum, Some(turn.clone()));
        t.steps();
        t.turn = None;
        let next = t.def(&format!("add {turn}, {one}"));
        let more = t.def(&format!("cmp.ult {next}, {end}"));
        let [out] = t.blocks();
        _ = writeln!(t.s, "  br {more}, b{head}({next}, {}), b{out}\nb{out}:", t.sum);
    }
    t.steps();
    _ = writeln!(t.s, "  ret {}\n}}", t.sum);
    let module = parse_module(&t.s).unwrap_or_else(|e| panic!("{e}\n{}", t.s));
    let entry = module.find("main").unwrap();
    Case { module, entry, mem }
}
