use super::elements_fill_words;
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::FuncId;
use dream_ir::parse::parse_module;

const FLOATS: usize = 6;
const WRITTEN: usize = 10;
const ODD: [u32; 20] = [
    0, 0x80000000, 0x3f800000, 0xbf000000, 0x42480000, 0xc0a00000, 0x42c7ffff, 0x42c80000, 0xc2c80000, 0x4effffff, 0x4f000000, 0x4f32d05e, 0x4f7fffff, 0x4f800000, 0xcf000000, 0xcf32d05e, 0x7f800000, 0xff800000,
    0x7fc00000, 0x7e967699,
];
const LIMITS: [u32; 10] = [0, 0xbf800000, 0x3f800000, 0x42c80000, 0xc2c80000, 0x4effffff, 0x4f000000, 0xcf000000, 0x4f800000, 0x43800000];
const NEAR: [u32; 6] = [0, 0xbf800000, 0xc2c80000, 0x3f800000, 0x42c80000, 0x4effffff];

#[derive(Clone, Default)]
struct Known {
    floats: Vec<String>,
    words: Vec<String>,
    conds: Vec<String>,
    casts: Vec<(String, String)>,
}

struct Text {
    r: Rng,
    lines: Vec<String>,
    next: u32,
    blocks: u32,
    known: Known,
}

impl Text {
    fn line(&mut self, text: String) -> String {
        self.next += 1;
        self.lines.push(format!("  v{} = {text}", self.next));
        format!("v{}", self.next)
    }
    fn one(&mut self, of: fn(&Known) -> &Vec<String>) -> String {
        let all = of(&self.known);
        let from = if self.r.chance(60) { all.len().saturating_sub(4) } else { 0 };
        let at = self.r.range(from, all.len());
        all[at.min(all.len() - 1)].clone()
    }
    fn float(&mut self) -> String {
        self.one(|k| &k.floats)
    }
    fn word(&mut self) -> String {
        self.one(|k| &k.words)
    }
    fn cond(&mut self) -> String {
        self.one(|k| &k.conds)
    }
    fn limit(&mut self) -> String {
        let bits = self.r.pick(&LIMITS);
        self.line(format!("fconst.f32 {bits:#x}"))
    }
    fn compared(&mut self, x: &str) -> String {
        let cc = self.r.pick(&["olt", "ole", "ogt", "oge", "olt", "oge", "une", "oeq"]);
        let y = if self.r.chance(75) { self.limit() } else { self.float() };
        let (x, y) = if cc == "une" && self.r.chance(70) { (x, x.to_string()) } else { (x, y) };
        if self.r.chance(50) { self.line(format!("fcmp.{cc} {x}, {y}")) } else { self.line(format!("fcmp.{cc} {y}, {x}")) }
    }
    fn between(&mut self, x: &str) -> String {
        let (low, high) = if self.r.chance(80) {
            let (low, high) = (self.r.pick(&NEAR[..3]), self.r.pick(&NEAR[3..]));
            (self.line(format!("fconst.f32 {low:#x}")), self.line(format!("fconst.f32 {high:#x}")))
        } else {
            (self.limit(), self.limit())
        };
        let (a, b) = (self.line(format!("fcmp.ole {low}, {x}")), self.line(format!("fcmp.olt {x}, {high}")));
        let both = self.line(format!("and {a}, {b}"));
        if self.r.chance(30) {
            let c = self.cond();
            let op = self.r.pick(&["and", "and", "or"]);
            return self.line(format!("{op} {both}, {c}"));
        }
        both
    }
    fn cast(&mut self, x: &str) -> String {
        let op = self.r.pick(&["fptosi", "fptosi", "fptoui"]);
        let n = self.line(format!("{op}.i32 {x}"));
        self.known.casts.push((n.clone(), x.into()));
        n
    }
    fn given(&mut self) -> String {
        match self.known.casts.last() {
            Some((n, _)) if self.r.chance(60) => n.clone(),
            _ => self.word(),
        }
    }
    fn mixed(&mut self, x: &str) -> String {
        let (y, op) = (self.word(), self.r.pick(&["add", "xor", "and", "or", "mul", "sub", "smin", "umax"]));
        self.line(format!("{op} {x}, {y}"))
    }
    fn step(&mut self) {
        match self.r.below(12) {
            0..=2 => {
                let again = !self.known.casts.is_empty() && self.r.chance(50);
                let (mut n, x) = if again {
                    let casts = self.known.casts.clone();
                    casts[self.r.below(casts.len())].clone()
                } else {
                    let x = self.float();
                    (self.cast(&x), x)
                };
                let cond = self.between(&x);
                if self.r.chance(60) {
                    n = self.mixed(&n);
                }
                if self.r.chance(25) {
                    self.known.words.push(n.clone());
                }
                let other = self.word();
                let made = if self.r.chance(70) { self.line(format!("select {cond}, {n}, {other}")) } else { self.line(format!("select {cond}, {other}, {n}")) };
                self.known.conds.push(cond);
                self.known.words.push(made);
            }
            3 => {
                let x = self.float();
                let n = self.cast(&x);
                self.known.words.push(n);
            }
            4 => {
                let x = self.word();
                let n = self.mixed(&x);
                self.known.words.push(n);
            }
            5 => {
                let (c, x, y) = (self.cond(), self.word(), self.word());
                let n = self.line(format!("select {c}, {x}, {y}"));
                self.known.words.push(n);
            }
            6 | 7 => {
                let x = self.float();
                let c = self.compared(&x);
                self.known.conds.push(c);
            }
            8 => {
                let (a, b, cc) = (self.word(), self.word(), self.r.pick(&["slt", "sge", "ult", "ne"]));
                let c = self.line(format!("cmp.{cc} {a}, {b}"));
                self.known.conds.push(c);
            }
            9 => {
                let (a, b, op) = (self.cond(), self.cond(), self.r.pick(&["and", "or", "and", "not"]));
                let c = if op == "not" { self.line(format!("not {a}")) } else { self.line(format!("{op} {a}, {b}")) };
                self.known.conds.push(c);
            }
            10 => {
                let x = self.word();
                let k = self.r.pick(&[63, 255, -1]);
                let k = self.line(format!("iconst.i32 {k}"));
                let small = self.line(format!("and {x}, {k}"));
                let y = self.line(format!("sitofp.f32 {small}"));
                self.known.floats.push(y);
            }
            _ => {
                let x = self.float();
                let y = match self.r.below(5) {
                    0 => self.line(format!("ffloor {x}")),
                    1 => self.line(format!("fneg {x}")),
                    2 => self.line(format!("fabs {x}")),
                    3 => {
                        let two = self.line("fconst.f32 0x40000000".into());
                        self.line(format!("fmul {x}, {two}"))
                    }
                    _ => {
                        let (c, y) = (self.cond(), self.float());
                        self.line(format!("select {c}, {x}, {y}"))
                    }
                };
                self.known.floats.push(y);
            }
        }
    }
    fn steps(&mut self, most: usize) {
        for _ in 0..self.r.range(2, most) {
            self.step();
        }
    }
    fn ways(&mut self) {
        let (cond, before) = (self.cond(), self.known.clone());
        let [yes, no, after] = [1, 2, 3].map(|k| self.blocks + k);
        self.blocks += 3;
        self.lines.push(format!("  br {cond}, b{yes}, b{no}"));
        for b in [yes, no] {
            self.known = before.clone();
            self.lines.push(format!("b{b}:"));
            self.steps(5);
            if self.r.chance(75) {
                let x = self.word();
                let at = 104 + self.r.below(6) * 4;
                self.lines.push(format!("  store {x}, v0 + {at} align 4"));
            }
            let given = self.given();
            self.lines.push(format!("  jump b{after}({given})"));
        }
        self.known = before;
        self.next += 1;
        self.lines.push(format!("b{after}(v{}: i32):", self.next));
        self.known.words.push(format!("v{}", self.next));
    }
}

pub fn generate(seed: u64) -> Case {
    let mut t = Text { r: Rng::new(seed), lines: vec![], next: 0, blocks: 0, known: Known::default() };
    for k in 0..FLOATS {
        let x = t.line(format!("load.f32 v0 + {} align 4", k * 4));
        t.known.floats.push(x);
    }
    let first = t.line(format!("load.i32 v0 + {} align 4", FLOATS * 4));
    let seven = t.line("iconst.i32 7".into());
    let c = t.line(format!("cmp.slt {first}, {seven}"));
    t.known.words.extend([first, seven]);
    t.known.conds.push(c);
    t.steps(12);
    for _ in 0..t.r.below(3) {
        t.ways();
        t.steps(5);
    }
    for k in 0..WRITTEN {
        let x = if k == 0 { t.given() } else { t.word() };
        t.lines.push(format!("  store {x}, v0 + {} align 4", 64 + k * 4));
    }
    let x = t.word();
    let x = t.line(format!("zext.i64 {x}"));
    let text = format!("func @main(v0: ptr) -> i64 export {{\nb0:\n{}\n  ret {x}\n}}\n", t.lines.join("\n"));
    let mut module = parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
    elements_fill_words(&mut module, FuncId(0), true);
    let mem = (0..FLOATS).map(|_| t.r.pick(&ODD)).chain((0..26).map(|k| k * 7)).flat_map(u32::to_le_bytes).collect();
    Case { module, entry: FuncId(0), mem }
}
