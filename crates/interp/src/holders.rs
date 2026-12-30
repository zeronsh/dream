use crate::fuzz::Case;
use crate::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const INPUTS: usize = 256;
const OUT: usize = 256;
const BYTES: usize = 512;
const WORDS: usize = 4;

#[derive(Clone, Copy, PartialEq)]
enum Field {
    Address,
    Number,
    Half,
    Float,
}
impl Field {
    fn ty(self) -> &'static str {
        match self {
            Field::Address => "ptr",
            Field::Number => "i64",
            Field::Half => "i32",
            Field::Float => "f64",
        }
    }
    fn align(self) -> usize {
        if self == Field::Half { 4 } else { 8 }
    }
}

#[derive(Clone)]
struct Way {
    fields: Vec<Field>,
    writes: bool,
    more: bool,
}

struct Text {
    r: Rng,
    s: String,
    next: u32,
    block: u32,
}

impl Text {
    fn def(&mut self, op: &str) -> String {
        let v = format!("v{}", self.next);
        self.next += 1;
        _ = writeln!(self.s, "  {v} = {op}");
        v
    }
    fn line(&mut self, op: &str) {
        _ = writeln!(self.s, "  {op}");
    }
    fn is_odd(&mut self, x: &str) -> String {
        let one = self.def("iconst.i64 1");
        let bit = self.def(&format!("and {x}, {one}"));
        self.def(&format!("cmp.eq {bit}, {one}"))
    }
    fn within(&mut self, area: &str, x: &str) -> String {
        if self.r.chance(50) {
            let at = 8 * self.r.below(WORDS);
            return self.def(&format!("addr {area} + {at}"));
        }
        let most = self.def(&format!("iconst.i64 {}", WORDS - 1));
        let k = self.def(&format!("and {x}, {most}"));
        self.def(&format!("addr {area} + {k} * 8 + 0"))
    }
    fn wide(&mut self, holder: &str, k: usize, f: Field) -> String {
        let v = self.def(&format!("load.{} {holder} + {} align {}", f.ty(), 8 * k, f.align()));
        match f {
            Field::Half => self.def(&format!("zext.i64 {v}")),
            Field::Float => self.def(&format!("bitcast.i64 {v}")),
            _ => v,
        }
    }
    fn put(&mut self, holder: &str, k: usize, f: Field, areas: &[String], numbers: &[String]) {
        let v = if f == Field::Address { self.r.pick(&refs(areas)).to_string() } else { self.r.pick(&refs(numbers)).to_string() };
        let v = match f {
            Field::Half => self.def(&format!("trunc.i32 {v}")),
            Field::Float => self.def(&format!("bitcast.f64 {v}")),
            _ => v,
        };
        self.line(&format!("store {v}, {holder} + {} align {}", 8 * k, f.align()));
    }
    fn one_of(&mut self, w: &Way, holder: &str) -> String {
        let of: Vec<usize> = (0..w.fields.len()).filter(|k| w.fields[*k] == Field::Address).collect();
        let k = self.r.pick(&of);
        self.wide(holder, k, Field::Address)
    }

    fn way(&mut self, k: usize, ways: &[Way]) {
        let w = ways[k].clone();
        let flags = match (w.writes, self.r.below(4)) {
            (true, _) | (_, 0) => " noalias",
            (_, 1) => " noalias readonly",
            (_, 2) => " readonly",
            _ => "",
        };
        let deref = if self.r.chance(90) { format!(" deref {}", 8 * w.fields.len()) } else { String::new() };
        let attrs = self.r.pick(&[" noinline", " noinline", " noinline", " noinline small", ""]);
        let rets = if w.more { "ptr, i64" } else { "ptr" };
        _ = writeln!(self.s, "func @w{k}(v0: ptr{flags} nonnull{deref} align 8, v1: i64) -> {rets}{attrs} {{\nb0:");
        (self.next, self.block) = (2, 0);
        let mut x = "v1".to_string();
        if let Some(at) = (0..w.fields.len()).filter(|k| w.fields[*k] != Field::Address).last().filter(|_| self.r.chance(60)) {
            let v = self.wide("v0", at, w.fields[at]);
            x = self.def(&format!("add {x}, {v}"));
        }
        let mut p = self.one_of(&w, "v0");
        if self.r.chance(30) {
            let q = self.one_of(&w, "v0");
            let v = self.def(&format!("load.i64 {q} + 0 align 8"));
            x = self.def(&format!("xor {x}, {v}"));
        }
        if self.r.chance(25) {
            let q = self.one_of(&w, "v0");
            let to = self.within(&q, &x);
            self.line(&format!("store {x}, {to} + 0 align 8"));
        }
        if w.writes {
            let of: Vec<usize> = (0..w.fields.len()).filter(|k| w.fields[*k] == Field::Address).collect();
            let at = self.r.pick(&of);
            self.line(&format!("store {p}, v0 + {} align 8", 8 * at));
            if self.r.chance(50) {
                p = self.one_of(&w, "v0");
            }
        }
        let same: Vec<usize> = (0..k).filter(|j| ways[*j].fields == w.fields && (w.writes || !ways[*j].writes)).collect();
        if !same.is_empty() && self.r.chance(30) {
            let j = self.r.pick(&same);
            if ways[j].more == w.more && self.r.chance(50) {
                self.line(&format!("tailcall @w{j}(v0, {x})\n}}\n"));
                return;
            }
            let got = format!("v{}", self.next);
            self.next += 1 + ways[j].more as u32;
            let more = if ways[j].more { format!(", v{}", self.next - 1) } else { String::new() };
            self.line(&format!("{got}{more} = call @w{j}(v0, {x})"));
            self.give(&w, &got, &x);
            return self.end();
        }
        match self.r.below(4) {
            0 => {
                let c = self.is_odd(&x);
                let q = self.one_of(&w, "v0");
                p = self.def(&format!("select {c}, {p}, {q}"));
            }
            1 => {
                let c = self.is_odd(&x);
                self.line(&format!("br {c}, b1, b2\nb1:"));
                let q = self.one_of(&w, "v0");
                self.give(&w, &q, &x);
                self.line("b2:");
            }
            2 => p = self.within(&p, &x),
            _ => {}
        }
        self.give(&w, &p, &x);
        self.end();
    }
    fn give(&mut self, w: &Way, p: &str, x: &str) {
        self.line(&if w.more { format!("ret {p}, {x}") } else { format!("ret {p}") });
    }
    fn end(&mut self) {
        self.s.push_str("}\n\n");
    }

    fn main(&mut self, ways: &[Way]) {
        _ = writeln!(self.s, "func @main(v0: ptr nonnull deref {BYTES} align 32) -> i64 noinline export {{");
        let areas = self.r.range(1, 5);
        let holders: Vec<usize> = (0..self.r.range(1, 4)).map(|_| self.r.below(ways.len())).collect();
        for k in 0..areas {
            _ = writeln!(self.s, "  slot s{k} {} align 8", 8 * WORDS);
        }
        for (k, w) in holders.iter().enumerate() {
            _ = writeln!(self.s, "  slot s{} {} align 8", areas + k, 8 * ways[*w].fields.len());
        }
        self.s.push_str("b0:\n");
        (self.next, self.block) = (1, 0);
        let numbers: Vec<String> = (0..6).map(|k| self.def(&format!("load.i64 v0 + {} align 8", 8 * k))).collect();
        let mut sum = self.def("iconst.i64 17");
        let mut of: Vec<String> = (0..areas).map(|k| self.def(&format!("slotaddr s{k}+0"))).collect();
        for a in &of {
            for k in 0..WORDS {
                let v = self.r.pick(&refs(&numbers)).to_string();
                self.line(&format!("store {v}, {a} + {} align 8", 8 * k));
            }
        }
        if self.r.chance(30) {
            of.push(self.def(&format!("addr v0 + {}", OUT)));
        }
        for (k, w) in holders.iter().enumerate() {
            let w = ways[*w].clone();
            let h = self.def(&format!("slotaddr s{}+0", areas + k));
            for (at, f) in w.fields.iter().enumerate() {
                self.put(&h, at, *f, &of, &numbers);
            }
            for _ in 0..self.r.range(1, 4) {
                for _ in 0..self.r.below(3) {
                    let (a, v) = (self.r.pick(&refs(&of)).to_string(), self.r.pick(&refs(&numbers)).to_string());
                    let at = 8 * self.r.below(WORDS);
                    self.line(&format!("store {v}, {a} + {at} align 8"));
                }
                let alike: Vec<usize> = (0..ways.len()).filter(|j| ways[*j].fields == w.fields).collect();
                let j = self.r.pick(&alike);
                let x = self.r.pick(&refs(&numbers)).to_string();
                let p = format!("v{}", self.next);
                self.next += 1 + ways[j].more as u32;
                let more = if ways[j].more { format!(", v{}", self.next - 1) } else { String::new() };
                self.line(&format!("{p}{more} = call @w{j}({h}, {x})"));
                if self.r.chance(35) {
                    let v = self.r.pick(&refs(&numbers)).to_string();
                    self.line(&format!("store {v}, {p} + 0 align 8"));
                }
                if self.r.chance(80) {
                    let v = self.def(&format!("load.i64 {p} + 0 align 8"));
                    let by = self.def("iconst.i64 31");
                    let turned = self.def(&format!("mul {sum}, {by}"));
                    sum = self.def(&format!("xor {turned}, {v}"));
                }
            }
        }
        if self.r.chance(50) {
            let a = self.r.pick(&refs(&of)).to_string();
            let at = 8 * self.r.below(WORDS);
            let v = self.def(&format!("load.i64 {a} + {at} align 8"));
            sum = self.def(&format!("add {sum}, {v}"));
        }
        self.line(&format!("ret {sum}\n}}"));
    }
}

fn refs(all: &[String]) -> Vec<&str> {
    all.iter().map(|s| s.as_str()).collect()
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x686f_6c64);
    let mem: Vec<u8> = (0..BYTES).map(|k| if k < INPUTS { r.next() as u8 } else { 0 }).collect();
    let mut ways: Vec<Way> = vec![];
    for _ in 0..r.range(1, 5) {
        let fields = match ways.last().filter(|_| r.chance(50)) {
            Some(w) => w.fields.clone(),
            None => {
                let mut all: Vec<Field> = (0..r.pick(&[1, 1, 2, 3, 4, 6, 8])).map(|_| r.pick(&[Field::Address, Field::Address, Field::Number, Field::Half, Field::Float])).collect();
                let k = r.below(all.len());
                all[k] = Field::Address;
                all
            }
        };
        ways.push(Way { fields, writes: r.chance(25), more: r.chance(25) });
    }
    let mut t = Text { r, s: String::new(), next: 0, block: 0 };
    (0..ways.len()).for_each(|k| t.way(k, &ways));
    t.main(&ways);
    let module = parse_module(&t.s).unwrap_or_else(|e| panic!("{e}\n{}", t.s));
    let entry = module.find("main").unwrap();
    Case { module, entry, mem }
}
