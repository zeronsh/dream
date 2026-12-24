use dream_interp::{Machine, Outcome, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize};
use std::fmt::Write;

struct Text {
    text: String,
    next: usize,
    words: Vec<(usize, usize)>,
    sizes: [usize; 2],
}

impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn at(&mut self, r: &mut Rng, base: usize, len: usize) -> (usize, usize) {
        let off = r.below(self.sizes[base] - len + 1);
        if r.below(3) == 0 { (self.put(format!("addr v{base} + {off}")), 0) } else { (base, off) }
    }
    fn len(&self, r: &mut Rng, base: usize) -> usize {
        1 << r.below((self.sizes[base].ilog2() as usize).min(3) + 1)
    }
    fn step(&mut self, r: &mut Rng, callee: Option<&str>) {
        let from = r.below(2);
        match r.below(if callee.is_some() { 14 } else { 13 }) {
            0..=3 => {
                let len = self.len(r, from);
                let (p, off) = self.at(r, from, len);
                let v = self.put(format!("load.i{} v{p} + {off} align 1", len * 8));
                self.words.push((v, len));
            }
            4..=8 => {
                let len = self.len(r, 0);
                let (v, size) = self.words[r.below(self.words.len())];
                let v = match size.cmp(&len) {
                    std::cmp::Ordering::Equal => v,
                    std::cmp::Ordering::Less => self.put(format!("zext.i{} v{v}", len * 8)),
                    std::cmp::Ordering::Greater => self.put(format!("trunc.i{} v{v}", len * 8)),
                };
                let (p, off) = self.at(r, 0, len);
                writeln!(self.text, " store v{v}, v{p} + {off} align 1").unwrap();
            }
            9..=11 => {
                let len = r.below(self.sizes[0].min(self.sizes[from]) + 1);
                let (s, off) = self.at(r, from, len);
                let s = self.put(format!("addr v{s} + {off}"));
                let (d, off) = self.at(r, 0, len);
                let d = self.put(format!("addr v{d} + {off}"));
                let n = self.put(format!("iconst.i64 {len}"));
                writeln!(self.text, " {} v{d}, v{s}, v{n} align 1", if from == 0 { "memmove" } else { "memcopy" }).unwrap();
            }
            12 => {
                let len = r.below(self.sizes[0] + 1);
                let (d, off) = self.at(r, 0, len);
                let d = self.put(format!("addr v{d} + {off}"));
                let n = self.put(format!("iconst.i64 {len}"));
                let b = self.put(format!("iconst.i8 {}", r.below(100)));
                writeln!(self.text, " memset v{d}, v{b}, v{n} align 1").unwrap();
            }
            _ => {
                let v = self.put(format!("call @{}(v0, v1, v2)", callee.unwrap()));
                self.words.push((v, 8));
            }
        }
    }
    fn steps(&mut self, r: &mut Rng, callee: Option<&str>) {
        for _ in 0..r.below(5) {
            self.step(r, callee);
        }
    }
}

fn function(r: &mut Rng, name: &str, sizes: [usize; 2], callee: Option<&str>) -> String {
    let mut t = Text { text: format!("func @{name}(v0: ptr noalias nonnull deref {}, v1: ptr noalias readonly nonnull deref {}, v2: i64) -> i64 noinline {{\nb0:\n", sizes[0], sizes[1]), next: 3, words: vec![(2, 8)], sizes };
    t.steps(r, callee);
    let (known, end) = (t.words.len(), 3 + r.below(3));
    for b in 0..end {
        let bit = t.put(format!("iconst.i64 {}", 1 << b));
        let and = t.put(format!("and v2, v{bit}"));
        let zero = t.put("iconst.i64 0".into());
        let cmp = t.put(format!("cmp.eq v{and}, v{zero}"));
        let (a, c) = (b + 1 + r.below(end - b), b + 1);
        writeln!(t.text, " br v{cmp}, b{a}, b{c}\nb{}:", b + 1).unwrap();
        t.words.truncate(known);
        t.steps(r, callee);
        if r.below(6) == 0 {
            t.text += " ret v2\n";
            for k in b + 2..=end {
                writeln!(t.text, "b{k}:\n ret v2").unwrap();
            }
            return t.text + "}\n";
        }
    }
    let (v, size) = t.words[t.words.len() - 1];
    let v = if size < 8 { t.put(format!("zext.i64 v{v}")) } else { v };
    writeln!(t.text, " ret v{v}\n}}").unwrap();
    t.text
}

fn program(r: &mut Rng) -> String {
    let most = [16, 16, 24][r.below(3)];
    let sizes = [1 + r.below(16), 1 + r.below(most)];
    let mut text = function(r, "g", sizes, None) + &function(r, "f", sizes, Some("g"));
    text += "func @main(v0: i64) -> i64 export {\n slot s0 24 align 8\n slot s1 24 align 8\nb0:\n v1 = slotaddr s0+0\n v2 = slotaddr s1+0\n";
    let mut t = Text { text, next: 3, words: vec![], sizes };
    for k in 0..6 {
        let c = t.put(format!("iconst.i64 {}", (k as i64 + 3).wrapping_mul(0x0123_4567_89ab_cdef)));
        writeln!(t.text, " store v{c}, v{} + {} align 8", 1 + k / 3, k % 3 * 8).unwrap();
    }
    let mut sum = 0;
    for k in 0..7 {
        let x = match k {
            0 => t.put("call @f(v1, v2, v0)".into()),
            _ => t.put(format!("load.i64 v{} + {} align 8", 1 + (k - 1) / 3, (k - 1) % 3 * 8)),
        };
        let c = t.put("iconst.i64 6364136223846793005".into());
        let m = t.put(format!("mul v{sum}, v{c}"));
        sum = t.put(format!("add v{m}, v{x}"));
    }
    t.text + &format!(" ret v{sum}\n}}\n")
}

#[test]
fn small_records_arrive_whole_in_registers_and_come_back() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(1500);
    let first = std::env::var("DREAM_FIRST").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let mut passed = 0;
    for seed in first..first + count {
        let text = program(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let main = m.find("main").unwrap();
        let mut after = m.clone();
        optimize(&mut after, &Opts { verify: true, ..Opts::default() });
        passed += !after.to_string().lines().any(|l| l.starts_with("func @f") && l.contains("ptr")) as u64;
        for given in 0..64 {
            let run = |m: &_| match Machine::new(m).call(main, &[dream_interp::Val::i64(given)]) {
                Outcome::Returned(v) => v[0].w[0],
                o => panic!("seed {seed}, given {given}: {o:?}\n{text}\n{after}"),
            };
            assert_eq!(run(&m), run(&after), "seed {seed}, given {given}\n{text}\n{after}");
        }
    }
    assert!(passed * 2 > count, "only {passed} of {count} functions take words instead of places");
}
