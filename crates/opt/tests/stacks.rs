use dream_interp::diff::{check_transform, well_defined};
use dream_interp::fuzz::Case;
use dream_ir::parse::parse_module;
use dream_ir::verify;
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const FUNCTIONS: &str = "global $stack align 64 writable x zero 4096
global $told align 8 writable x zero 8

func @here(v0: ptr, v1: i64) sysv noinline {
b0:
  v2 = load.i64 v0 + 64 align 8
  v3 = iconst.i64 31
  v4 = mul v2, v3
  v5 = add v4, v1
  store v5, v0 + 64 align 8
  ret
}

func @away(v0: i64, v1: ptr) -> i64 noinline ownstack {
b0:
  v2 = global $told+0
  v3 = load.i64 v2 + 0 align 8
  v4 = iconst.i64 37
  v5 = mul v3, v4
  v6 = add v5, v0
  v7 = threadptr
  v8 = load.i64 v7 + 136 align 8
  v9 = add v6, v8
  store v9, v2 + 0 align 8
  ret v0
}

func @changes(v0: ptr, v1: i64, v2: i64) noinline {
b0:
  v3 = threadptr
  store v1, v3 + 48 align 8
  store v2, v3 + 136 align 8
  ret
}

func @reads(v0: ptr) noinline {
b0:
  v1 = iconst.i64 5
  store v1, v0 + 72 align 8
  ret
}
";

struct Writer {
    seed: u64,
    text: String,
    values: u32,
    blocks: u32,
    questions: u32,
}

impl Writer {
    fn below(&mut self, n: u64) -> u64 {
        self.seed = self.seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.seed;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ z >> 31) % n
    }
    fn does(&mut self, what: &str) {
        writeln!(self.text, "  {what}").unwrap();
    }
    fn is(&mut self, what: &str) -> String {
        self.values += 1;
        let v = format!("v{}", self.values);
        self.does(&format!("{v} = {what}"));
        v
    }
    fn block(&mut self) -> String {
        self.blocks += 1;
        format!("b{}", self.blocks)
    }
    fn opens(&mut self, b: &str) {
        writeln!(self.text, "{b}:").unwrap();
    }
    fn small(&mut self) -> String {
        let n = self.below(2);
        self.is(&format!("iconst.i64 {n}"))
    }
    fn asks(&mut self) {
        self.questions += 1;
        let (away, here, after) = (self.block(), self.block(), self.block());
        let number = self.questions;
        let k = self.is(&format!("iconst.i64 {number}"));
        let t = self.is("threadptr");
        let current = self.is(&format!("load.i64 {t} + 48 align 8"));
        let owner = self.is(&format!("load.i64 {t} + 136 align 8"));
        let is_away = self.is(&format!("cmp.ne {current}, {owner}"));
        if self.below(12) == 0 {
            self.does(&format!("br {is_away}, {after}, {after}"));
            self.opens(&after);
            return;
        }
        self.does(&format!("br {is_away}, {away}, {here}"));
        self.opens(&away);
        let way = self.below(8);
        if way != 0 {
            self.does(&format!("store {current}, {t} + 136 align 8"));
        }
        let top = self.is("global $stack+4096");
        self.is(&format!("call @away({k}, {top})"));
        if way > 1 {
            self.does(&format!("store {owner}, {t} + 136 align 8"));
        }
        self.does(&format!("jump {after}"));
        self.opens(&here);
        self.does(&format!("call @here(v0, {k})"));
        let way_out = if self.below(12) == 0 { format!("ret {k}") } else { format!("jump {after}") };
        self.does(&way_out);
        self.opens(&after);
        if self.below(8) == 0 {
            let seen = self.is(&format!("zext.i64 {is_away}"));
            self.does(&format!("store {seen}, v0 + 80 align 8"));
        }
        if self.below(8) == 0 {
            self.does(&format!("store {owner}, v0 + 88 align 8"));
        }
    }
    fn changes(&mut self) {
        let word = [48, 136][self.below(2) as usize];
        match self.below(6) {
            0 | 1 => {
                let (v, t) = (self.small(), self.is("threadptr"));
                self.does(&format!("store {v}, {t} + {word} align 8"));
            }
            2 => {
                let (a, b) = (self.small(), self.small());
                self.does(&format!("call @changes(v0, {a}, {b})"));
            }
            3 => {
                let at = self.is(&format!("iconst.i64 {}", word / 8));
                self.does(&format!("store {at}, v0 + 96 align 8"));
                let (v, t, k) = (self.small(), self.is("threadptr"), self.is("load.i64 v0 + 96 align 8"));
                let p = self.is(&format!("addr {t} + {k} * 8 + 0"));
                self.does(&format!("store {v}, {p} + 0 align 8"));
            }
            4 => {
                let t = self.is("threadptr");
                self.does(&format!("store {t}, v0 + 104 align 8"));
                let (v, p) = (self.small(), self.is("load.ptr v0 + 104 align 8"));
                self.does(&format!("store {v}, {p} + {word} align 8"));
            }
            _ => {
                let v = self.is("iconst.i32 0");
                let t = self.is("threadptr");
                self.does(&format!("store {v}, {t} + {word} align 4"));
            }
        }
    }
    fn leaves(&mut self) {
        match self.below(6) {
            5 => {
                let k = self.is("load.i64 v0 + 128 align 8");
                let p = self.is(&format!("addr v0 + {k} * 8 + 144"));
                self.does(&format!("store {k}, {p} + 0 align 8"));
            }
            0 => self.does("call @reads(v0)"),
            1 => {
                let bytes = 8 * self.below(3);
                let (from, to, n) = (self.is("addr v0 + 128"), self.is("addr v0 + 144"), self.is(&format!("iconst.i64 {bytes}")));
                self.does(&format!("memcopy {to}, {from}, {n} align 8"));
            }
            2 => {
                let (at, bytes) = [(40, 8), (56, 80), (40, 16), (136, 8)][self.below(4) as usize];
                let (t, zero) = (self.is("threadptr"), self.is("iconst.i8 0"));
                let (to, n) = (self.is(&format!("addr {t} + {at}")), self.is(&format!("iconst.i64 {bytes}")));
                self.does(&format!("memset {to}, {zero}, {n} align 8"));
            }
            3 => {
                let v = self.small();
                let t = self.is("threadptr");
                self.does(&format!("store {v}, {t} + 144 align 8"));
            }
            _ => {
                let v = self.small();
                self.does(&format!("store {v}, v0 + 112 align 8"));
            }
        }
    }
    fn body(&mut self, depth: u32) {
        for _ in 0..1 + self.below(4) {
            match self.below(if depth == 0 { 7 } else { 10 }) {
                0..=4 => self.asks(),
                5 => self.changes(),
                6 => self.leaves(),
                7 | 8 => {
                    let at = 128 + 8 * self.below(16);
                    let (one, other, after) = (self.block(), self.block(), self.block());
                    let (v, z) = (self.is(&format!("load.i64 v0 + {at} align 8")), self.is("iconst.i64 0"));
                    let q = self.is(&format!("cmp.eq {v}, {z}"));
                    self.does(&format!("br {q}, {one}, {other}"));
                    for b in [one, other] {
                        self.opens(&b);
                        if self.below(3) != 0 {
                            self.body(depth - 1);
                        }
                        self.does(&format!("jump {after}"));
                    }
                    self.opens(&after);
                }
                _ => {
                    let (turn, after) = (self.block(), self.block());
                    let (z, one, most) = (self.is("iconst.i64 0"), self.is("iconst.i64 1"), self.is("iconst.i64 3"));
                    self.values += 1;
                    let k = format!("v{}", self.values);
                    self.does(&format!("jump {turn}({z})"));
                    self.opens(&format!("{turn}({k}: i64)"));
                    self.body(depth - 1);
                    let next = self.is(&format!("add {k}, {one}"));
                    let q = self.is(&format!("cmp.ult {next}, {most}"));
                    self.does(&format!("br {q}, {turn}({next}), {after}"));
                    self.opens(&after);
                }
            }
        }
    }
}

fn case(seed: u64) -> Case {
    let mut w = Writer { seed: seed.wrapping_mul(0x2545_f491_4f6c_dd1d), text: format!("{FUNCTIONS}\nfunc @main(v0: ptr) -> i64 export {{\nb0:\n"), values: 0, blocks: 0, questions: 0 };
    let (a, b) = (w.small(), w.small());
    w.does(&format!("call @changes(v0, {a}, {b})"));
    w.body(3);
    w.asks();
    let (told, here) = (w.is("global $told+0"), w.is("load.i64 v0 + 64 align 8"));
    let away = w.is(&format!("load.i64 {told} + 0 align 8"));
    let end = w.is(&format!("xor {here}, {away}"));
    w.does(&format!("ret {end}"));
    w.text.push_str("}\n");
    let module = parse_module(&w.text).unwrap_or_else(|e| panic!("{e}\n{}", w.text));
    verify::module(&module).unwrap_or_else(|e| panic!("{e}\n{}", w.text));
    let mem = (0..512).map(|i| if i % 8 == 0 { w.below(2) as u8 } else { 0 }).collect();
    Case { entry: module.find("main").unwrap(), module, mem }
}

#[test]
fn the_stack_is_asked_for_again_wherever_the_answer_may_have_changed() {
    const PROGRAMS: u64 = 600;
    let opts = Opts { verify: true, ..Opts::default() };
    let [once, first, named] = ["ask-for-the-stack-once", "ask-for-the-stack-first", "name-the-thread-again"].map(|n| pass_named(n).unwrap());
    let (mut fewer, mut earlier, mut again) = (0, 0, 0);
    for seed in 0..PROGRAMS {
        let c = case(seed);
        well_defined(&c).unwrap_or_else(|e| panic!("{seed}: {e}\n{}", c.module));
        for passes in [&[once][..], &[first], &[first, first, once], &[named], &[first, once, named]] {
            check_transform(&c, &|m| drop(optimize_with(m, &opts, passes))).unwrap_or_else(|e| panic!("{seed}, {}: {e}\n{}", passes[0].name, c.module));
        }
        check_transform(&c, &|m| drop(optimize(m, &opts))).unwrap_or_else(|e| panic!("{seed}, the whole pipeline: {e}\n{}", c.module));
        let asked = |m: &dream_ir::Module| m.to_string().matches("cmp.ne").count();
        let mut after = c.module.clone();
        optimize_with(&mut after, &opts, &[once]);
        fewer += (asked(&after) < asked(&c.module)) as u64;
        let [mut before, mut after] = [c.module.clone(), c.module.clone()];
        optimize_with(&mut before, &opts, &[]);
        optimize_with(&mut after, &opts, &[first]);
        earlier += (after.to_string() != before.to_string()) as u64;
        let named_in = |m: &dream_ir::Module| m.to_string().matches("threadptr").count();
        optimize_with(&mut before, &opts, &[first, once]);
        let mut after = before.clone();
        optimize_with(&mut after, &opts, &[named]);
        again += (named_in(&after) > named_in(&before)) as u64;
    }
    assert!(again * 4 > PROGRAMS, "{again} of {PROGRAMS} programs name the thread again where a question is seldom answered with yes");
    assert!(earlier * 4 > PROGRAMS, "{earlier} of {PROGRAMS} programs ask at the start");
    assert!(fewer * 2 > PROGRAMS, "{fewer} of {PROGRAMS} programs ask less often");
}
