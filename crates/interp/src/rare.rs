use crate::diff::on_a_lent_copy_given_back;
use crate::fuzz::{self, Case, Config};
use crate::rng::Rng;
use crate::{kernels, rings, turns};
use dream_base::{List, Span};
use dream_ir::parse::parse_module;
use dream_ir::*;
use std::fmt::Write;

const MEMORY: usize = 1024;
const HEAD: &str = "func @main(v0: ptr nonnull align 32 deref 1024) -> i64 export noinline {\n";

pub(crate) struct Text {
    pub r: Rng,
    pub out: String,
    values: usize,
    blocks: usize,
}

impl Text {
    pub fn next_function(&mut self, params: usize) -> String {
        (self.values, self.blocks) = (params, 0);
        std::mem::take(&mut self.out)
    }
    pub fn new(r: Rng) -> Text {
        Text { r, out: String::new(), values: 1, blocks: 0 }
    }
    pub fn name(&mut self) -> String {
        self.values += 1;
        format!("v{}", self.values - 1)
    }
    pub fn set(&mut self, op: &str) -> String {
        let v = self.name();
        writeln!(self.out, " {v} = {op}").unwrap();
        v
    }
    pub fn say(&mut self, line: &str) {
        writeln!(self.out, " {line}").unwrap();
    }
    pub fn number(&mut self, ty: &str, k: i64) -> String {
        self.set(&format!("iconst.{ty} {k}"))
    }
    pub fn at(&mut self, off: usize) -> String {
        self.set(&format!("addr v0 + {off}"))
    }
    pub fn block(&mut self) -> usize {
        self.blocks += 1;
        self.blocks
    }
    pub fn begin(&mut self, b: usize, params: &str, how: &str) {
        let params = if params.is_empty() { String::new() } else { format!("({params})") };
        writeln!(self.out, "b{b}{params}{how}:").unwrap();
    }
    pub fn case(mut self, before: &str, slots: &str) -> Case {
        let text = format!("{before}{HEAD}{slots}b0:\n{}}}\n", self.out);
        let module = parse_module(&text).unwrap_or_else(|e| panic!("{e}\n{text}"));
        let few = self.r.pick(&[2, 3, 3, 256]);
        let mem = (0..MEMORY).map(|k| if self.r.chance(15) { self.r.below(256) as u8 } else if k % 8 < 2 { self.r.below(few) as u8 } else { 0 }).collect();
        let entry = module.find("main").expect("it was just written");
        Case { module, entry, mem }
    }
}

const ROUTINES: [&str; 5] = [
    "func @long.copy(v0: ptr, v1: ptr, v2: i64) noinline block copy {\nb0:\n memcopy v0, v1, v2 align 1\n ret\n}\n",
    "func @long.move(v0: ptr, v1: ptr, v2: i64) noinline block move {\nb0:\n memmove v0, v1, v2 align 1\n ret\n}\n",
    "func @long.fill(v0: ptr, v1: i8, v2: i64) noinline block fill {\nb0:\n memset v0, v1, v2 align 1\n ret\n}\n",
    "func @long.same(v0: ptr, v1: ptr, v2: i64) -> b1 noinline block same {\nb0:\n v3 = memeq v0, v1, v2\n ret v3\n}\n",
    "func @long.order(v0: ptr, v1: ptr, v2: i64) -> i32 noinline block order {\nb0:\n v3 = memcmp v0, v1, v2\n ret v3\n}\n",
];

fn length(t: &mut Text, most: usize) -> String {
    if t.r.chance(35) {
        let k = t.r.pick(&[0, 1, 8, 31, 32, 33, 63, 64, 65, 255, 256, 257, 300]);
        return t.number("i64", k.min(most) as i64);
    }
    let off = 8 * t.r.below(80);
    let v = t.set(&format!("load.i64 v0 + {off}"));
    let mask = if most < 64 { most as i64 } else { t.r.pick(&[7, 31, 63, 252, 255]) };
    let mask = t.number("i64", mask);
    t.set(&format!("and {v}, {mask}"))
}

fn block_work(t: &mut Text) {
    let kind = t.r.below(5);
    let short = t.r.chance(25);
    let n = length(t, if short { 31 } else { 300 });
    let place = |t: &mut Text, from: usize| {
        let off = from + t.r.below(24);
        t.at(off)
    };
    let slot = |t: &mut Text| t.set("slotaddr s0 + 0");
    let text = match kind {
        0 if short && t.r.chance(50) => {
            let (to, from) = (slot(t), place(t, 0));
            format!("memcopy {to}, {from}, {n} align 1")
        }
        0 => {
            let (to, from) = (place(t, 640), if short { slot(t) } else { place(t, 0) });
            format!("memcopy {to}, {from}, {n} align 1")
        }
        1 => {
            let (to, from) = (place(t, 324), place(t, 324));
            format!("memmove {to}, {from}, {n} align 1")
        }
        2 => {
            let to = place(t, 640);
            let v = t.set("load.i8 v0 + 9");
            format!("memset {to}, {v}, {n} align 1")
        }
        _ => {
            let (a, b) = (place(t, 0), if short { slot(t) } else { let near = t.r.pick(&[0, 324, 640]); place(t, near) });
            let v = if kind == 3 { t.set(&format!("memeq {a}, {b}, {n}")) } else { t.set(&format!("memcmp {a}, {b}, {n}")) };
            let v = t.set(&format!("{}.i64 {v}", if kind == 3 { "zext" } else { "sext" }));
            let old = t.set("load.i64 v0 + 1000");
            let k = t.number("i64", 31);
            let old = t.set(&format!("mul {old}, {k}"));
            let new = t.set(&format!("add {old}, {v}"));
            format!("store {new}, v0 + 1000")
        }
    };
    t.say(&text);
}

fn routines(r: Rng) -> Case {
    let mut t = Text::new(r);
    let zero = t.set("slotaddr s0 + 0");
    let len = t.number("i64", 32);
    t.say(&format!("memcopy {zero}, v0, {len} align 1"));
    let depth = t.r.range(0, 5);
    let mut open = vec![];
    for _ in 0..depth {
        if t.r.chance(60) {
            block_work(&mut t);
        }
        let first = t.number("i64", 0);
        let (head, i) = (t.block(), t.name());
        t.say(&format!("jump b{head}({first})"));
        t.begin(head, &format!("{i}: i64"), "");
        open.push((head, i));
    }
    for _ in 0..t.r.range(1, 4) {
        if t.r.chance(30) {
            let bit = t.set("load.i8 v0 + 1000");
            let k = t.number("i8", 1);
            let odd = t.set(&format!("and {bit}, {k}"));
            let is = t.set(&format!("cmp.eq {odd}, {k}"));
            let (rare, on) = (t.block(), t.block());
            t.say(&format!("br {is}, b{rare}, b{on}"));
            t.begin(rare, "", " cold");
            block_work(&mut t);
            t.say(&format!("jump b{on}"));
            t.begin(on, "", "");
        } else {
            block_work(&mut t);
        }
    }
    while let Some((head, i)) = open.pop() {
        let turns = t.r.range(1, 4) as i64;
        let (one, most) = (t.number("i64", 1), t.number("i64", turns));
        let next = t.set(&format!("add {i}, {one}"));
        let more = t.set(&format!("cmp.ult {next}, {most}"));
        let on = t.block();
        t.say(&format!("br {more}, b{head}({next}), b{on}"));
        t.begin(on, "", "");
        if t.r.chance(30) {
            block_work(&mut t);
        }
    }
    let sum = t.set("load.i64 v0 + 1000");
    t.say(&format!("ret {sum}"));
    let there: String = ROUTINES.iter().filter(|_| t.r.chance(85)).copied().collect();
    let mut c = t.case(&there, " slot s0 32 align 8\n");
    c.mem[1000..].fill(1);
    c
}

fn search(r: Rng) -> Case {
    let mut t = Text::new(r);
    let many = t.r.range(1, 4);
    let ty = t.r.pick(&["i64", "i64", "i32", "i8"]);
    let size = if ty == "i64" { 8 } else { 4 };
    let ends = t.r.range(3, 60) as i64;
    let (zero, one, end) = (t.number("i64", 0), t.number("i64", 1), t.number("i64", ends));
    let first: Vec<String> = (0..=many).map(|_| if t.r.chance(60) { zero.clone() } else { one.clone() }).collect();
    let wanted = t.r.below(3) as i64;
    let wanted = t.number(ty, wanted);
    let mask = t.r.pick(&[1, 3, 63, -1]);
    let mask = t.number(ty, mask);
    let (outer, inner, body, found, done) = (t.block(), t.block(), t.block(), t.block(), t.block());
    t.say(&format!("jump b{outer}({})", first.join(", ")));
    let own: Vec<String> = (0..=many).map(|_| t.name()).collect();
    let typed = |v: &[String]| v.iter().map(|v| format!("{v}: i64")).collect::<Vec<_>>().join(", ");
    t.begin(outer, &typed(&own), "");
    let passed: Vec<usize> = std::iter::once(0).chain((1..=many).filter(|_| t.r.chance(40))).collect();
    let args: Vec<String> = passed.iter().map(|k| own[*k].clone()).collect();
    t.say(&format!("jump b{inner}({})", args.join(", ")));
    let within: Vec<String> = passed.iter().map(|_| t.name()).collect();
    t.begin(inner, &typed(&within), "");
    let going = t.set(&format!("cmp.ult {}, {end}", within[0]));
    t.say(&format!("br {going}, b{body}, b{done}"));
    t.begin(body, "", "");
    let at = t.set(&format!("addr v0 + {} * {size} + 0", within[0]));
    let x = t.set(&format!("load.{ty} {at} + 0"));
    let next = t.set(&format!("add {}, {one}", within[0]));
    let x = if t.r.chance(60) { t.set(&format!("and {x}, {mask}")) } else { x };
    let cc = t.r.pick(&["eq", "eq", "ne", "ult", "slt", "ugt"]);
    let is = t.set(&format!("cmp.{cc} {x}, {wanted}"));
    let mut again = vec![next.clone()];
    for k in 1..within.len() {
        let op = t.r.pick(&["add", "xor", "sub"]);
        let other = t.r.pick(&[0, k]);
        let v = t.set(&format!("{op} {}, {}", within[k], within[other]));
        again.push(if t.r.chance(70) { v } else { within[k].clone() });
    }
    let again = format!("b{inner}({})", again.join(", "));
    let line = if t.r.chance(80) { format!("br {is}, b{found}, {again}") } else { format!("br {is}, {again}, b{found}") };
    t.say(&line);
    t.begin(found, "", "");
    let mut on = vec![next.clone()];
    for k in 1..=many {
        let from = if t.r.chance(50) { within[t.r.below(within.len())].clone() } else { own[t.r.below(many + 1)].clone() };
        let op = t.r.pick(&["add", "xor", "mul", "sub"]);
        on.push(t.set(&format!("{op} {}, {from}", own[k])));
    }
    if t.r.chance(30) {
        let v = on[t.r.below(on.len())].clone();
        t.say(&format!("store {v}, v0 + 1000"));
    }
    t.say(&format!("jump b{outer}({})", on.join(", ")));
    t.begin(done, "", "");
    let mut sum = own[many].clone();
    for v in own.iter().take(many).chain(&within) {
        let k = t.number("i64", 31);
        let more = t.set(&format!("mul {sum}, {k}"));
        sum = t.set(&format!("add {more}, {v}"));
    }
    t.say(&format!("ret {sum}"));
    t.case("", "")
}

fn ladder(t: &mut Text) {
    let bits = t.r.pick(&[16u32, 32, 32, 64]);
    let (ty, off) = (format!("i{bits}"), 8 * t.r.below(100));
    let mut x = t.set(&format!("load.{ty} v0 + {off}"));
    let bytes_only = t.r.chance(35);
    let mut stages: Vec<u32> = (0..bits.ilog2()).map(|k| 1 << k).filter(|s| !bytes_only || *s >= 8).collect();
    for k in (1..stages.len()).rev() {
        if t.r.chance(40) {
            stages.swap(k, t.r.below(k + 1));
        }
    }
    let wrong = t.r.chance(30).then(|| t.r.below(stages.len()));
    if t.r.chance(5) {
        stages.pop();
    }
    for (k, s) in stages.into_iter().enumerate() {
        let every = (0..bits).filter(|b| b / s % 2 == 0).fold(0u64, |m, b| m | 1 << b);
        let every = if wrong == Some(k) { every ^ 1 << t.r.below(bits as usize) } else { every };
        let signed = |m: u64| (m << (64 - bits)) as i64 >> (64 - bits);
        let by = t.number(&ty, s as i64);
        let join = t.r.pick(&["or", "or", "xor", "add"]);
        if 2 * s == bits && t.r.chance(60) {
            x = match t.r.below(4) {
                0 => t.set(&format!("rotl {x}, {by}")),
                1 => t.set(&format!("rotr {x}, {by}")),
                2 if t.r.chance(60) => {
                    let shift = t.r.pick(&["lshr", "shl"]);
                    let (a, b) = (t.set(&format!("rotl {x}, {by}")), t.set(&format!("{shift} {x}, {by}")));
                    t.set(&format!("{join} {a}, {b}"))
                }
                _ => {
                    let (a, b) = (t.set(&format!("lshr {x}, {by}")), t.set(&format!("shl {x}, {by}")));
                    t.set(&format!("{join} {a}, {b}"))
                }
            };
            continue;
        }
        let low = t.number(&ty, signed(every));
        let down = t.set(&format!("lshr {x}, {by}"));
        let down = t.set(&format!("and {down}, {low}"));
        let up = if t.r.chance(50) {
            let kept = t.set(&format!("and {x}, {low}"));
            t.set(&format!("shl {kept}, {by}"))
        } else {
            let high = t.number(&ty, signed(every << s));
            let moved = t.set(&format!("shl {x}, {by}"));
            t.set(&format!("and {moved}, {high}"))
        };
        x = if t.r.chance(50) { t.set(&format!("{join} {down}, {up}")) } else { t.set(&format!("{join} {up}, {down}")) };
        if t.r.chance(6) {
            let to = 512 + 8 * t.r.below(40);
            t.say(&format!("store {x}, v0 + {to}"));
        }
    }
    let to = 512 + 8 * t.r.below(60);
    t.say(&format!("store {x}, v0 + {to}"));
}

fn ladders(r: Rng) -> Case {
    let mut t = Text::new(r);
    for _ in 0..t.r.range(1, 4) {
        ladder(&mut t);
    }
    let sum = t.number("i64", 0);
    t.say(&format!("ret {sum}"));
    t.case("", "")
}

fn remainders(r: Rng) -> Case {
    let mut t = Text::new(r);
    let ty = t.r.pick(&["i32", "i64", "i64"]);
    let by = if t.r.chance(25) { 3 + t.r.below(1 << 31) as i64 } else { t.r.pick(&[3, 7, 10, 97, 1000, 65521, 1_000_003, 1_000_000_007, 641]) };
    let factor = if t.r.chance(30) { 1 + t.r.below(1 << 16) as i64 } else { t.r.pick(&[2, 3, 31, 257, 3877, 16807, 1 << 20]) };
    let more = t.r.pick(if ty == "i32" { &[0, 1, 255, -1, -1000, 1 << 20] } else { &[0, 1, 255, 12345, 1 << 20] });
    let (by, factor, more, mask) = (t.number(ty, by as i32 as i64 & if ty == "i32" { -1 } else { i64::MAX }), t.number(ty, factor), t.number(ty, more), t.number(ty, 255));
    let start = t.set(&format!("load.{ty} v0 + 0"));
    let start = if t.r.chance(75) { t.set(&format!("urem {start}, {by}")) } else { start };
    let turns = t.r.range(1, 40) as i64;
    let (zero, one, end) = (t.number("i64", 0), t.number("i64", 1), t.number("i64", turns));
    let (head, done) = (t.block(), t.block());
    let (i, x) = (t.name(), t.name());
    t.say(&format!("jump b{head}({zero}, {start})"));
    t.begin(head, &format!("{i}: i64, {x}: {ty}"), "");
    let at = t.set(&format!("addr v0 + {i} * 8 + 0"));
    let read = t.set(&format!("load.{ty} {at} + 0"));
    let read = if t.r.chance(70) { t.set(&format!("and {read}, {mask}")) } else { read };
    let traps = t.r.chance(35);
    let op = |t: &mut Text, op: &str| if traps && t.r.chance(60) { format!("ck.u{op}") } else { op.to_string() };
    let times = op(&mut t, "mul");
    let mut sum = match t.r.below(5) {
        0 => t.set(&format!("{times} {x}, {x}")),
        1 => x.clone(),
        _ => t.set(&format!("{times} {x}, {factor}")),
    };
    for other in [read, more] {
        if t.r.chance(75) {
            let plus = op(&mut t, "add");
            sum = t.set(&format!("{plus} {sum}, {other}"));
        }
    }
    let rest = t.set(&format!("urem {sum}, {by}"));
    if t.r.chance(30) {
        let to = t.set(&format!("addr v0 + {i} * 8 + 512"));
        let v = t.r.pick(&[0, 1]);
        let v = [&rest, &sum][v].clone();
        t.say(&format!("store {v}, {to} + 0"));
    }
    let next = t.set(&format!("add {i}, {one}"));
    let going = t.set(&format!("cmp.ult {next}, {end}"));
    let fed = if t.r.chance(85) { rest.clone() } else { sum };
    t.say(&format!("br {going}, b{head}({next}, {fed}), b{done}"));
    t.begin(done, "", "");
    let out = if ty == "i64" { rest } else { t.set(&format!("zext.i64 {rest}")) };
    t.say(&format!("ret {out}"));
    t.case("", "")
}

fn any_other(r: &mut Rng) -> Case {
    loop {
        let seed = r.next();
        let c = match r.below(5) {
            0 => kernels::generate(seed),
            1 => rings::generate(seed),
            2 => turns::generate(seed),
            _ => fuzz::generate(seed, &Config::varied(seed)),
        };
        let f = c.module.bodies[c.entry].as_ref().expect("the entry has a body");
        if !f.blocks.iter().any(|b| matches!(b.term, Term::TailCall(..))) {
            return c;
        }
    }
}

fn calls(f: &Function, b: Block) -> bool {
    matches!(f.blocks[b].term, Term::Invoke { .. }) || f.blocks[b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..)))
}

fn one_that(r: &mut Rng, fits: impl Fn(&Function) -> bool) -> Case {
    let most = if r.chance(80) { MOST_DRAWN } else { 1 };
    let mut c = any_other(r);
    for _ in 1..most {
        if c.module.bodies[c.entry].as_ref().is_some_and(&fits) {
            break;
        }
        c = any_other(r);
    }
    c
}

fn of_a_kind(c: &mut Case, conv: Conv) -> &mut Function {
    let f = c.module.bodies[c.entry].as_mut().expect("the entry has a body");
    f.sig.conv = conv;
    c.module.decls[c.entry].sig.conv = conv;
    f
}

fn chained(mut r: Rng) -> Case {
    let mut c = one_that(&mut r, |f| f.blocks.len() > 3 && !calls(f, Function::ENTRY));
    let share = r.pick(&[20, 40, 60]);
    let f = of_a_kind(&mut c, Conv::Chain);
    for b in f.blocks.ids().filter(|b| *b != Function::ENTRY) {
        f.blocks[b].cold = r.chance(share) || calls(f, b) && r.chance(95);
    }
    c
}

fn entered_by_c(mut r: Rng) -> Case {
    let mut c = one_that(&mut r, |f| f.blocks.ids().all(|b| !calls(f, b)));
    let by_number = r.chance(60);
    let turned = r.chance(40);
    let f = of_a_kind(&mut c, Conv::SysV);
    let ptr = f.pointer();
    let span = Span::NONE;
    let known = f.add_block();
    let unknown = f.add_block();
    f.blocks[known].insts = std::mem::take(&mut f.blocks[Function::ENTRY].insts);
    f.blocks[known].term = std::mem::replace(&mut f.blocks[Function::ENTRY].term, Term::None);
    let mut put = |op: Inst, ty: Type| {
        let i = f.make_inst(op, &[ty], span);
        f.blocks[Function::ENTRY].insts.push(i);
        f.insts[i].first
    };
    let thread = put(Inst::ThreadPtr, ptr);
    let (thread, ty) = if by_number { (put(Inst::Cast(CastOp::PtrToInt, Type::I64, thread), Type::I64), Type::I64) } else { (thread, ptr) };
    let zero = put(Inst::Iconst(ty, 0), ty);
    let cond = put(Inst::Cmp(if turned { Cc::Ne } else { Cc::Eq }, thread, zero), Type::B1);
    let to = |block| Target { block, args: List::EMPTY };
    let (then, els) = if turned { (to(known), to(unknown)) } else { (to(unknown), to(known)) };
    f.blocks[Function::ENTRY].term = Term::Br { cond, then, els, hint: Hint::None };
    f.blocks[unknown].term = Term::Trap(TrapCode::Assert);
    f.blocks[unknown].cold = true;
    c
}

struct Lent {
    base: String,
    words: usize,
    size: usize,
    sum: String,
}

impl Lent {
    fn told(&mut self, t: &mut Text, v: &str) {
        let v = if self.size == 8 { v.to_string() } else { t.set(&format!("zext.i64 {v}")) };
        let k = t.number("i64", 31);
        let more = t.set(&format!("mul {}, {k}", self.sum));
        self.sum = t.set(&format!("add {more}, {v}"));
    }
    fn place(&self, t: &mut Text, i: &str, off: usize) -> String {
        t.set(&format!("addr {} + {i} * {} + {}", self.base, self.size, off * self.size))
    }
    fn walk(&mut self, t: &mut Text) {
        let (ty, from) = (format!("i{}", self.size * 8), if t.r.chance(50) { 0 } else { t.r.below(self.words / 2) });
        let most = if t.r.chance(50) { self.words } else { t.r.range(from + 1, self.words) };
        let (step, ahead) = (t.r.pick(&[1, 1, 1, 2, 3]), t.r.pick(&[0, 0, 0, 1]).min(self.words - most));
        let (first, by, end) = (t.number("i64", from as i64), t.number("i64", step), t.number("i64", most as i64));
        let (head, on, i, sum) = (t.block(), t.block(), t.name(), t.name());
        t.say(&format!("jump b{head}({first}, {})", self.sum));
        t.begin(head, &format!("{i}: i64, {sum}: i64"), "");
        self.sum = sum;
        let at = self.place(t, &i, 0);
        let x = t.set(&format!("load.{ty} {at} + 0"));
        self.told(t, &x);
        match t.r.below(6) {
            0 | 1 => {
                let k = t.number(&ty, 7);
                let more = t.set(&format!("add {x}, {k}"));
                let to = self.place(t, &i, ahead);
                t.say(&format!("store {more}, {to} + 0"));
            }
            2 => {
                let near = self.place(t, &i, ahead);
                let y = t.set(&format!("load.{ty} {near} + 0"));
                self.told(t, &y);
            }
            _ => {}
        }
        let next = t.set(&format!("add {i}, {by}"));
        let going = t.set(&format!("cmp.ult {next}, {end}"));
        t.say(&format!("br {going}, b{head}({next}, {}), b{on}", self.sum));
        t.begin(on, "", "");
    }
    fn touch(&mut self, t: &mut Text) {
        let ty = format!("i{}", self.size * 8);
        let at = if t.r.chance(35) {
            let mask = t.number("i64", self.words as i64 - 1);
            let i = t.set(&format!("and {}, {mask}", self.sum));
            self.place(t, &i, 0)
        } else {
            let k = t.r.below(self.words) as i64;
            let i = t.number("i64", k);
            self.place(t, &i, 0)
        };
        if t.r.chance(35) {
            let v = if self.size == 8 { self.sum.clone() } else { t.set(&format!("trunc.{ty} {}", self.sum)) };
            return t.say(&format!("store {v}, {at} + 0"));
        }
        let x = t.set(&format!("load.{ty} {at} + 0"));
        self.told(t, &x);
    }
}

fn read_by_parts(r: Rng) -> Case {
    let mut t = Text::new(r);
    let (words, size) = (t.r.pick(&[2, 4, 8, 16, 32]), t.r.pick(&[4, 8, 8]));
    let bytes = words * size;
    let own = t.set("slotaddr s0 + 0");
    let (len, sum) = (t.number("i64", bytes as i64), t.number("i64", 1));
    t.say(&format!("memcopy {own}, v0, {len} align 8"));
    t.say("fence relaxed");
    let mut all = Lent { base: own.clone(), words, size, sum };
    for _ in 0..t.r.range(1, 4) {
        if t.r.chance(55) { all.walk(&mut t) } else { all.touch(&mut t) }
    }
    if t.r.chance(50) {
        t.say(&format!("memcopy v0, {own}, {len} align 8"));
        t.say("fence relaxed");
    }
    t.say(&format!("ret {}", all.sum));
    t.case("", &format!(" slot s0 {bytes} align 8 lent\n"))
}

fn lent(mut r: Rng) -> Case {
    if r.chance(50) {
        return read_by_parts(r);
    }
    let c = any_other(&mut r);
    let kept = r.pick(&[0, 0, 0, 40, 100]);
    on_a_lent_copy_given_back(&c, || !r.chance(kept))
}

fn words_that_overlap(r: Rng) -> Case {
    let mut t = Text::new(r);
    let (part, bytes) = t.r.pick(&[("i8", 1), ("i16", 2), ("i16", 2), ("i32", 4)]);
    let size = 4 * t.r.range(3, 6);
    let own = t.set("slotaddr s0 + 0");
    let mut sum = t.number("i64", 1);
    for at in (0..size).step_by(bytes) {
        let v = t.set(&format!("load.{part} v0 + {at} align 1"));
        t.say(&format!("store {v}, {own} + {at} align 1"));
    }
    let from = 4 * t.r.below(size / 4 - 2);
    let mut reads = vec![("i32", from), ("i64", from), ("i64", from + 4), ("i32", from + 8)];
    reads.retain(|_| t.r.chance(90));
    for _ in 0..t.r.below(3) {
        let (ty, long) = t.r.pick(&[("i32", 4), ("i64", 8)]);
        let step = t.r.pick(&[4, bytes]);
        reads.push((ty, step * t.r.below((size - long) / step + 1)));
    }
    for k in (1..reads.len()).rev() {
        reads.swap(k, t.r.below(k + 1));
    }
    let change = t.r.below(2 * reads.len() + 1);
    let turn = t.number("i64", 0x9e37_79b9_7f4a_7c15u64 as i64);
    for (k, (ty, at)) in reads.into_iter().enumerate() {
        if k == change {
            let (from, to) = (t.r.below(MEMORY / bytes) * bytes, t.r.below(size / bytes) * bytes);
            let v = t.set(&format!("load.{part} v0 + {from} align 1"));
            t.say(&format!("store {v}, {own} + {to} align 1"));
        }
        let mut v = t.set(&format!("load.{ty} {own} + {at} align 1"));
        if ty == "i32" {
            v = t.set(&format!("zext.i64 {v}"));
        }
        let mixed = t.set(&format!("xor {sum}, {v}"));
        sum = t.set(&format!("mul {mixed}, {turn}"));
    }
    t.say(&format!("ret {sum}"));
    let align = t.r.pick(&[2, 4, 8]);
    t.case("", &format!(" slot s0 {size} align {align}\n"))
}

const MOST_DRAWN: usize = 12;
pub const KINDS: u64 = 8;

pub fn generate(seed: u64) -> Case {
    let r = Rng::new(seed ^ 0x7261_7265);
    match seed % KINDS {
        0 => routines(r),
        1 => search(r),
        2 => ladders(r),
        3 => remainders(r),
        4 => chained(r),
        5 => entered_by_c(r),
        6 => words_that_overlap(r),
        _ => lent(r),
    }
}
