#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, options, valid};
use dream_interp::diff::check_transform;
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::fmt::Write;

const FIELDS: usize = 4;
const HELPERS: usize = 4;

struct Text {
    text: String,
    next: usize,
    blocks: usize,
}
impl Text {
    fn new(head: &str, params: usize) -> Text {
        Text { text: format!("{head} {{\nb0:\n"), next: params, blocks: 1 }
    }
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn act(&mut self, op: String) {
        writeln!(self.text, "  {op}").unwrap();
    }
    fn block(&mut self) -> usize {
        self.blocks += 1;
        self.blocks - 1
    }
    fn open(&mut self, b: usize, params: usize) -> Vec<usize> {
        let of: Vec<usize> = (0..params).map(|k| self.next + k).collect();
        self.next += params;
        let list = of.iter().map(|v| format!("v{v}: i64")).collect::<Vec<_>>().join(", ");
        writeln!(self.text, "b{b}{}:", if params == 0 { String::new() } else { format!("({list})") }).unwrap();
        of
    }
    fn number(&mut self, n: i64) -> usize {
        self.put(format!("iconst.i64 {n}"))
    }
    fn mixed(&mut self, r: &mut Rng, from: &[usize]) -> usize {
        let op = ["add", "sub", "xor", "and", "or", "mul"][r.below(6)];
        self.put(format!("{op} v{}, v{}", from[r.below(from.len())], from[r.below(from.len())]))
    }
    fn end(mut self, all: &mut String) {
        self.text.push_str("}\n");
        all.push_str(&self.text);
    }
}

fn args(of: &[usize]) -> String {
    of.iter().map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ")
}

fn helper(r: &mut Rng, k: usize, all: &mut String) {
    let mut t = Text::new(&format!("func @helper{k}(v0: ptr, v1: ptr, v2: i64) -> i64 noinline"), 3);
    let at = 8 * r.below(FIELDS);
    let old = t.put(format!("load.i64 v0 + {} align 8", 32 + at));
    let new = t.mixed(r, &[old, 2]);
    match r.below(5) {
        0 => {
            let other = t.put("load.ptr v0 + 24 align 8".into());
            let now = t.put("load.ptr v0 + 0 align 8".into());
            t.act(format!("store v{other}, v0 + 0 align 8"));
            t.act(format!("store v{now}, v0 + 24 align 8"));
        }
        1 => t.act(format!("store v{new}, v0 + {} align 8", 32 + at)),
        2 => {
            let long = t.number([32, 64][r.below(2)]);
            t.act(format!("store v{long}, v0 + 8 align 8"));
        }
        3 => t.act(format!("store v{new}, v1 + {} align 8", 8 * r.below(8))),
        _ => {}
    }
    t.act(format!("ret v{new}"));
    t.end(all);
}

fn arm(r: &mut Rng, t: &mut Text, known: &[usize], state: &[usize], spoils: bool, shared: Option<usize>, turn: &dyn Fn(&[usize]) -> String) {
    let mut have: Vec<usize> = known.iter().chain(state).copied().collect();
    let mut state = state.to_vec();
    for _ in 0..1 + r.below(3) {
        match r.below(if spoils { 9 } else { 6 }) {
            0 | 1 => {
                let x = t.mixed(r, &have);
                have.push(x);
                let k = r.below(state.len());
                state[k] = x;
            }
            2 => t.act(format!("store v{}, v1 + {} align 8", have[r.below(have.len())], 8 * r.below(8))),
            3 => {
                let x = t.put(format!("load.i64 v1 + {} align 8", 8 * r.below(8)));
                have.push(x);
            }
            4 => {
                let (a, b, c) = (t.block(), t.block(), t.block());
                let asks = t.put(format!("cmp.{} v{}, v{}", ["ult", "eq", "slt"][r.below(3)], have[r.below(have.len())], have[r.below(have.len())]));
                t.act(format!("br v{asks}, b{a}, b{b}"));
                t.open(a, 0);
                let x = if spoils { t.put(format!("call @helper{}(v0, v1, v{})", r.below(HELPERS), have[r.below(have.len())])) } else { t.mixed(r, &have) };
                t.act(format!("jump b{c}(v{x})"));
                t.open(b, 0);
                if r.below(2) == 0 {
                    t.act(turn(&state));
                } else {
                    let y = t.mixed(r, &have);
                    t.act(format!("jump b{c}(v{y})"));
                }
                let x = t.open(c, 1)[0];
                have.push(x);
                let k = r.below(state.len());
                state[k] = x;
            }
            5 | 6 => {
                let (inner, out) = (t.block(), t.block());
                let (zero, one, few) = (t.number(0), t.number(1), t.number(1 + r.below(4) as i64));
                t.act(format!("jump b{inner}(v{zero}, v{})", have[r.below(have.len())]));
                let of = t.open(inner, 2);
                let with = [of[1], have[r.below(have.len())]];
                let x = if spoils { t.put(format!("call @helper{}(v0, v1, v{})", r.below(HELPERS), of[1])) } else { t.mixed(r, &with) };
                let i = t.put(format!("add v{}, v{one}", of[0]));
                let more = t.put(format!("cmp.ult v{i}, v{few}"));
                t.act(format!("br v{more}, b{inner}(v{i}, v{x}), b{out}(v{x})"));
                have.push(t.open(out, 1)[0]);
            }
            7 => {
                let x = t.put(format!("call @helper{}(v0, v1, v{})", r.below(HELPERS), have[r.below(have.len())]));
                have.push(x);
            }
            _ => t.act(format!("store v{}, v0 + {} align 8", have[r.below(have.len())], 32 + 8 * r.below(FIELDS))),
        }
    }
    let k = r.below(state.len());
    state[k] = have[r.below(have.len())];
    match shared {
        Some(b) => t.act(format!("jump b{b}({})", args(&state))),
        None => t.act(turn(&state)),
    }
}

fn program(r: &mut Rng) -> String {
    let mut all = String::new();
    (0..HELPERS).for_each(|k| helper(r, k, &mut all));
    let noalias = ["", " noalias"][r.below(2)];
    let mut t = Text::new(&format!("func @run(v0: ptr nonnull, v1: ptr{noalias} nonnull, v2: i64) -> i64 noinline"), 3);
    let carried = 1 + r.below(7);
    let (head, over) = (t.block(), t.block());
    let (zero, one, mask, turns) = (t.number(0), t.number(1), t.number([7, 15][r.below(2)]), t.number(50));
    let first: Vec<usize> = [zero, zero].into_iter().chain((0..carried).map(|k| [2, one, zero][k % 3])).collect();
    t.act(format!("jump b{head}({})", args(&first)));
    let of = t.open(head, carried + 2);
    let (pc, turn, state) = (of[0], of[1], &of[2..]);
    let code = t.put("load.ptr v0 + 0 align 8".into());
    let long = t.put("load.i64 v0 + 8 align 8".into());
    let mut fields: Vec<usize> = (0..r.below(FIELDS + 1)).map(|k| t.put(format!("load.i64 v0 + {} align 8", 32 + 8 * k))).collect();
    if r.below(2) == 0 {
        let row = [t.mixed(r, &[state[0], one]), state[r.below(carried)]][r.below(2)];
        let low = t.number(FIELDS as i64 - 1);
        let k = t.put(format!("and v{row}, v{low}"));
        let place = t.put(format!("addr v0 + v{k}*8 + 32"));
        fields.push(t.put(format!("load.i64 v{place} + 0 align 8")));
    }
    let below = t.put(format!("sub v{long}, v{one}"));
    let at = t.put(format!("and v{pc}, v{below}"));
    let inside = t.put(format!("cmp.ult v{at}, v{long}"));
    t.act(format!("check.bounds v{inside}"));
    let place = t.put(format!("addr v{code} + v{at}*1"));
    let op = t.put(format!("load.i8 v{place} + 0 align 1"));
    let wide = t.put(format!("zext.i64 v{op}"));
    let low = t.put(format!("and v{wide}, v{mask}"));
    let goes = t.put(format!("cmp.ult v{turn}, v{turns}"));
    let which = t.put(format!("select v{goes}, v{low}, v{mask}"));
    let next = t.put(format!("add v{at}, v{one}"));
    let later = t.put(format!("add v{turn}, v{one}"));
    let arms: Vec<usize> = (0..6).map(|_| t.block()).collect();
    let shared = t.block();
    let list = arms.iter().enumerate().map(|(k, b)| format!("{k}: b{b}")).collect::<Vec<_>>().join(", ");
    t.act(format!("switch v{which} [{list}, else b{over}]"));
    let mut known = vec![pc, at, wide, next, one];
    known.extend(&fields);
    let jumps = r.below(3) == 0;
    let goes_on = |s: &[usize]| format!("jump b{head}(v{}, v{later}, {})", if jumps { s[0] } else { next }, args(s));
    let spoiling = r.below(4);
    let sharing = r.below(5);
    for (k, b) in arms.iter().enumerate() {
        t.open(*b, 0);
        arm(r, &mut t, &known, state, k < spoiling, (k % 5 < sharing).then_some(shared), &goes_on);
    }
    let of = t.open(shared, carried);
    let x = t.mixed(r, &[of[0], at, wide, next]);
    if r.below(2) == 0 {
        t.act(format!("store v{x}, v1 + 8 align 8"));
    }
    let mut now = of.clone();
    now[r.below(carried)] = x;
    t.act(goes_on(&now));
    t.open(over, 0);
    let (last, back) = (t.block(), t.block());
    let more = t.put(format!("cmp.ult v{turn}, v{turns}"));
    t.act(format!("br v{more}, b{back}, b{last}"));
    t.open(back, 0);
    t.act(goes_on(state));
    t.open(last, 0);
    let mut sum = zero;
    for v in state {
        let twice = t.put(format!("add v{sum}, v{sum}"));
        sum = t.put(format!("xor v{twice}, v{v}"));
    }
    t.act(format!("ret v{sum}"));
    t.end(&mut all);
    all.push_str(
        "func @main(v0: ptr) -> i64 export {
b0:
  v1 = addr v0 + 256
  v2 = addr v0 + 320
  v3 = addr v0 + 512
  v4 = iconst.i64 64
  store v1, v0 + 0 align 8
  store v4, v0 + 8 align 8
  store v2, v0 + 24 align 8
  v5 = load.i64 v0 + 40 align 8
  v6 = call @run(v0, v3, v5)
  v7 = iconst.i64 0
  store v7, v0 + 0 align 8
  store v7, v0 + 24 align 8
  ret v6
}
",
    );
    all
}

#[test]
fn loops_that_dispatch_reload_what_their_rare_ways_change() {
    let setting = |name: &str, default: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default);
    let first = setting("DREAM_FUZZ_FROM", 0);
    for seed in first..first + setting("DREAM_FUZZ", 300) {
        let r = &mut Rng::new(seed);
        let text = program(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 16 == 0 {
            valid(&m);
        }
        let mem: Vec<u8> = (0..1024).map(|_| r.below(256) as u8).collect();
        let entry = m.find("main").unwrap();
        let case = Case { module: m.clone(), entry, mem: mem.clone() };
        check_transform(&case, &|m| _ = dream_opt::optimize(m, &options())).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let mut quick = m.clone();
        dream_opt::optimize(&mut quick, &options());
        for m in [m, quick] {
            agree(m, entry, mem.clone()).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        }
    }
}

#[test]
#[cfg(target_arch = "x86_64")]
fn what_a_loop_only_carries_is_stored_where_it_changes() {
    let mut stores = 0;
    for seed in [4, 34, 37, 71] {
        let m = parse_module(&program(&mut Rng::new(seed))).unwrap();
        let code = common::compile_all(&m, dream_cpu::Cpu::baseline(), 0)[m.find("run").unwrap().0 as usize].clone().unwrap();
        stores += code.bytes.windows(4).filter(|w| w[0] & 0xf8 == 0x48 && w[1] == 0x89 && matches!(w[2] & 0xc7, 0x44 | 0x04) && w[3] == 0x24).count();
    }
    assert!(stores <= 32, "{stores} stores to the frame");
}

#[cfg(target_arch = "x86_64")]
fn steps(arms: usize, all_go_elsewhere: bool, seed: u64) -> String {
    let r = &mut Rng::new(seed);
    let mut t = Text::new("func @run(v0: ptr, v1: ptr) -> i64 noinline", 2);
    let (zero, one) = (t.number(0), t.number(1));
    let (head, over) = (t.block(), t.block());
    let all: Vec<usize> = (0..arms).map(|_| t.block()).collect();
    t.act(format!("jump b{head}(v{zero})"));
    let pc = t.open(head, 1)[0];
    let place = t.put(format!("addr v0 + v{pc}*8"));
    let op = t.put(format!("load.i64 v{place} + 0 align 8"));
    let next = t.put(format!("add v{pc}, v{one}"));
    let list = all.iter().enumerate().map(|(k, b)| format!("{k}: b{b}")).collect::<Vec<_>>().join(", ");
    t.act(format!("switch v{op} [{list}, else b{over}]"));
    for (k, b) in all.iter().enumerate() {
        t.open(*b, 0);
        let mut x = t.put(format!("load.i64 v1 + {} align 8", 8 * k));
        for _ in 0..1 + r.below(4) {
            let n = t.number([5, 300, 0x12345678][r.below(3)] + k as i64);
            x = t.put(format!("{} v{x}, v{n}", ["add", "xor", "mul"][r.below(3)]));
        }
        t.act(format!("store v{x}, v1 + {} align 8", 8 * k));
        if k % 4 == 3 {
            let (goes, stays) = (t.block(), t.block());
            let asks = t.put(format!("cmp.slt v{x}, v{zero}"));
            t.act(format!("br v{asks}, b{goes}, b{stays}"));
            t.open(goes, 0);
            let by = t.put("load.i64 v1 + 800 align 8".into());
            let to = t.put(format!("add v{next}, v{by}"));
            t.act(format!("jump b{head}(v{to})"));
            t.open(stays, 0);
        }
        let to = if all_go_elsewhere { t.put(format!("load.i64 v1 + {} align 8", 808 + 8 * k)) } else { next };
        t.act(format!("jump b{head}(v{to})"));
    }
    t.open(over, 0);
    t.act(format!("ret v{pc}"));
    let mut text = String::new();
    t.end(&mut text);
    text
}

#[test]
#[cfg(target_arch = "x86_64")]
fn the_jumps_of_a_loop_that_dispatches_lie_apart_wherever_its_arms_end() {
    for (arms, all_go_elsewhere, seed) in [(12, false), (12, true), (40, false)].into_iter().flat_map(|(a, all)| (0..24).map(move |s| (a, all, s))) {
        let m = parse_module(&steps(arms, all_go_elsewhere, seed)).unwrap();
        let code = common::compile_all(&m, dream_cpu::Cpu::baseline(), 0)[m.find("run").unwrap().0 as usize].clone().unwrap();
        assert!(code.align_log2 >= 4);
        let through_table = |r: &&dream_obj::Reloc| code.bytes[r.offset as usize - 3..][..2] == [0xff, 0x24];
        let kinds: Vec<u32> = code.relocs.iter().filter(through_table).map(|r| (r.offset + 3) / 4 % 4).collect();
        let of = |kind: u32| kinds.iter().filter(|k| **k == kind).count();
        let tests = arms / 4;
        let told = format!("{arms} arms, seed {seed}: {kinds:?}");
        assert_eq!(kinds.len(), arms + tests + 1, "each way has a jump of its own: {told}");
        assert!(kinds.windows(2).all(|w| w[0] != w[1] || w[0] == 0 && !all_go_elsewhere), "neighbours are told apart: {told}");
        if all_go_elsewhere {
            assert!((0..4).all(|k| of(k) > 0), "no kind means anything here: {told}");
        } else {
            assert!((tests..=tests + 1).contains(&of(0)), "those that go elsewhere are told by the first kind: {told}");
        }
    }
}

#[test]
#[cfg(target_arch = "x86_64")]
fn the_arms_of_a_loop_that_dispatches_start_where_a_line_does() {
    for seed in 0..24 {
        let starts = |more: &str| {
            let m = parse_module(&steps(16, false, seed).replacen("noinline", more, 1)).unwrap();
            let code = common::compile_all(&m, dream_cpu::Cpu::baseline(), 0)[m.find("run").unwrap().0 as usize].clone().unwrap();
            let starts: std::collections::BTreeSet<u32> = code.rodata_relocs.iter().map(|r| if let dream_obj::RelocTarget::Code(at) = r.target { at } else { unreachable!() }).collect();
            (starts.len(), starts.iter().filter(|s| **s % 64 == 0).count(), code.align_log2)
        };
        let (all, on_a_line, align) = starts("noinline");
        assert!(all >= 16 && on_a_line >= 16 && align == 6, "seed {seed}: {on_a_line} of {all}, the function at multiples of {}", 1 << align);
        let (all, on_a_line, align) = starts("noinline small");
        assert!(on_a_line < all / 2 && align < 6, "seed {seed}, small: {on_a_line} of {all}, the function at multiples of {}", 1 << align);
    }
}
