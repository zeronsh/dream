#![cfg(any(all(target_arch = "x86_64", target_os = "linux"), all(target_arch = "aarch64", any(target_os = "linux", target_os = "macos"))))]

mod common;
use common::{agree, valid};
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
#[cfg(target_arch = "x86_64")]
use dream_codegen::{Ctx, compile};
use std::fmt::Write;

struct Text {
    text: String,
    next: usize,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, "  v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn fresh(&mut self) -> usize {
        self.next += 1;
        self.next - 1
    }
}

fn names(of: &[usize]) -> String {
    of.iter().map(|v| format!("v{v}")).collect::<Vec<_>>().join(", ")
}
fn typed(of: &[usize], floats: usize) -> String {
    of.iter().enumerate().map(|(i, v)| format!("v{v}: {}", if i < floats { "f64" } else { "i64" })).collect::<Vec<_>>().join(", ")
}

struct Values {
    fixed: Vec<usize>,
    sums: Vec<usize>,
    floats: usize,
}
impl Values {
    fn change(&mut self, r: &mut Rng, t: &mut Text, times: usize) {
        for _ in 0..times {
            let k = r.below(self.sums.len());
            let (float, x) = (k < self.floats, self.sums[k]);
            let y = match r.below(3) {
                0 => {
                    let of: Vec<usize> = (0..self.sums.len()).filter(|i| (*i < self.floats) == float).collect();
                    self.sums[of[r.below(of.len())]]
                }
                _ if float => {
                    let y = self.fixed[r.below(self.fixed.len())];
                    let masked = t.put("iconst.i64 1023".into());
                    let y = t.put(format!("and v{y}, v{masked}"));
                    t.put(format!("sitofp.f64 v{y}"))
                }
                _ => self.fixed[r.below(self.fixed.len())],
            };
            let op = if float { ["fadd", "fsub"][r.below(2)] } else { ["add", "xor", "sub", "mul"][r.below(4)] };
            self.sums[k] = t.put(format!("{op} v{x}, v{y}"));
        }
    }
}

fn crowded_loop(r: &mut Rng) -> String {
    let mut t = Text { text: "func @main(v0: ptr) -> i64 export {\nb0:\n".into(), next: 1 };
    let floats = [0, 0, 3, 12, 18][r.below(5)];
    let fixed: Vec<usize> = (0..3 + r.below(16)).map(|i| t.put(format!("load.i64 v0 + {} align 8", 8 * i))).collect();
    let start: Vec<usize> = (0..floats + 3 + r.below(14)).map(|i| if i < floats { t.put(format!("fconst.f64 {:#018x}", (i as f64).to_bits())) } else { fixed[i % fixed.len()] }).collect();
    let (zero, one, turns) = (t.put("iconst.i64 0".into()), t.put("iconst.i64 1".into()), t.put(format!("iconst.i64 {}", 1 + r.below(40))));
    let nested = r.below(3) == 0;
    let (outer, held) = (t.fresh(), start.iter().map(|_| t.fresh()).collect::<Vec<_>>());
    if nested {
        writeln!(t.text, "  jump b1(v{zero}, {})\nb1(v{outer}: i64, {}):", names(&start), typed(&held, floats)).unwrap();
    }
    let entered = if nested { &held } else { &start };
    let (i, sums) = (t.fresh(), start.iter().map(|_| t.fresh()).collect::<Vec<_>>());
    writeln!(t.text, "  jump b2(v{zero}, {})\nb2(v{i}: i64, {}):", names(entered), typed(&sums, floats)).unwrap();
    let mut values = Values { fixed, sums, floats };
    let arms = r.below(4);
    let calls = r.below(6) == 0;
    for k in 0..arms {
        let times = r.below(6);
        values.change(r, &mut t, times);
        let mask = t.put(format!("iconst.i64 {}", [1, 3, 7, 15][r.below(4)]));
        let x = if r.below(2) == 0 { i } else { values.fixed[r.below(values.fixed.len())] };
        let x = t.put(format!("and v{x}, v{mask}"));
        let on = t.put(format!("cmp.{} v{x}, v{zero}", ["eq", "ne"][r.below(2)]));
        let (arm, join) = (10 + 2 * k, 11 + 2 * k);
        let hint = ["", " likely", " unlikely"][r.below(3)];
        writeln!(t.text, "  br v{on}, b{arm}, b{join}({}){hint}\nb{arm}:", names(&values.sums)).unwrap();
        let had = values.sums.clone();
        let times = 1 + r.below(8);
        values.change(r, &mut t, times);
        if calls {
            let k = floats + r.below(had.len() - floats);
            values.sums[k] = t.put(format!("call @other(v{})", values.sums[k]));
        }
        let joined: Vec<usize> = had.iter().map(|_| t.fresh()).collect();
        writeln!(t.text, "  jump b{join}({})\nb{join}({}):", names(&values.sums), typed(&joined, floats)).unwrap();
        values.sums = joined;
    }
    let times = 1 + r.below(12);
    values.change(r, &mut t, times);
    let next = t.put(format!("add v{i}, v{one}"));
    let more = t.put(format!("cmp.ult v{next}, v{turns}"));
    writeln!(t.text, "  br v{more}, b2(v{next}, {}), b3\nb3:", names(&values.sums)).unwrap();
    if nested {
        let next = t.put(format!("add v{outer}, v{one}"));
        let three = t.put("iconst.i64 3".into());
        let more = t.put(format!("cmp.ult v{next}, v{three}"));
        writeln!(t.text, "  br v{more}, b1(v{next}, {}), b4\nb4:", names(&values.sums)).unwrap();
    }
    for (k, v) in values.sums.iter().enumerate() {
        writeln!(t.text, "  store v{v}, v0 + {} align 8", 256 + 8 * k).unwrap();
    }
    let last = t.put(format!("add v{}, v{i}", values.sums[values.sums.len() - 1]));
    let all = values.fixed.iter().fold(last, |sum, v| t.put(format!("xor v{sum}, v{v}")));
    let other = "func @other(v0: i64) -> i64 {\nb0:\n  v1 = iconst.i64 7\n  v2 = mul v0, v1\n  ret v2\n}\n";
    format!("{}  ret v{all}\n}}\n{}", t.text, if t.text.contains("@other") { other } else { "" })
}

#[test]
fn loops_with_more_values_than_registers_mean_the_same() {
    let count = std::env::var("DREAM_FUZZ").ok().and_then(|s| s.parse().ok()).unwrap_or(400);
    let first: u64 = std::env::var("DREAM_FUZZ_FROM").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    for seed in first..first + count {
        let r = &mut Rng::new(seed);
        let text = crowded_loop(r);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        dream_ir::verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let mem = (0..1024).map(|_| r.below(256) as u8).collect();
        let id = m.find("main").unwrap();
        agree(m.clone(), id, mem).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        if seed % 40 == 0 {
            valid(&m);
        }
    }
}

#[cfg(target_arch = "x86_64")]
fn loop_with_arms(each_turn: usize, arms: [usize; 2], held: &str, likely: &str, later: bool) -> Vec<u8> {
    let mut t = Text { text: "func @main(v0: ptr, v1: i64) -> i64 {\nb0:\n".into(), next: 2 };
    let load = |t: &mut Text, ty: &str, k: usize| t.put(format!("load.{ty} v0 + {} align 8", 8 * k));
    let often: Vec<usize> = (0..each_turn).map(|k| load(&mut t, "i64", k)).collect();
    let of_arms = [0, 1].map(|arm| (0..arms[arm]).map(|k| load(&mut t, held, 20 + 20 * arm + k)).collect::<Vec<usize>>());
    let zero = t.put("iconst.i64 0".into());
    let (i, sum, joined) = (t.fresh(), t.fresh(), t.fresh());
    writeln!(t.text, "  jump b1(v{zero}, v{zero})\nb1(v{i}: i64, v{sum}: i64):").unwrap();
    let fold = |t: &mut Text, from: usize, of: &[usize]| of.iter().enumerate().fold(from, |x, (k, v)| t.put(format!("{} v{x}, v{v}", ["mul", "xor"][k % 2])));
    let at = t.put(format!("addr v0 + v{i} * 8 + 400"));
    let x = t.put(format!("load.i64 v{at} + 0 align 8"));
    let on = t.put(format!("cmp.eq v{x}, v{zero}"));
    writeln!(t.text, "  br v{on}, b2, b3{likely}").unwrap();
    let after = if later { of_arms.concat() } else { vec![] };
    for (arm, values) in of_arms.into_iter().enumerate() {
        writeln!(t.text, "b{}:", 2 + arm).unwrap();
        let read = |t: &mut Text, v: usize| if held == "ptr" { t.put(format!("load.i64 v{v} + 0 align 8")) } else { v };
        let values: Vec<usize> = values.into_iter().map(|v| read(&mut t, v)).collect();
        let more = fold(&mut t, sum, &values);
        writeln!(t.text, "  jump b4(v{more})").unwrap();
    }
    writeln!(t.text, "b4(v{joined}: i64):").unwrap();
    let new = fold(&mut t, joined, &often);
    let one = t.put("iconst.i64 1".into());
    let next = t.put(format!("add v{i}, v{one}"));
    let on = t.put(format!("cmp.ult v{next}, v1"));
    writeln!(t.text, "  br v{on}, b1(v{next}, v{new}), b5\nb5:").unwrap();
    let after: Vec<usize> = after.into_iter().map(|v| if held == "ptr" { t.put(format!("ptrtoint.i64 v{v}")) } else { v }).collect();
    let new = fold(&mut t, new, &after);
    writeln!(t.text, "  ret v{new}\n}}").unwrap();
    let m = parse_module(&t.text).unwrap_or_else(|e| panic!("{e}\n{}", t.text));
    let id = m.find("main").unwrap();
    compile(&m, id, m.bodies[id].as_ref().unwrap(), &Ctx { check: true, ..Ctx::default() }).bytes
}

#[cfg(target_arch = "x86_64")]
fn on_the_stack(code: &[u8], ops: &[u8]) -> usize {
    code.windows(3).filter(|w| ops.contains(&w[0]) && w[1] & 7 == 4 && w[1] >> 6 < 3 && w[2] == 0x24).count()
}

#[cfg(target_arch = "x86_64")]
#[test]
fn what_each_turn_needs_stays_in_registers() {
    const SELDOM: usize = 9;
    let code = loop_with_arms(9, [SELDOM, 0], "i64", " unlikely", false);
    let end = code.windows(3).position(|w| w == [0x48, 0x83, 0xc4]).unwrap();
    let read = [0x33, 0x3b, 0xaf];
    assert_eq!(on_the_stack(&code[..end], &read), 0, "{code:02x?}");
    assert!(on_the_stack(&code[end..], &read) >= SELDOM - 1, "{code:02x?}");
}

#[cfg(target_arch = "x86_64")]
#[test]
fn what_only_one_way_reads_is_not_fetched_on_the_other() {
    const ROOM: usize = 6;
    for (each_turn, more) in [3, 6].into_iter().flat_map(|a| (1..10).map(move |b| (a, b))) {
        let code = loop_with_arms(each_turn, [ROOM + more; 2], "ptr", "", false);
        let fetched = on_the_stack(&code, &[0x8b]);
        assert!(fetched <= 2 * more + 1, "{each_turn} {more}: {fetched} fetches {code:02x?}");
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn what_is_read_behind_a_loop_is_not_fetched_for_that_in_each_turn() {
    for (each_turn, arm) in (2..8).flat_map(|a| (8..14).map(move |b| (a, b))) {
        let fetches = |later: bool| {
            let code = loop_with_arms(each_turn, [arm; 2], "ptr", "", later);
            let far = |w: &[u8]| w[0] == 0x0f && w[1] & 0xf0 == 0x80 && w[4..] == [0xff, 0xff] || w[0] == 0xe9 && w[3..5] == [0xff, 0xff];
            let goes_back = |w: &[u8]| far(w) || (w[0] & 0xf0 == 0x70 || w[0] == 0xeb) && w[1] >= 0x80;
            let again = code.windows(6).rposition(goes_back).unwrap();
            on_the_stack(&code[..again], &[0x8b])
        };
        assert_eq!(fetches(true), fetches(false), "{each_turn} {arm}");
    }
}

#[cfg(target_arch = "x86_64")]
#[test]
fn a_block_that_stores_a_value_keeps_it_where_ways_out_of_a_loop_fetch_it() {
    let m = parse_module(include_str!("stored_twice.ir")).unwrap();
    for cpu in dream_cpu::Cpu::all(dream_cpu::Arch::X64).filter(|c| common::fits(c, &m)) {
        for withheld in 0..7 {
            assert!(common::compile_all(&m, cpu, withheld).iter().any(Option::is_some), "{} without {withheld} registers", cpu.name);
        }
    }
}
