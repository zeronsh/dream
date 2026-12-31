#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

mod common;
use common::{compile_all, fits, follow, varied_code};
use dream_cpu::{Cpu, Feature};
use dream_follow::Told;
use dream_interp::diff::{Campaign, means_the_same_here};
use dream_interp::fuzz::{Family, Machine, generate_for};
use dream_ir::Module;
use dream_ir::parse::parse_module;
use dream_obj::{Arch, Code};
use dream_x64::{Alu, Reg};
use dream_x64::decode::{Arg, Op, decode};
use std::cell::RefCell;
use std::fmt::Write;
use std::sync::{Mutex, Once};

type Test<'a> = &'a (dyn Fn(&Module, &[Option<Code>], &'static Cpu) + Sync);

fn draws_what_this_machine_has() -> bool {
    std::env::var_os("FUZZ_HERE").is_some()
}
fn draws_the_same_everywhere() {
    static CHOSEN: Once = Once::new();
    if !draws_what_this_machine_has() {
        CHOSEN.call_once(|| generate_for(Machine { family: Family::X64, digests: true, newer: true, sha512: false }));
    }
}

fn each_code(campaign: Campaign, optimize: bool, test: Test) {
    draws_the_same_everywhere();
    campaign.expect_clean(&|c| {
        if !means_the_same_here(&c.module) {
            return Ok(());
        }
        let mut m = c.module.clone();
        if optimize {
            _ = dream_opt::optimize(&mut m, &common::options());
        }
        for mixed in [false, true] {
            let (code, cpu) = varied_code(&m, mixed);
            let mut m = m.clone();
            if mixed {
                m.decls.iter_mut().for_each(|d| d.given.clear());
            }
            test(&m, &code, cpu);
        }
        Ok(())
    });
}

fn setting(name: &str) -> Option<u64> {
    std::env::var(name).ok().map(|s| s.parse().unwrap())
}

const VISITS: usize = 5;

fn all_followed(campaign: fn(u64, u64) -> Campaign, count: u64, undecided: [usize; 2]) {
    let is_usual = setting("FUZZ_FIRST").is_none() && setting("FUZZ_COUNT").is_none() && std::env::var_os("FUZZ_CPU").is_none() && !draws_what_this_machine_has();
    for (optimize, undecided) in [(false, undecided[0]), (true, undecided[1])] {
        let told = Mutex::new(Told::default());
        each_code(campaign(setting("FUZZ_FIRST").unwrap_or(0), setting("FUZZ_COUNT").unwrap_or(count)), optimize, &|m, code, cpu| {
            let t = follow(m, code, cpu, false);
            let mut told = told.lock().unwrap();
            told.followed += t.followed;
            told.places += t.places;
            told.visits += t.visits;
            t.not.into_iter().for_each(|(why, ids)| told.not.entry(why).or_default().extend(ids));
        });
        let told = told.into_inner().unwrap();
        let not: Vec<(&String, usize)> = told.not.iter().map(|(why, ids)| (why, ids.len())).collect();
        println!("{} followed, {} visits of {} places, not: {not:?}", told.followed, told.visits, told.places);
        assert!(told.visits <= VISITS * told.places, "{} visits of {} places: following became slower", told.visits, told.places);
        let found: usize = not.iter().map(|n| n.1).sum();
        assert!(!is_usual || found == undecided, "{found} functions are left undecided, and {undecided} is written here; the number may only fall: {not:?}");
    }
}

#[test]
fn random_programs() {
    all_followed(Campaign::new, 1000, [0, 1]);
}
#[test]
fn loop_kernels() {
    all_followed(Campaign::kernels, 1000, [0, 0]);
}
#[test]
fn edge_cases() {
    all_followed(Campaign::edges, 1000, [0, 0]);
}
#[test]
fn rings() {
    all_followed(Campaign::rings, 1000, [0, 0]);
}
#[test]
fn corners() {
    all_followed(Campaign::corners, 1000, [3, 3]);
}
#[test]
fn guarded_programs() {
    all_followed(Campaign::guarded, 1000, [0, 0]);
}
#[test]
fn tangled_programs() {
    all_followed(Campaign::tangles, 400, [0, 0]);
}
#[test]
fn native_programs() {
    all_followed(Campaign::native, 1000, [1, 1]);
}

#[test]
fn right_programs_that_once_were_called_wrong() {
    draws_the_same_everywhere();
    for (campaign, optimize) in [(Campaign::new(3617, 1), false), (Campaign::new(7410570, 1), true), (Campaign::native(7414485, 1), false), (Campaign::native(7610203, 1), false), (Campaign::new(7620155, 1), true), (Campaign::corners(412303002, 1), false), (Campaign::corners(412303218, 1), false), (Campaign::corners(412304802, 1), false), (Campaign::corners(412305374, 1), false), (Campaign::corners(412305688, 1), false)] {
        let mut m = campaign.case(campaign.first).module;
        if optimize {
            _ = dream_opt::optimize(&mut m, &common::options());
        }
        Cpu::all(Arch::X64).filter(|c| fits(c, &m)).for_each(|c| _ = compile_all(&m, c, 0));
    }
}

fn is_kept_within(text: &str, by: &[Feature]) -> Vec<(&'static str, bool)> {
    let m = parse_module(text).unwrap();
    let is_kept = |cpu| {
        let told = follow(&m, &compile_all(&m, cpu, 0), cpu, false);
        told.not.is_empty() && told.followed == 1
    };
    Cpu::all(Arch::X64).filter(|c| fits(c, &m) && by.iter().all(|f| c.features.has(*f))).map(|c| (c.name, is_kept(c))).collect()
}

#[test]
fn a_remainder_clears_what_nobody_has_said_of_the_number_it_masks() {
    for (ty, odd) in [("i8", 7), ("i16", 255)] {
        let text = format!("func @f(v0: {ty}, v1: {ty}, v2: {ty}, v3: i64) -> i64 export {{\nb0:\n  v4 = iconst.{ty} {odd}\n  v5 = and v1, v4\n  v6 = iconst.{ty} 1\n  v7 = or v5, v6\n  v8 = urem v0, v7\n  v9 = and v2, v8\n  v10 = zext.i64 v9\n  v11 = xor v3, v10\n  ret v11\n}}\n");
        let kept = is_kept_within(&text, &[]);
        assert!(!kept.is_empty() && kept.iter().all(|c| c.1), "{ty}: {kept:?}");
    }
}
#[test]
fn the_smaller_of_two_lengths_keeps_a_copy_within_its_place() {
    let copy = |most: u32| format!("func @f(v0: ptr, v1: i64) -> i64 export {{\n  slot s0 32 align 16\nb0:\n  v2 = iconst.i64 {most}\n  v3 = umin v1, v2\n  v4 = slotaddr s0+16\n  memmove v4, v0, v3 align 1\n  v5 = load.i64 v4 + 0 align 1\n  ret v5\n}}\n");
    let (short, long) = (is_kept_within(&copy(15), &[]), is_kept_within(&copy(63), &[]));
    assert!(short.iter().all(|c| c.1), "{short:?}");
    assert!(long.iter().all(|c| !c.1), "{long:?}");
}
#[test]
fn an_atomic_that_the_program_puts_past_its_place_is_its_own_matter() {
    let calls = (2..12).map(|n| format!("  v{n} = call @g(v{})\n", n - 1)).collect::<String>();
    let sum = (3..12).map(|n| format!("  v{} = add v{}, v{n}\n", n + 20, if n == 3 { 2 } else { n + 19 })).collect::<String>();
    let past = |how: &str, by: i64| {
        format!("declare @g(i64) -> i64\nfunc @f(v0: ptr, v1: i64) -> i64 export {{\n  slot s0 48 align 16\nb0:\n{calls}  v12 = slotaddr s0+0\n  store v1, v12 + 0\n  v13 = iconst.i64 0\n  v14 = cmp.eq v1, v13\n  br v14, b1, b2\nb1:\n  v15 = slotaddr s0+{by}\n  {how}\n  ret v16\nb2:\n{sum}  ret v31\n}}\n")
    };
    for how in ["v16 = load.i64 v15 + 0", "v16 = aload.i64 v15 relaxed", "v16 = armw.add v15, v1 seqcst", "v16, v17 = cmpxchg v15, v13, v1 seqcst"] {
        for by in (48..160).step_by(8) {
            let m = parse_module(&past(how, by)).unwrap();
            for cpu in Cpu::all(Arch::X64) {
                let told = follow(&m, &compile_all(&m, cpu, 0), cpu, false);
                assert!(told.wrong.is_empty(), "{how}, {by}, {}: {:?}", cpu.name, told.wrong);
            }
        }
    }
}
#[test]
fn a_store_by_a_mask_reaches_as_far_as_the_mask_can() {
    let store = |lanes: usize| {
        let mask = format!("{}{}", "ffffffff".repeat(lanes), "00000000".repeat(8 - lanes));
        format!("func @f(v0: i32x8, v1: i32x8) -> i64 export {{\n  slot s0 32 align 16\nb0:\n  v2 = vconst.i32x8 x{mask}\n  v3 = cmp.ugt v0, v1\n  v5 = and v3, v2\n  v6 = slotaddr s0+24\n  maskstore v0, v5, v6 + 0 align 1\n  v7 = load.i64 v6 + 0 align 1\n  ret v7\n}}\n")
    };
    let by = [Feature::Avx512f, Feature::Avx512vl];
    let (two, six) = (is_kept_within(&store(2), &by), is_kept_within(&store(6), &by));
    assert!(!two.is_empty() && two.iter().all(|c| c.1), "{two:?}");
    assert!(six.iter().all(|c| !c.1), "{six:?}");
}

fn nested_loops(depth: usize) -> Module {
    let mut t = format!("func @f(v0: i32) -> i32 export {{\nb0:\n  v1 = iconst.i32 0\n  v2 = iconst.i32 1\n  jump b1(v1, v0)\n");
    for k in 0..depth {
        let (v, x, b) = (10 * (k + 1), 10 * (k + 1), k + 1);
        writeln!(t, "b{b}(v{v}: i32, v{}: i32):\n  v{} = cmp.ult v{v}, v0\n  br v{}, b{}, b{}", x + 1, x + 2, x + 2, 100 + b, 200 + b).unwrap();
        let inner = if k + 1 < depth { format!("jump b{}(v1, v{})", b + 1, x + 3) } else { format!("jump b{}(v{})", 300 + b, x + 3) };
        writeln!(t, "b{}:\n  v{} = xor v{}, v{v}\n  {inner}", 100 + b, x + 3, x + 1).unwrap();
        writeln!(t, "b{}(v{}: i32):\n  v{} = add v{v}, v2\n  jump b{b}(v{}, v{})", 300 + b, x + 4, x + 5, x + 5, x + 4).unwrap();
        writeln!(t, "b{}:\n  {}", 200 + b, if k == 0 { format!("ret v{}", x + 1) } else { format!("jump b{}(v{})", 300 + k, x + 1) }).unwrap();
    }
    parse_module(&(t + "}\n")).unwrap()
}
#[test]
fn a_loop_within_loops_is_not_walked_again_for_each_loop_around_it() {
    let visits = [12, 48].map(|depth| {
        let m = nested_loops(depth);
        let cpu = Cpu::named("x86-64-v3").unwrap();
        let told = follow(&m, &compile_all(&m, cpu, 0), cpu, false);
        println!("{depth} loops: {} visits of {} places", told.visits, told.places);
        told.visits
    });
    assert!(visits[1] <= 5 * visits[0], "{visits:?}");
}

const NOP: u8 = 0x90;

fn left_out(code: &Code, wanted: impl Fn(Op, &[(Arg, u8)]) -> bool) -> Vec<(u32, u32)> {
    let mut found = vec![];
    let mut at = 0;
    while (at as usize) < code.bytes.len() {
        let Ok(d) = decode(&code.bytes, at) else { break };
        if wanted(d.op, d.args()) {
            found.push((at, d.len));
        }
        at += d.len;
    }
    found
}

fn found_of(name: &str, at_least_of_1000: usize, damage: &(dyn Fn(&Code) -> Vec<Code> + Sync)) {
    let seen = Mutex::new((0, 0));
    for (campaign, optimize) in [(Campaign::new(0, 60), false), (Campaign::rings(0, 60), true), (Campaign::kernels(0, 60), true)] {
        each_code(campaign, optimize, &|m, code, cpu| {
            for (k, c) in code.iter().enumerate().filter_map(|(k, c)| Some((k, c.as_ref()?))) {
                for wrong in damage(c) {
                    let mut all = code.to_vec();
                    all[k] = Some(wrong);
                    let told = follow(m, &all, cpu, false);
                    let is_found = !told.wrong.is_empty() || !told.not.is_empty();
                    let mut seen = seen.lock().unwrap();
                    *seen = (seen.0 + is_found as usize, seen.1 + 1);
                }
            }
        });
    }
    let (found, all) = seen.into_inner().unwrap();
    println!("{name}: {found} of {all} found");
    assert!(all > 100, "{name}: only {all} mistakes were made");
    assert!(draws_what_this_machine_has() || found * 1000 >= all * at_least_of_1000, "{name}: {found} of {all} found");
}

fn without(c: &Code, places: Vec<(u32, u32)>) -> Vec<Code> {
    let one = |(at, len): (u32, u32)| {
        let mut c = c.clone();
        c.bytes[at as usize..(at + len) as usize].fill(NOP);
        c
    };
    places.into_iter().map(one).collect()
}

#[test]
fn a_save_or_restore_that_is_missing_is_found() {
    found_of("a push or pop", 1000, &|c| without(c, left_out(c, |o, a| matches!((o, a), (Op::Push | Op::Pop, [(Arg::R(_), _)])))));
}
fn over_what_is_kept(c: &Code) -> Vec<Code> {
    let grows = left_out(c, |o, a| matches!((o, a), (Op::Alu(Alu::Sub), [(Arg::R(Reg::RSP), _), (Arg::I(_), _)])));
    let Some((at, _)) = grows.first() else { return vec![] };
    let Ok(d) = decode(&c.bytes, *at) else { return vec![] };
    let [_, (Arg::I(room), _)] = d.args() else { return vec![] };
    let is_aligned = !left_out(c, |o, a| matches!((o, a), (Op::Alu(Alu::And), [(Arg::R(Reg::RSP), _), _]))).is_empty();
    let last = RefCell::new(None);
    left_out(c, |o, a| {
        if let (Op::Push, [(Arg::R(r), _)]) = (o, a) {
            last.replace(Some(*r));
        }
        false
    });
    let Some(last) = last.take().filter(|_| !is_aligned) else { return vec![] };
    let spills = left_out(c, |o, a| matches!((o, a), (Op::Mov, [(Arg::M(m), 8), (Arg::R(r), 8)]) if *r != last && m.base == Some(Reg::RSP) && m.index.is_none() && m.disp >= 128));
    let onto = |(at, len): (u32, u32)| {
        let mut c = c.clone();
        c.bytes[(at + len - 4) as usize..(at + len) as usize].copy_from_slice(&(*room as i32).to_le_bytes());
        c
    };
    spills.into_iter().filter(|(at, _)| at > &grows[0].0).map(onto).collect()
}
#[test]
fn a_spill_over_what_is_kept_for_the_caller_is_found() {
    found_of("a spill over a saved register", 1000, &over_what_is_kept);
}
#[test]
fn a_spill_over_what_is_kept_for_the_caller_is_found_beside_what_may_reach_past_a_slot() {
    let text = |more: &str| format!("func @top(v0: i64, v1: ptr) -> i64 export {{\n  slot s0 4096 align 8\nb0:\n  v2 = slotaddr s0+0\n  v3 = call @other(v2, v1)\n  store v0, v2 + 2048 align 8\n  v4 = call @other(v2, v1)\n  store v4, v2 + 2056 align 8\n{more}  v5 = call @other(v2, v1)\n  v6 = add v3, v4\n  v7 = add v5, v6\n  v8 = add v0, v7\n  ret v8\n}}\ndeclare @other(ptr, ptr) -> i64\n");
    let mut seen = 0;
    for more in ["", "  memcopy v2, v1, v0 align 1\n", "  v9 = load.i64 v2 + 4096 align 8\n  store v9, v1 + 0 align 8\n"] {
        let m = parse_module(&text(more)).unwrap();
        for cpu in Cpu::all(Arch::X64) {
            let code = compile_all(&m, cpu, 0);
            for (k, c) in code.iter().enumerate().filter_map(|(k, c)| Some((k, c.as_ref()?))) {
                for wrong in over_what_is_kept(c) {
                    let mut all = code.clone();
                    all[k] = Some(wrong);
                    assert!(!follow(&m, &all, cpu, false).wrong.is_empty(), "{} {more}", cpu.name);
                    seen += 1;
                }
            }
        }
    }
    assert!(seen > 6, "only {seen} mistakes were made");
}
#[test]
fn a_stack_that_is_not_given_back_is_found() {
    found_of("the stack pointer", 1000, &|c| without(c, left_out(c, |o, a| matches!((o, a), (Op::Alu(Alu::Add | Alu::Sub), [(Arg::R(Reg::RSP), _), (Arg::I(_), _)])))));
}
#[test]
fn a_changed_register_that_nobody_is_told_of_is_found() {
    found_of("a register", 830, &|c| {
        let bits = (0..64).filter(|b| c.clobbers >> b & 1 != 0);
        bits.map(|b| Code { clobbers: c.clobbers & !(1 << b), ..c.clone() }).collect()
    });
}
#[test]
fn a_move_that_is_missing_is_found_where_nothing_was_there_before() {
    found_of("a move", 460, &|c| without(c, left_out(c, |o, a| matches!((o, a), (Op::Mov, [(Arg::R(_), 8), (Arg::R(_), 8)])))));
}
#[test]
fn a_load_from_the_stack_that_is_missing_is_found_where_nothing_was_there_before() {
    found_of("a load", 360, &|c| without(c, left_out(c, |o, a| matches!((o, a), (Op::Mov, [(Arg::R(_), _), (Arg::M(m), _)]) if m.base == Some(Reg::RSP)))));
}
#[test]
fn an_extension_that_is_missing_is_found() {
    let as_a_move = |c: &Code, (at, len): (u32, u32)| {
        let mut c = c.clone();
        let b = &mut c.bytes[at as usize..(at + len) as usize];
        let k = b.iter().position(|b| *b == 0x0f).unwrap();
        b[k] = 0x8b;
        b[k + 1] = b[k + 2];
        b[k + 2] = NOP;
        c
    };
    found_of("an extension", 300, &|c| left_out(c, |o, a| matches!((o, a), (Op::Movzx | Op::Movsx, [(Arg::R(_), 4), (Arg::R(_), _)]))).into_iter().map(|p| as_a_move(c, p)).collect());
}
