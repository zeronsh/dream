use dream_codegen::{Ctx, compile};
use dream_cpu::Cpu;
use dream_follow::{Told, Vectors};
use dream_interp::diff::{Campaign, Source};
use dream_interp::fuzz::{Config, Family, Machine, generate, generate_for};
use dream_ir::{Conv, FuncId, Module, Sig};
use dream_obj::{Arch, Code, Target};
use dream_opt::ipo::CallGraph;
use std::sync::{Mutex, Once};

fn setting(name: &str) -> Option<u64> {
    std::env::var(name).ok().map(|s| s.parse().unwrap())
}

fn program(seed: u64) -> Module {
    static CHOSEN: Once = Once::new();
    CHOSEN.call_once(|| generate_for(Machine { family: Family::X64, digests: true, newer: true, sha512: false }));
    let anywhere = |c: Config| generate(seed, &Config { digests: false, newer: false, ..c }).module;
    let of = |s: Source| Campaign::of(s, seed, 1).case(seed).module;
    match seed % 8 {
        0 | 1 => anywhere(Config::native(seed)),
        2 | 3 => of(Source::Kernels),
        4 | 5 => of(Source::Lanes),
        6 => anywhere(Config::tangled(seed)),
        _ => of(Source::Edges),
    }
}
fn is_known_to(target: Target, m: &Module) -> bool {
    let too_long = |s: &Sig| s.conv == Conv::Chain && !Conv::chains(&s.without_vectors().params);
    target.arch != Arch::Rv64 || !m.decls.iter().any(|d| !d.sig.conv.is_own() || too_long(&d.sig)) && !m.sigs.iter().any(too_long)
}

fn code_of(m: &mut Module, seed: u64, target: Target, cpu: &Cpu) -> Vec<Option<Code>> {
    let kind = seed / 8 % 4;
    let is_debug = |f: FuncId| kind == 3 || kind == 2 && (seed + f.0 as u64).wrapping_mul(0x9e37_79b9) >> 7 & 1 == 0;
    let small = seed / 32 % 3 == 0;
    if seed / 96 % 3 != 0 {
        dream_opt::optimize(m, &dream_opt::Opts { cpu, small, ..dream_opt::Opts::default() });
    }
    if kind >= 2 {
        m.decls.iter_mut().for_each(|d| d.given.clear());
    }
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let components = CallGraph::build(m).components();
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map(|c| c.clobbers);
        let f = m.bodies[id].as_ref().unwrap();
        let code = if is_debug(id) {
            dream_fast::compile_on(target, false, m, id, f)
        } else {
            let withheld_registers = if seed / 5 % 3 == 0 { seed as u32 / 15 % 13 } else { 0 };
            compile(m, id, f, &Ctx { cpu, check: true, target, small, withheld_registers, clobbers: &clobbers, scalar_calls: kind >= 2 && target.arch == Arch::Rv64, ..Ctx::default() })
        };
        done[id.0 as usize] = Some(code);
    }
    done
}

fn passed(seed: u64, target: Target, cpu: &Cpu) -> Vectors {
    Vectors::passed_by(target, cpu, seed / 8 % 4 >= 2)
}

fn all_followed(target: Target, count: u64) {
    let first = setting("FUZZ_FIRST").unwrap_or(0);
    let told = followed(target, (first..first + setting("FUZZ_COUNT").unwrap_or(count)).collect());
    assert!(told.not.values().map(|ids| ids.len()).sum::<usize>() * 100 <= told.followed, "not followed: {:?}", told.not);
}
fn followed(target: Target, seeds: Vec<u64>) -> Told {
    let cpus: Vec<&Cpu> = Cpu::all(target.arch).collect();
    let all = Mutex::new((Told::default(), vec![]));
    dream_base::par::par_map(seeds.len(), 1, |k| {
        let seed = seeds[k];
        let mut m = program(seed);
        if !is_known_to(target, &m) {
            return;
        }
        let cpu = cpus[(seed / 3 % cpus.len() as u64) as usize];
        let code = code_of(&mut m, seed, target, cpu);
        let vectors = passed(seed, target, cpu);
        let told = dream_follow::program(&m, &code, target, vectors, true);
        let mut all = all.lock().unwrap();
        all.0.followed += told.followed;
        told.not.into_iter().for_each(|(why, ids)| all.0.not.entry(why).or_default().extend(ids));
        all.1.extend(told.wrong.into_iter().map(|(f, why)| format!("seed {seed} for {}: @{} {why}", cpu.name, m.decls[f].name)));
    });
    let (told, mut wrong) = all.into_inner().unwrap();
    wrong.sort();
    let not: Vec<(&String, usize)> = told.not.iter().map(|(why, ids)| (why, ids.len())).collect();
    println!("{} followed, not: {not:?}", told.followed);
    assert!(wrong.is_empty(), "{} functions are wrong\n{}", wrong.len(), wrong.iter().take(setting("SHOW").unwrap_or(20) as usize).cloned().collect::<Vec<_>>().join("\n"));
    told
}

#[test]
fn right_programs_for_riscv_that_once_were_called_wrong() {
    followed(Target::RV64_LINUX, vec![7313937, 7362055, 7363665, 7412568, 7561750, 7562728, 7611589, 7613016, 7620888, 7621057, 7680753, 7681033, 412301384, 502001326, 502002118]);
}
#[test]
fn right_programs_for_arm_that_once_were_called_wrong() {
    followed(Target::A64_LINUX, vec![7562728, 7620888]);
}
#[test]
fn a_way_that_the_first_number_of_a_loop_never_takes_is_not_wrong() {
    let m = dream_ir::parse::parse_module(
        "func @f(v0: i64) -> i8 export {
  slot s0 16 align 8
b0:
  v1 = iconst.i64 1
  v2 = iconst.i64 8
  v3 = iconst.i64 7
  v4 = iconst.i8 0
  v5 = slotaddr s0+0
  store v4, v5 + 0 align 1
  jump b1(v1)
b1(v11: i64):
  v12 = sub v11, v2
  v13 = cmp.ule v12, v3
  br v13, b2, b3
b2:
  v18 = ptrtoint.i64 v5
  v19 = add v18, v12
  v14 = inttoptr.ptr v19
  store v4, v14 + 0 align 1
  jump b3
b3:
  v15 = add v11, v1
  v16 = cmp.ult v15, v0
  br v16, b1(v15), b4
b4:
  v17 = load.i8 v5 + 0 align 1
  ret v17
}
",
    )
    .unwrap();
    for target in [Target::A64_LINUX, Target::RV64_LINUX, Target::X64_LINUX] {
        for cpu in Cpu::all(target.arch) {
            for is_debug in [true, false] {
                let f = m.bodies[FuncId(0)].as_ref().unwrap();
                let code = if is_debug { dream_fast::compile_on(target, false, &m, FuncId(0), f) } else { compile(&m, FuncId(0), f, &Ctx { cpu, check: true, target, ..Ctx::default() }) };
                let told = dream_follow::program(&m, &[Some(code)], target, Vectors::passed_by(target, cpu, false), true);
                assert!(told.wrong.is_empty() && told.not.is_empty(), "{} {is_debug}: {:?} {:?}", cpu.name, told.wrong, told.not);
            }
        }
    }
}
#[test]
fn programs_for_riscv_are_followed() {
    all_followed(Target::RV64_LINUX, 4000);
}
#[test]
fn programs_for_arm_are_followed() {
    all_followed(Target::A64_LINUX, 4000);
}

const MISTAKES: usize = 6;
type Damage<'a> = &'a (dyn Fn(&Code) -> Vec<Code> + Sync);

fn found_of(target: Target, what: &str, at_least_of_1000: usize, damage: Damage) {
    let cpus: Vec<&Cpu> = Cpu::all(target.arch).collect();
    let seen = Mutex::new((0, 0));
    dream_base::par::par_map(200, 1, |k| {
        let seed = k as u64 * 7;
        let mut m = program(seed);
        if !is_known_to(target, &m) {
            return;
        }
        let cpu = cpus[(seed / 3 % cpus.len() as u64) as usize];
        let code = code_of(&mut m, seed, target, cpu);
        let vectors = passed(seed, target, cpu);
        let told = dream_follow::program(&m, &code, target, vectors, true);
        assert!(told.wrong.is_empty(), "seed {seed} for {}: {:?}", cpu.name, told.wrong);
        if !told.not.is_empty() {
            return;
        }
        for (k, c) in code.iter().enumerate().filter_map(|(k, c)| Some((k, c.as_ref()?))) {
            for wrong in damage(c).into_iter().take(MISTAKES) {
                let mut all = code.clone();
                all[k] = Some(wrong);
                let told = dream_follow::program(&m, &all, target, vectors, true);
                let is_found = !told.wrong.is_empty() || !told.not.is_empty();
                let at = wrong_at(c, all[k].as_ref().unwrap());
                if !is_found && at.is_some_and(|at| !starts(target, c).any(|s| s & !1 == at as u32 & !1 && dream_follow::is_reached(&m, &code, target, vectors, true, FuncId(k as u32), s))) {
                    continue;
                }
                let mut seen = seen.lock().unwrap();
                *seen = (seen.0 + is_found as usize, seen.1 + 1);
            }
        }
    });
    let (found, all) = seen.into_inner().unwrap();
    println!("{target:?} {what}: {found} of {all} found");
    assert!(all > 60, "{what}: only {all} mistakes were made");
    assert!(found * 1000 >= all * at_least_of_1000, "{what}: {found} of {all} found");
}

fn starts(target: Target, c: &Code) -> impl Iterator<Item = u32> {
    (if target.arch == Arch::Rv64 { dream_rv64::decode::disassemble(&c.bytes) } else { dream_a64::decode::disassemble(&c.bytes) }).into_iter().map(|l| l.0)
}
fn wrong_at(a: &Code, b: &Code) -> Option<usize> {
    a.bytes.iter().zip(&b.bytes).position(|(a, b)| a != b)
}

fn left_out(target: Target, wanted: impl Fn(&str) -> bool + Sync) -> impl Fn(&Code) -> Vec<Code> + Sync {
    instead(target, if target.arch == Arch::Rv64 { &[1, 0] } else { &[0x1f, 0x20, 0x03, 0xd5] }, wanted)
}
fn instead(target: Target, other: &'static [u8], wanted: impl Fn(&str) -> bool + Sync) -> impl Fn(&Code) -> Vec<Code> + Sync {
    move |c| {
        let lines = if target.arch == Arch::Rv64 { dream_rv64::decode::disassemble(&c.bytes) } else { dream_a64::decode::disassemble(&c.bytes) };
        let ends = lines.iter().skip(1).map(|l| l.0).chain([c.bytes.len() as u32]);
        let places: Vec<(u32, u32)> = lines.iter().zip(ends).filter(|(l, _)| wanted(&l.1) && !c.relocs.iter().any(|r| (r.offset..r.offset + 8).contains(&l.0))).map(|(l, end)| (l.0, end)).collect();
        let one = |(at, end): (u32, u32)| {
            let mut c = c.clone();
            c.bytes[at as usize..end as usize].chunks_exact_mut(other.len()).for_each(|b| b.copy_from_slice(other));
            c
        };
        places.into_iter().take(MISTAKES).map(one).collect()
    }
}

#[test]
fn a_way_back_that_is_lost_is_found_elsewhere() {
    found_of(Target::RV64_LINUX, "a restore", 1000, &instead(Target::RV64_LINUX, &[0x81, 0x40], |t| t.starts_with("ld x1,")));
    found_of(Target::A64_LINUX, "a restore", 1000, &instead(Target::A64_LINUX, &[0x1e, 0, 0x80, 0xd2], |t| t.starts_with("ldp x29, x30")));
    found_of(Target::RV64_LINUX, "a save", 900, &left_out(Target::RV64_LINUX, |t| t.starts_with("sd x1,")));
    found_of(Target::A64_LINUX, "a save", 900, &left_out(Target::A64_LINUX, |t| t.starts_with("stp x29, x30")));
}
#[test]
fn a_stack_that_is_not_given_back_is_found_elsewhere() {
    found_of(Target::RV64_LINUX, "the stack pointer", 990, &left_out(Target::RV64_LINUX, |t| t.starts_with("addi x2, x2")));
    found_of(Target::A64_LINUX, "the stack pointer", 1000, &left_out(Target::A64_LINUX, |t| t.starts_with("add sp, sp") || t.starts_with("sub sp, sp")));
}
#[test]
fn a_changed_register_that_nobody_is_told_of_is_found_elsewhere() {
    let each = |c: &Code| (0..64).filter(|b| c.clobbers >> b & 1 != 0).map(|b| Code { clobbers: c.clobbers & !(1 << b), ..c.clone() }).collect();
    found_of(Target::RV64_LINUX, "a register", 600, &each);
    found_of(Target::A64_LINUX, "a register", 600, &each);
}
#[test]
fn a_move_that_is_missing_is_found_elsewhere() {
    found_of(Target::RV64_LINUX, "a move", 300, &left_out(Target::RV64_LINUX, |t| t.starts_with("addi x") && t.ends_with(", 0") && !t.contains("x0,")));
    found_of(Target::A64_LINUX, "a move", 300, &left_out(Target::A64_LINUX, |t| t.starts_with("mov x") && t.contains(", x")));
}
#[test]
fn a_move_whose_target_keeps_a_known_number_is_found_when_it_is_missing() {
    let (target, seed) = (Target::RV64_LINUX, 1225);
    let cpu = Cpu::all(target.arch).nth((seed / 3 % Cpu::all(target.arch).count() as u64) as usize).unwrap();
    let mut m = program(seed);
    let code = code_of(&mut m, seed, target, cpu);
    let id = m.decls.iter_enumerated().find(|d| d.1.name == "f4").unwrap().0.0 as usize;
    let is_a_move_behind_a_constant = |c: &Code, wrong: &Code| {
        let lines = dream_rv64::decode::disassemble(&c.bytes);
        let k = lines.iter().position(|l| l.0 as usize == wrong_at(c, wrong).unwrap() & !1).unwrap();
        let to = lines[k].1.split([' ', ',']).nth(1).unwrap();
        k > 3 && lines[k - 4..k].iter().any(|l| l.1.starts_with(&format!("ld {to}, 0({to})")))
    };
    let c = code[id].as_ref().unwrap();
    let mistakes: Vec<Code> = left_out(target, |t| t.starts_with("addi x") && t.ends_with(", 0") && !t.contains("x0,"))(c).into_iter().filter(|w| is_a_move_behind_a_constant(c, w)).collect();
    assert!(!mistakes.is_empty());
    for wrong in mistakes {
        let mut all = code.clone();
        all[id] = Some(wrong);
        let told = dream_follow::program(&m, &all, target, passed(seed, target, cpu), true);
        assert!(told.wrong.iter().any(|w| w.1.contains("but its upper half is not its sign")), "{:?}", told.wrong);
    }
}
#[test]
fn a_number_of_lanes_that_nobody_set_is_found() {
    found_of(Target::RV64_LINUX, "the lanes", 300, &left_out(Target::RV64_LINUX, |t| t.starts_with("vsetivli")));
}

fn as_a_move(target: Target, wanted: impl Fn(&str) -> bool + Sync) -> impl Fn(&Code) -> Vec<Code> + Sync {
    move |c| {
        let is_riscv = target.arch == Arch::Rv64;
        let lines = if is_riscv { dream_rv64::decode::disassemble(&c.bytes) } else { dream_a64::decode::disassemble(&c.bytes) };
        let ends = lines.iter().skip(1).map(|l| l.0).chain([c.bytes.len() as u32]);
        let places: Vec<(u32, u32)> = lines.iter().zip(ends).filter(|(l, _)| wanted(&l.1)).map(|(l, end)| (l.0, end)).collect();
        let one = |(at, end): (u32, u32)| {
            let mut c = c.clone();
            let b = &mut c.bytes[at as usize..end as usize];
            if b.len() == 2 {
                b.copy_from_slice(&[1, 0]);
                return c;
            }
            let w = u32::from_le_bytes((&*b).try_into().unwrap());
            let (to, from) = if is_riscv { (w >> 7 & 31, w >> 15 & 31) } else { (w & 31, w >> 5 & 31) };
            b.copy_from_slice(&if is_riscv { 0x13 | to << 7 | from << 15 } else { 0xaa00_03e0 | to | from << 16 }.to_le_bytes());
            c
        };
        places.into_iter().take(MISTAKES).map(one).collect()
    }
}
#[test]
fn an_extension_that_is_missing_is_found_elsewhere() {
    let riscv = |t: &str| t.starts_with("andi x") && t.ends_with(", 255") || t.starts_with("sext.b") || t.starts_with("sext.h") || t.starts_with("zext.h");
    found_of(Target::RV64_LINUX, "an extension", 150, &as_a_move(Target::RV64_LINUX, riscv));
    let arm = |t: &str| ["uxtb", "uxth", "sxtb", "sxth", "sxtw"].iter().any(|n| t.starts_with(n)) || t.starts_with("and w") && (t.ends_with("#0xff") || t.ends_with("#0xffff"));
    found_of(Target::A64_LINUX, "an extension", 120, &as_a_move(Target::A64_LINUX, arm));
}

fn cut_by_half(target: Target, wanted: impl Fn(&str) -> bool + Sync) -> impl Fn(&Code) -> Vec<Code> + Sync {
    move |c| {
        let is_riscv = target.arch == Arch::Rv64;
        let lines = if is_riscv { dream_rv64::decode::disassemble(&c.bytes) } else { dream_a64::decode::disassemble(&c.bytes) };
        let ends = lines.iter().skip(1).map(|l| l.0).chain([c.bytes.len() as u32]);
        let places: Vec<u32> = lines.iter().zip(ends).filter(|(l, end)| wanted(&l.1) && end - l.0 == 4).map(|(l, _)| l.0).collect();
        let one = |at: u32| {
            let mut c = c.clone();
            let b = &mut c.bytes[at as usize..at as usize + 4];
            let w = u32::from_le_bytes((&*b).try_into().unwrap());
            b.copy_from_slice(&if is_riscv { w ^ 0x1000 } else { w & !(1 << 30) & !(0xfff << 10) | (w >> 10 & 0xfff) << 11 }.to_le_bytes());
            c
        };
        places.into_iter().take(MISTAKES).map(one).collect()
    }
}
#[test]
fn half_of_a_value_put_away_is_found_elsewhere() {
    found_of(Target::RV64_LINUX, "half of a value", 650, &cut_by_half(Target::RV64_LINUX, |t| t.starts_with("sd x") && t.ends_with("(x2)")));
    found_of(Target::A64_LINUX, "half of a value", 400, &cut_by_half(Target::A64_LINUX, |t| t.starts_with("str x") && t.contains("[sp")));
}

#[test]
fn a_remainder_by_a_fixed_number_is_known_to_be_small() {
    let some = (3..=200u64).chain([641, 1000, 1023, 22155, 22156, 65535, 65537, 1_000_000, 1_000_003, 1_000_000_007, 0x7fff_ffff, 0xffff_fffb]);
    let mut wrong = vec![];
    let mut asked = 0;
    for arch in [Arch::X64, Arch::A64, Arch::Rv64] {
        let target = Target { arch, ..Target::host() };
        let cpu = Cpu::all(arch).next().unwrap();
        for ty in ["i8", "i16", "i32", "i64"] {
            let bits: u32 = ty[1..].parse().unwrap();
            for d in some.clone().filter(|d| bits == 64 || d >> bits == 0) {
                let widened = match bits {
                    64 => "  v4 = trunc.i32 v2\n",
                    32 => "  v4 = add v2, v5\n",
                    _ => "  v4 = zext.i32 v2\n",
                };
                let number = d as i64;
                let text = format!("declare @g(i32) -> i32\nfunc @f(v0: {ty}, v5: i32) -> i32 export {{\nb0:\n  v1 = iconst.{ty} {number}\n  v2 = urem v0, v1\n{widened}  v6 = iconst.i32 7\n  v7 = cmp.ult v4, v6\n  br v7, b1, b2\nb1:\n  ret v6\nb2:\n  v8 = call @g(v4)\n  ret v8\n}}\n");
                let mut m = dream_ir::parse::parse_module(&text).unwrap();
                let code = code_of(&mut m, 0, target, cpu);
                let told = dream_follow::program(&m, &code, target, passed(0, target, cpu), true);
                asked += 1;
                wrong.extend(told.wrong.iter().map(|w| format!("{arch:?} {ty} % {d}: {}", w.1)));
            }
        }
    }
    assert!(asked > 2000, "{asked}");
    assert!(wrong.is_empty(), "{} of {asked}: {:#?}", wrong.len(), wrong.iter().step_by(1 + wrong.len() / 30).collect::<Vec<_>>());
}
