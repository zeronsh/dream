#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

use dream_cpu::{Cpu, Feature, Features};
use dream_fast::jit::{Exit, Jit};
use dream_interp::diff::{Campaign, Native, Source, check_native};
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use dream_ir::{FuncId, Module, Sym, TrapCode};
use dream_opt::ipo::CallGraph;
use dream_validate::{Report, Target, Verdict, check, source};
use dream_x64::abi::{CALLER_SAVED, Reg, RegSet};
use dream_x64::asm::Alu;
use dream_x64::decode::{Arg, Decoded, Op, decode, disassemble};
use dream_x64::obj::{Code, Os, RelocTarget};
use std::collections::BTreeMap;
use std::sync::LazyLock;
use std::time::Duration;

const SYSTEM: Os = dream_x64::obj::Target::host().os;
const PER_FUNCTION: usize = 14;
const TRIES: usize = 60;
const LIMIT: Duration = Duration::from_millis(20);
const ALWAYS_WRONG: [&str; 4] = ["frame size", "stack alignment", "hidden clobber", "hidden callee"];

struct Mutant {
    kind: &'static str,
    code: Code,
}

static CPUS: LazyLock<Vec<&Cpu>> = LazyLock::new(|| {
    let have = Features::of_this_machine();
    let more = |c: &&Cpu| dream_codegen::features_used(c.arch, c.features).minus(have).is_empty() && c.features.has(Feature::Avx512vl);
    [Cpu::baseline()].into_iter().chain(Cpu::all(dream_x64::obj::Arch::X64).filter(more)).collect()
});

fn compile(m: &Module, cpu: Option<&Cpu>) -> Vec<Option<Code>> {
    let Some(cpu) = cpu else {
        return m.bodies.iter_enumerated().map(|(i, b)| b.as_ref().map(|b| dream_fast::compile(m, i, b))).collect();
    };
    let mut done: Vec<Option<Code>> = vec![None; m.bodies.len()];
    let components = CallGraph::build(m).components();
    for &id in (0..components.len()).flat_map(|c| components.members(c)) {
        let clobbers = |f: FuncId| done.get(f.0 as usize).and_then(|c| c.as_ref()).map(|c| c.clobbers);
        let code = dream_codegen::compile(m, id, m.bodies[id].as_ref().unwrap(), &dream_codegen::Ctx { clobbers: &clobbers, cpu, ..Default::default() });
        done[id.0 as usize] = Some(code);
    }
    done
}

fn reached(c: &Code) -> Result<Vec<Decoded>, String> {
    let tables = c.rodata_relocs.iter().chain(&c.relocs).filter_map(|r| if let RelocTarget::Code(to) = r.target { Some(to) } else { None });
    let mut found = BTreeMap::new();
    let mut tables: Vec<u32> = tables.collect();
    let mut work = vec![0];
    while let Some(mut at) = work.pop() {
        while !found.contains_key(&at) && (at as usize) < c.bytes.len() {
            let d = decode(&c.bytes, at)?;
            found.insert(at, d);
            let leaves = c.relocs.iter().any(|r| (at..d.end()).contains(&r.offset));
            work.extend(d.args().iter().filter(|_| !leaves).filter_map(|a| if let Arg::Code(to) = a.0 { (0..c.bytes.len() as i64).contains(&to).then_some(to as u32) } else { None }));
            if d.op == Op::Jmp && !matches!(d.arg(0), Arg::Code(_)) {
                work.append(&mut tables);
            }
            if matches!(d.op, Op::Jmp | Op::Ret | Op::Ud2) {
                break;
            }
            at = d.end();
        }
    }
    Ok(found.into_values().collect())
}

fn on_the_stack(a: Arg) -> bool {
    matches!(a, Arg::M(m) if m.base == Some(Reg::RSP))
}

fn difference(d: &Decoded, e: &Decoded) -> &'static str {
    match (d.op, e.op) {
        (Op::Jcc(_), Op::Jcc(_)) | (Op::Set(_), Op::Set(_)) | (Op::Cmov(_), Op::Cmov(_)) if d.op != e.op => return "condition",
        (a, b) if a != b || d.args().len() != e.args().len() => return "operation",
        _ if d.how != e.how => return "mask",
        _ if d.sz != e.sz || d.l != e.l => return "width",
        _ => {}
    }
    for (a, b) in d.args().iter().zip(e.args()) {
        match (a.0, b.0) {
            (x, y) if x == y => {}
            (Arg::R(_), Arg::R(_)) => return "register",
            (Arg::I(_), Arg::I(_)) => return "constant",
            (Arg::Code(_), Arg::Code(_)) => return "branch target",
            (Arg::M(x), Arg::M(y)) if x.disp != y.disp => return "displacement",
            (Arg::M(x), Arg::M(y)) if x.base != y.base || x.index.map(|i| i.0) != y.index.map(|i| i.0) => return "address register",
            (Arg::M(_), Arg::M(_)) => return "scale",
            _ => return "operand",
        }
    }
    "encoding"
}

fn touched(c: &Code, d: &Decoded) -> bool {
    c.relocs.iter().any(|r| r.offset + 4 > d.at && r.offset < d.end())
}

fn flipped(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    let d = &all[r.below(all.len())];
    let at = d.at as usize + r.below(d.len as usize);
    if c.relocs.iter().any(|x| (x.offset as usize..x.offset as usize + 8).contains(&at)) {
        return None;
    }
    let mut code = c.clone();
    code.bytes[at] ^= 1 << r.below(8);
    let e = decode(&code.bytes, d.at).ok()?;
    let kind = difference(d, &e);
    (e.len == d.len && kind != "encoding").then_some(Mutant { kind, code })
}

fn opposite(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    let tests: Vec<&Decoded> = all.iter().filter(|d| matches!(d.op, Op::Jcc(_) | Op::Set(_) | Op::Cmov(_))).collect();
    let d = tests.get(r.below(tests.len().max(1)))?;
    (0..32).find_map(|_| {
        let mut code = c.clone();
        code.bytes[d.at as usize + r.below(d.len as usize)] ^= 1 << r.below(4);
        let e = decode(&code.bytes, d.at).ok()?;
        (e.len == d.len && difference(d, &e) == "condition").then_some(Mutant { kind: "condition", code })
    })
}

fn dropped(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    let d = &all[r.below(all.len())];
    let compares = matches!(d.op, Op::Alu(Alu::Cmp) | Op::Test);
    let first = d.args().first().map(|a| a.0);
    let kind = match d.op {
        Op::Nop | Op::Ud2 => return None,
        Op::Stc | Op::Clc | Op::Cmc => "dropped error flag",
        Op::Movzx | Op::Movsx => "dropped extension",
        Op::Pop => "dropped restore",
        Op::Push => "dropped save",
        Op::Call => "dropped call",
        Op::Jcc(_) | Op::Jmp | Op::Ret => "dropped jump",
        _ if compares => "dropped compare",
        _ if first.is_some_and(on_the_stack) => "dropped spill",
        _ if matches!(first, Some(Arg::M(_))) => "dropped store",
        _ if d.args().iter().any(|a| on_the_stack(a.0)) => "dropped reload",
        _ => "dropped instruction",
    };
    let mut code = c.clone();
    code.bytes[d.at as usize..d.end() as usize].fill(0x90);
    code.relocs.retain(|x| !(d.at..d.end()).contains(&x.offset));
    Some(Mutant { kind, code })
}

fn swapped(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    let k = r.below(all.len().checked_sub(1).filter(|n| *n > 0)?);
    let (a, b) = (&all[k], &all[k + 1]);
    let jumps = |d: &Decoded| matches!(d.op, Op::Jcc(_) | Op::Jmp | Op::Ret | Op::Call | Op::Ud2);
    if jumps(a) || jumps(b) || touched(c, a) || touched(c, b) || a.end() != b.at {
        return None;
    }
    let mut code = c.clone();
    code.bytes[a.at as usize..b.end() as usize].rotate_left(a.len as usize);
    Some(Mutant { kind: "swapped instructions", code })
}

fn realigned(all: &[Decoded]) -> bool {
    all.iter().any(|d| d.op == Op::Alu(Alu::And) && d.arg(0) == Arg::R(Reg::RSP))
}

fn misaligned(c: &Code, all: &[Decoded]) -> Option<Mutant> {
    let leaves = |d: &Decoded| d.op == Op::Call && (touched(c, d) || !matches!(d.arg(0), Arg::Code(_)));
    if !all.iter().any(leaves) || realigned(all) {
        return None;
    }
    let mut code = c.clone();
    let mut any = false;
    for d in all {
        if d.args().first().is_none_or(|a| a.0 != Arg::R(Reg::RSP)) {
            continue;
        }
        if d.op == Op::Lea {
            return None;
        }
        if let (Op::Alu(Alu::Sub | Alu::Add), Arg::I(n)) = (d.op, d.args().last().unwrap().0) {
            if n > 100 && d.end() - d.imm_at == 1 {
                return None;
            }
            code.bytes[d.imm_at as usize] = code.bytes[d.imm_at as usize].checked_add(8)?;
            any = true;
        }
    }
    code.frame_size += 8;
    any.then_some(Mutant { kind: "stack alignment", code })
}

fn first_stretch(all: &[Decoded]) -> &[Decoded] {
    &all[..all.iter().position(|d| matches!(d.op, Op::Jcc(_) | Op::Jmp | Op::Ret | Op::Ud2)).unwrap_or(all.len())]
}

fn described(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    let mut code = c.clone();
    let kind = match r.below(9) {
        0 => {
            let k = r.below(code.traps.len().max(1));
            let t = code.traps.get_mut(k)?;
            t.1 = if t.1 == TrapCode::Bounds { TrapCode::Overflow } else { TrapCode::Bounds };
            "trap code"
        }
        1 => {
            let k = r.below(code.traps.len().max(1));
            let at = code.traps.get(k)?.0;
            all.iter().find(|d| d.at == at && d.op == Op::Ud2)?;
            code.traps.retain(|t| t.0 != at);
            "missing trap"
        }
        2 => {
            if all.iter().map(|d| d.end() - d.at).sum::<u32>() as usize != code.bytes.len() {
                return None;
            }
            code.frame_size = code.frame_size.checked_sub(if realigned(all) { 40 } else { 8 })?;
            "frame size"
        }
        3 => {
            let written = |d: &Decoded| matches!(d.op, Op::Mov | Op::Alu(Alu::Add | Alu::Sub | Alu::Xor)).then(|| d.arg(0));
            let some = first_stretch(all);
            let Some(Arg::R(reg)) = written(some.get(r.below(some.len().max(1)))?) else { return None };
            if !RegSet::from_bits(code.clobbers).has(reg) {
                return None;
            }
            code.clobbers &= !(1 << reg.0);
            "hidden clobber"
        }
        4 => {
            let k = r.below(code.callees.len().max(1));
            let gone = *code.callees.get(k)?;
            first_stretch(all).iter().find(|d| d.op == Op::Call && c.relocs.iter().any(|x| (d.at..d.end()).contains(&x.offset) && x.target == RelocTarget::Sym(Sym::Func(gone))))?;
            code.callees.retain(|f| *f != gone);
            "hidden callee"
        }
        5 => {
            let k = r.below(code.relocs.len().max(1));
            let x = code.relocs.get_mut(k)?;
            x.addend += if r.chance(50) { 8 } else { -8 };
            "relocation offset"
        }
        6 => {
            let targets: Vec<RelocTarget> = code.relocs.iter().map(|x| x.target).filter(|t| matches!(t, RelocTarget::Sym(_))).collect();
            let k = r.below(code.relocs.len().max(1));
            let x = code.relocs.get_mut(k)?;
            let to = *targets.iter().find(|t| **t != x.target && matches!(x.target, RelocTarget::Sym(_)))?;
            x.target = to;
            "relocation target"
        }
        7 => {
            let k = r.below(code.rodata.len().max(1));
            *code.rodata.get_mut(k)? ^= 1 << r.below(8);
            "constant data"
        }
        _ => {
            let k = r.below(code.rodata_relocs.len().max(1));
            let other = code.rodata_relocs.get(r.below(code.rodata_relocs.len().max(1)))?.target;
            let x = &mut code.rodata_relocs[k];
            if x.target == other {
                return None;
            }
            x.target = other;
            "jump table"
        }
    };
    Some(Mutant { kind, code })
}

fn mutant(c: &Code, all: &[Decoded], r: &mut Rng) -> Option<Mutant> {
    (0..TRIES).find_map(|_| match r.below(11) {
        0..=2 => flipped(c, all, r),
        3..=5 => dropped(c, all, r),
        6 => swapped(c, all, r),
        7 => misaligned(c, all),
        8 => opposite(c, all, r),
        _ => described(c, all, r),
    })
}

fn same_when_run(c: &Case, code: &[Option<Code>]) -> Result<(), String> {
    check_native(c, &|m, f, mem| {
        let jit = Jit::link(m, code);
        match unsafe { jit.call(m, f, &[[mem.as_mut_ptr() as u64, 0, 0, 0]], Some(LIMIT)) } {
            Exit::Returned(v) => Native::Returned(v.first().map_or(0, |w| w[0] as i64)),
            Exit::Failed(_) => Native::Crashed("the entry point failed".into()),
            Exit::Trapped(c) => Native::Ended(Some(c)),
            Exit::TimedOut => Native::Crashed("the program did not finish".into()),
            Exit::Crashed(s) => Native::Crashed(s),
            Exit::Left(_) => Native::Crashed("the entry point left its stack".into()),
        }
    })
}

fn inject(c: &Case, optimizing: bool, report: &Report) -> Result<(), String> {
    let m = &c.module;
    let mix = c.mem.iter().fold(m.bodies.len() as u64, |h, b| h.wrapping_mul(0x100_0000_01b3) ^ *b as u64);
    let cpu = optimizing.then(|| if mix >> 40 & 1 == 0 { CPUS[0] } else { CPUS[(mix >> 41) as usize % CPUS.len()] });
    let code = compile(m, cpu);
    let helpers = if optimizing { vec![] } else { dream_fast::helpers(false) };
    let clobbers = |f: FuncId| code.get(f.0 as usize).and_then(|c| c.as_ref()).map_or(CALLER_SAVED, |c| RegSet::from_bits(c.clobbers));
    for (id, body) in m.bodies.iter_enumerated() {
        let (Some(body), Some(right)) = (body, &code[id.0 as usize]) else { continue };
        let expanded = match cpu {
            Some(cpu) => dream_codegen::expand(body, &dream_codegen::Ctx { cpu, ..Default::default() }),
            None => dream_fast::expand(body, false),
        };
        let f = source(body, expanded.as_ref());
        let judged = |code: &Code, seen: &dyn Fn(&Target) -> Verdict| seen(&Target { m, id, f, code, clobbers: &clobbers, helpers: &helpers, system: SYSTEM, before_avx: false });
        let all = reached(right)?;
        if judged(right, &check) != Verdict::Proven {
            continue;
        }
        let mut r = Rng::new(mix ^ (id.0 as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15));
        for _ in 0..PER_FUNCTION {
            let Some(wrong) = mutant(right, &all, &mut r) else { continue };
            if judged(&wrong.code, &|t| report.check(wrong.kind, t)) != Verdict::Proven {
                continue;
            }
            let shown = |why: &str| {
                let text = |c: &Code| reached(c).map_or_else(|e| e, |l| l.iter().map(|d| format!("  {:4x}  {d}\n", d.at)).collect());
                format!("a wrong @{} is proven ({}): {why}\n{}changed to\n{}", m.decls[id].name, wrong.kind, text(right), text(&wrong.code))
            };
            if ALWAYS_WRONG.contains(&wrong.kind) {
                return Err(shown("this change is never right"));
            }
            let mut changed = code.clone();
            changed[id.0 as usize] = Some(wrong.code.clone());
            same_when_run(c, &changed).map_err(|e| shown(&e))?;
        }
    }
    Ok(())
}

const BY_HAND: &str = "global $low align 8 x01020304050607080910111213141516
global $high align 8 x21222324252627282930313233343536
sig 0 (i64, ptr ctx) -> i64 fails i64
func @half(v0: i64, v1: ptr ctx) -> i64 fails i64 {
b0:
  v2 = iconst.i64 1
  v3 = and v0, v2
  v4 = trunc.b1 v3
  br v4, b1, b2
b1:
  fail v0
b2:
  v5 = ashr v0, v2
  ret v5
}
func @main(v0: ptr) -> i64 {
  slot s0 24 align 8
b0:
  v1 = load.i64 v0 + 0 align 8
  v2 = load.i64 v0 + 8 align 8
  v3 = slotaddr s0+0
  v10 = global $low+0
  v11 = global $high+0
  v12 = iconst.i64 1
  v13 = and v2, v12
  v14 = addr v10 + v13 * 8 + 0
  v15 = addr v11 + v13 * 8 + 0
  v16 = load.i64 v14 + 0 align 8
  v17 = load.i64 v15 + 0 align 8
  v18 = sub v16, v17
  store v18, v0 + 256 align 8
  v19 = iconst.i64 1000
  v20 = cmp.slt v1, v19
  check.bounds v20
  invoke @half(v1, v3) ok b1 err b2
b1(v4: i64):
  v5 = add v4, v2
  ret v5
b2(v6: i64):
  v7 = xor v6, v2
  ret v7
}
";

fn by_hand() -> Module {
    parse_module(BY_HAND).unwrap_or_else(|e| panic!("{e}"))
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn injected(optimizing: bool) {
    let report = Report::default();
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 40));
    for source in [Source::Programs, Source::Kernels, Source::Edges] {
        Campaign { source, reduce: false, ..Campaign::new(first, count) }.expect_clean(&|c| inject(c, optimizing, &report));
    }
    let m = by_hand();
    for seed in 0..count {
        let mem = (0..1024u64).map(|i| (i.wrapping_mul(seed * 2 + 77) + seed >> 2) as u8).collect();
        inject(&Case { entry: m.find("main").unwrap(), module: m.clone(), mem }, optimizing, &report).unwrap();
    }
    println!("{report}");
    let kinds = [
        "condition", "operation", "width", "register", "constant", "branch target", "displacement", "address register", "dropped error flag", "dropped extension", "dropped restore",
        "dropped save", "dropped call", "dropped jump", "dropped compare", "dropped spill", "dropped store", "dropped reload", "dropped instruction", "swapped instructions", "trap code",
        "missing trap", "frame size", "stack alignment", "hidden clobber", "hidden callee", "relocation offset", "relocation target", "constant data",
    ];
    let silent: Vec<&str> = kinds.into_iter().filter(|k| report.counts(k).failed == 0).collect();
    assert!(silent.is_empty() || first > 0, "no mistake of these kinds was found: {silent:?}");
}

#[test]
fn programs_whose_proof_once_took_no_end() {
    for first in [1081, 3109] {
        for source in [Source::Programs, Source::Kernels, Source::Edges] {
            Campaign { source, reduce: false, ..Campaign::new(first, 1) }.expect_clean(&|c| inject(c, false, &Report::default()));
        }
    }
}
#[test]
fn mistakes_in_debug_code_are_never_proven() {
    injected(false);
}
#[test]
fn mistakes_in_optimized_code_are_never_proven() {
    injected(true);
}

#[test]
fn a_realigned_frame_needs_its_room() {
    let text = "func @f(v0: i64) -> i64 {\n  slot s0 64 align 32\nb0:\n  v1 = iconst.i64 8\n  v2 = cmp.ult v0, v1\n  check.bounds v2\n  v3 = slotaddr s0+0\n  v4 = addr v3 + v0 * 8 + 0\n  store v0, v4 + 0 align 8\n  v5 = load.i64 v3 + 8 align 8\n  ret v5\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    for optimizing in [false, true] {
        let right = compile(&m, optimizing.then_some(CPUS[0]))[id.0 as usize].take().unwrap();
        let expanded = if optimizing { dream_codegen::expand(body, &dream_codegen::Ctx::default()) } else { dream_fast::expand(body, false) };
        let helpers = if optimizing { vec![] } else { dream_fast::helpers(false) };
        let f = source(body, expanded.as_ref());
        let judged = |code: &Code| check(&Target { m: &m, id, f, code, clobbers: &|_| CALLER_SAVED, helpers: &helpers, system: SYSTEM, before_avx: false });
        assert_eq!(judged(&right), Verdict::Proven);
        let reserve = reached(&right).unwrap().into_iter().find(|d| d.op == Op::Alu(Alu::Sub) && d.arg(0) == Arg::R(Reg::RSP)).unwrap();
        let mut wrong = right.clone();
        wrong.bytes[reserve.at as usize..reserve.end() as usize].fill(0x90);
        assert_ne!(judged(&wrong), Verdict::Proven, "optimizing: {optimizing}");
    }
}

#[test]
fn an_address_in_the_slot_below_belongs_to_the_next() {
    let text = "func @f(v0: i64) -> i64 {\n  slot s0 128 align 32\n  slot s1 32 align 32\nb0:\n  v1 = slotaddr s0+0\n  v2 = iconst.i8 1\n  v3 = iconst.i64 128\n  memset v1, v2, v3 align 8\n  v4 = slotaddr s1+0\n  v5 = iconst.i64 32\n  memset v4, v2, v5 align 8\n  v6 = iconst.i64 1\n  v7 = and v0, v6\n  v8 = iconst.i64 5\n  v9 = add v7, v8\n  v10 = addr v4 + v9 * 7 + -35\n  v11 = load.i64 v10 + 0 align 1\n  v12 = load.i64 v1 + 8 align 8\n  v13 = add v11, v12\n  ret v13\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    for optimizing in [false, true] {
        let code = compile(&m, optimizing.then_some(CPUS[0]))[id.0 as usize].take().unwrap();
        let expanded = if optimizing { dream_codegen::expand(body, &dream_codegen::Ctx::default()) } else { dream_fast::expand(body, false) };
        let helpers = if optimizing { vec![] } else { dream_fast::helpers(false) };
        let v = check(&Target { m: &m, id, f: source(body, expanded.as_ref()), code: &code, clobbers: &|_| CALLER_SAVED, helpers: &helpers, system: SYSTEM, before_avx: false });
        assert!(!matches!(v, Verdict::Failed(_)), "optimizing: {optimizing}: {v:?}");
    }
}

#[test]
fn half_of_an_address_in_the_frame_may_come_around_a_loop() {
    let text = "sig 0 (ptr) -> i64\n\nfunc @f(v0: i64, v1: ptr, v9: i64) -> i64 {\n  slot s0 512 align 16\nb0:\n  v4 = slotaddr s0+0\n  v5 = iconst.i8 0\n    v2 = iconst.i64 0\n  jump b1(v2)\nb1(v3: i64):\n  v6 = cmp.eq v3, v9\n  v12 = iconst.i64 512\n  br v6, b2, b3\nb2:\n  memset v4, v5, v12 align 16\n  v7 = call v1:sig0(v4)\n  jump b3\nb3:\n  v8 = iconst.i64 1\n  v10 = add v3, v8\n  v11 = cmp.ult v10, v0\n  br v11, b1(v10), b4\nb4:\n  ret v10\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    for cpu in [Cpu::baseline(), Cpu::named("x86-64-v3").unwrap()] {
        let code = compile(&m, Some(cpu))[id.0 as usize].take().unwrap();
        let expanded = dream_codegen::expand(body, &dream_codegen::Ctx { cpu, ..Default::default() });
        let v = check(&Target { m: &m, id, f: source(body, expanded.as_ref()), code: &code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false });
        assert!(!matches!(v, Verdict::Failed(_)), "{v:?}");
        println!("{v:?}");
    }
}

#[test]
fn a_truth_that_arrives_in_a_preserved_register_leaves_in_it() {
    let text = "func @f(v0: ptr, v1: i64, v2: b1) -> i64 {\nb0:\n  v3 = iconst.i64 0\n  jump b1(v3, v3)\nb1(v4: i64, v5: i64):\n  v6 = cmp.ult v4, v1\n  br v6, b2, b3\nb2:\n  v7 = addr v0 + v4 * 1 + 0\n  v8 = load.i8 v7 + 0 align 1\n  v9 = zext.i64 v8\n  v10 = xor v5, v9\n  v11 = iconst.i64 1\n  v12 = add v4, v11\n  v13 = iconst.i64 77\n  v14 = cmp.eq v10, v13\n  br v14, b4, b1(v12, v10)\nb3:\n  v15 = select v2, v4, v5\n  ret v15\nb4:\n  ret v13\n}\n";
    let mut m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    m.decls[id].given = vec![dream_ir::FuncDecl::BY_ORDER, dream_ir::FuncDecl::BY_ORDER, 3];
    let body = m.bodies[id].as_ref().unwrap();
    let mut code = compile(&m, Some(Cpu::baseline()))[id.0 as usize].take().unwrap();
    let verdict = |code: &Code| check(&Target { m: &m, id, f: body, code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false });
    let right = verdict(&code);
    assert!(!matches!(right, Verdict::Failed(_) | Verdict::Inconclusive(_)), "{right:?}");
    code.bytes.splice(0..0, [0xb3, 1]);
    let wrong = verdict(&code);
    assert!(matches!(&wrong, Verdict::Failed(why) if why.contains("is not restored")), "{wrong:?}");
}

#[test]
fn a_masked_store_that_writes_nothing_may_reach_past_its_slot() {
    let text = "sig 0 (ptr) -> i64\n\nfunc @f(v0: ptr nonnull deref 64 align 8, v1: i64, v2: i64, v3: ptr) -> i64 {\n  slot s0 32 align 8\nb0:\n  v4 = slotaddr s0+0\n  v5 = iconst.i64 32\n  memcopy v4, v0, v5 align 8\n  v6 = vconst.i64x4 x0000000000000000010000000000000002000000000000000300000000000000\n  v7 = load.i64x4 v0 + 32 align 8\n  v8 = cmp.eq v7, v6\n  maskstore v7, v8, v4 + 16 align 8\n  v9 = call v3:sig0(v4)\n  v10 = xor v1, v2\n  v11 = call v3:sig0(v0)\n  v12 = mul v10, v9\n  v13 = add v12, v11\n  v14 = xor v13, v1\n  ret v14\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    let code = compile(&m, Some(Cpu::baseline()))[id.0 as usize].take().unwrap();
    let expanded = dream_codegen::expand(body, &dream_codegen::Ctx::default());
    let v = check(&Target { m: &m, id, f: source(body, expanded.as_ref()), code: &code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false });
    assert!(!matches!(v, Verdict::Failed(_)), "{v:?}");
}

#[test]
fn texts_beside_wide_vectors_are_compared_to_the_end_of_a_page() {
    let text = "func @f(v0: i8, v1: i8x32) -> i32, i8x32 {\n  slot s0 128 align 8\nb0:\n  v2 = slotaddr s0+0\n  v3 = iconst.i64 128\n  memset v2, v0, v3 align 8\n  v4 = iconst.i64 10\n  v5 = addr v2 + 118\n  v6 = memcmp v5, v5, v4\n  v7 = splat.i8x32 v0\n  v8 = rotl v1, v7\n  ret v6, v8\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    let code = compile(&m, Some(Cpu::named("x86-64-v3").unwrap()))[id.0 as usize].take().unwrap();
    let expanded = dream_codegen::expand(body, &dream_codegen::Ctx { cpu: Cpu::named("x86-64-v3").unwrap(), ..Default::default() });
    let f = source(body, expanded.as_ref());
    assert!(std::ptr::eq(f, body), "the vectors are not wide enough for this test");
    let v = check(&Target { m: &m, id, f, code: &code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false });
    assert!(!matches!(v, Verdict::Failed(_)), "{v:?}");
}

#[test]
fn machine_code_does_not_know_where_a_panic_was_written() {
    let text = "func @f(v0: i8, v1: i8x32) -> i32, i8x32 {\n  slot s0 128 align 8\nb0:\n  v2 = slotaddr s0+0\n  v3 = iconst.i64 128\n  memset v2, v0, v3 align 8\n  v4 = iconst.i64 10\n  v5 = addr v2 + 118\n  v6 = memcmp v5, v5, v4\n  v7 = iconst.i8 0\n  v8 = cmp.slt v0, v7\n  br v8, b1, b2\nb1:\n  trap.panic\nb2:\n  ret v6, v1\n}\n";
    let mut m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    m.bodies[id].as_mut().unwrap().blocks.iter_mut().for_each(|b| b.term_span = dream_base::Span::new(5, 9));
    let body = m.bodies[id].as_ref().unwrap();
    let cpu = Cpu::named("x86-64-v3").unwrap();
    let code = compile(&m, Some(cpu))[id.0 as usize].take().unwrap();
    let v = check(&Target { m: &m, id, f: body, code: &code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false });
    assert!(matches!(v, Verdict::Tested(n, _) if n > 0), "{v:?}");
}

#[test]
fn a_volatile_vector_is_read_in_two_halves() {
    let text = "func @f(v0: ptr nonnull deref 128 align 64) -> i64 {\nb0:\n  v1 = load.i64x8 v0 + 0 align 64 volatile\n  store v1, v0 + 64 align 64 volatile\n  v2 = reduce.add v1\n  ret v2\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    let expanded = dream_codegen::expand(body, &dream_codegen::Ctx::default()).unwrap();
    let report = Report::default();
    let v = report.check_expansion(&m, id, body, &expanded);
    assert!(!matches!(v, Verdict::Failed(_)), "{v:?}");
    let mut wrong = expanded.clone();
    let store = wrong.insts.iter().position(|n| matches!(n.op, dream_ir::Inst::Store(..))).unwrap();
    wrong.insts[dream_ir::InstId(store as u32)].op = dream_ir::Inst::Nop;
    assert!(matches!(report.check_expansion(&m, id, body, &wrong), Verdict::Failed(_)));
}

fn exchanges_before_a_branch(code: &Code) -> bool {
    let all = disassemble(&code.bytes).unwrap();
    let registers = |d: &Decoded| d.op == Op::Xchg && matches!((d.arg(0), d.arg(1)), (Arg::R(_), Arg::R(_)));
    all.split(|d| d.op == Op::Call).skip(1).any(|after| {
        let branch = after.iter().position(|d| matches!(d.op, Op::Jcc(_)));
        branch.is_some_and(|b| after[..b].iter().any(registers))
    })
}

#[test]
fn registers_exchanged_between_a_call_and_the_branch_on_its_failure() {
    let proven_with = |seed: u64| {
        let mut proven = 0;
        let m = dream_interp::fuzz::generate(seed, &dream_interp::fuzz::Config::default()).module;
        let code = compile(&m, Some(Cpu::baseline()));
        let clobbers = |f: FuncId| code[f.0 as usize].as_ref().map_or(CALLER_SAVED, |c| RegSet::from_bits(c.clobbers));
        for (id, body) in m.bodies.iter_enumerated() {
            let (Some(body), Some(code)) = (body, &code[id.0 as usize]) else { continue };
            if !exchanges_before_a_branch(code) {
                continue;
            }
            let expanded = dream_codegen::expand(body, &dream_codegen::Ctx::default());
            let v = check(&Target { m: &m, id, f: source(body, expanded.as_ref()), code, clobbers: &clobbers, helpers: &[], system: SYSTEM, before_avx: false });
            assert!(!matches!(v, Verdict::Failed(_)), "seed {seed}: {v:?}");
            proven += (v == Verdict::Proven) as u32;
        }
        proven
    };
    let mut proven = 0;
    for round in 0..64 {
        proven += dream_base::par::par_map(256, 8, |k| proven_with(256 * round + k as u64)).into_iter().sum::<u32>();
        if proven >= 4 {
            return;
        }
    }
    panic!("{proven} functions are proven");
}

const LANES_OUTSIDE_OF_A_SLOT: [&str; 2] = [
    "declare @f0(i64, i8, i8, i16x8, i32) -> i16 fails () inline

declare @f1(i64, i8, i8, i16x8, i32) -> i16 fails () inline

func @main(v0: ptr) -> i64 export {
  slot s0 32 align 16
  slot s1 8 align 8
  slot s2 8 align 8
b0:
  v1 = iconst.i64 0
  v2 = iconst.i8 0
  v3 = iconst.ptr 0
  v4 = slotaddr s0+0
  v5 = slotaddr s1+0
  store v1, v5 + 0 align 8
  v6 = slotaddr s2+0
  store v3, v6 + 0 align 8
  v7 = iconst.i32 0
  v8 = iconst.i64 0
  v9 = iconst.i64 0
  v10 = vconst.i32x8 x0000000000000000000000000000000000000000000000000000000000000000
  v11 = maskload.i32x8 v10, v4 + 24 align 8
  v12 = vconst.i16x8 x00000000000000000000000000000000
  invoke @f1(v9, v2, v2, v12, v7) ok b1 err b4
b1(v13: i16):
  v14 = vconst.i16x8 x00000000000000000000000000000000
  invoke @f1(v9, v2, v2, v14, v7) ok b2 err b3
b2(v15: i16):
  v16 = bitcast.i64x4 v11
  v17 = reduce.xor v16
  ret v17
b3 cold:
  ret v8
b4 cold:
  v18 = iconst.i64 0
  ret v18
}
",
    "func @main(v0: ptr) -> i64 export {
  slot s0 64 align 8
b0:
  v1 = slotaddr s0+0
  v2 = vconst.i32x4 x00000000000000000000000000000000
  v3 = maskload.i32x4 v2, v1 + 52 align 1
  v4 = bitcast.i64x2 v3
  v5 = extract v4, 1
  v6 = iconst.i64 17179869190
  v7 = mul v5, v6
  ret v7
}
",
];

const LANES_OVER_A_SAVED_REGISTER: &str = "func @main(v0: ptr) -> i64 export {
  slot s0 16 align 16
b0:
  v1 = slotaddr s0+0
  v2 = load.i64 v0 + 0 align 8
  v3 = load.i64 v0 + 8 align 8
  v4 = load.i64 v0 + 16 align 8
  v5 = load.i64 v0 + 24 align 8
  v6 = load.i64 v0 + 32 align 8
  v7 = load.i64 v0 + 40 align 8
  v8 = load.i64 v0 + 48 align 8
  v9 = load.i64 v0 + 56 align 8
  v10 = load.i64 v0 + 64 align 8
  v11 = load.i64 v0 + 72 align 8
  v12 = vconst.i16x16 x0000000000000000000000000000000000000000000000000000000000000000
  maskstore v12, v12, v1 + 0 align 2
  v13 = mul v2, v3
  v14 = xor v13, v4
  v15 = mul v14, v5
  v16 = xor v15, v6
  v17 = mul v16, v7
  v18 = xor v17, v8
  v19 = mul v18, v9
  v20 = xor v19, v10
  v21 = mul v20, v11
  ret v21
}
";

fn verdict_of_the_split(text: &str) -> Verdict {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let code = compile(&m, Some(Cpu::baseline()));
    let main = m.bodies.iter_enumerated().find_map(|(i, b)| b.as_ref().map(|_| i)).unwrap();
    let (f, code) = (m.bodies[main].as_ref().unwrap(), code[main.0 as usize].as_ref().unwrap());
    let split = dream_codegen::expand(f, &dream_codegen::Ctx::default());
    check(&Target { m: &m, id: main, f: source(f, split.as_ref()), code, clobbers: &|_| CALLER_SAVED, helpers: &dream_fast::helpers(false), system: SYSTEM, before_avx: false })
}

#[test]
fn a_lane_that_is_never_accessed_may_lie_outside_of_its_slot() {
    for text in LANES_OUTSIDE_OF_A_SLOT {
        let v = verdict_of_the_split(text);
        assert_eq!(v, Verdict::Proven, "{text}");
        let text = text.replace("i32x8", "i16x16").replace("i32x4", "i16x8");
        let v = verdict_of_the_split(&text);
        assert!(matches!(v, Verdict::Tested(n, _) if n > 0), "{v:?}\n{text}");
    }
    let v = verdict_of_the_split(LANES_OVER_A_SAVED_REGISTER);
    assert!(matches!(v, Verdict::Inconclusive(_)), "{v:?}");
}

#[test]
fn a_copy_behind_a_check_that_always_fails_may_read_past_its_slot() {
    let text = |what: &str| {
        format!(
            "func @f(v0: ptr nonnull deref 32 align 8, v1: ptr nonnull deref 64 align 8) -> i64 {{\n  slot s0 16 align 16\n  slot s1 32 align 32\nb0:\n  v2 = slotaddr s0+0\n  v3 = iconst.i64 16\n  memcopy v2, v0, v3 align 8\n  v4 = slotaddr s1+0\n  v5 = iconst.i64 32\n  memcopy v4, v0, v5 align 8\n  v6 = iconst.i64 57\n  v7 = iconst.i64 9\n  v8 = cmp.ult v6, v7\n  check.bounds v8\n  {what}\n  v9 = load.i64 v4 + 0 align 8\n  ret v9\n}}\n"
        )
    };
    for what in ["memcopy v4, v2, v6 align 1", "memmove v4, v2, v6 align 1", "memcopy v1, v2, v6 align 1", "memcopy v2, v1, v6 align 1"] {
        let text = text(what);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("{e}"));
        let code = compile(&m, None);
        let v = check(&Target { m: &m, id: m.find("f").unwrap(), f: m.bodies[m.find("f").unwrap()].as_ref().unwrap(), code: code[0].as_ref().unwrap(), clobbers: &|_| CALLER_SAVED, helpers: &dream_fast::helpers(false), system: SYSTEM, before_avx: false });
        assert!(!matches!(v, Verdict::Failed(_)), "{what}: {v:?}");
    }
}

fn judged(text: &str, code: &Code) -> Verdict {
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let body = m.bodies[id].as_ref().unwrap();
    let expanded = dream_codegen::expand(body, &dream_codegen::Ctx::default());
    check(&Target { m: &m, id, f: source(body, expanded.as_ref()), code, clobbers: &|_| CALLER_SAVED, helpers: &[], system: SYSTEM, before_avx: false })
}
fn leaf(bytes: &[u8]) -> Code {
    Code { bytes: bytes.to_vec(), frame_size: 8, clobbers: CALLER_SAVED.bits(), ..Default::default() }
}

#[test]
fn a_load_by_a_mask_takes_its_place_and_its_lanes_as_they_are() {
    for (lanes, form) in [("i32x8", 0x8c), ("f32x8", 0x2c), ("i64x4", 0x8c), ("f64x4", 0x2d)] {
        let whole = if lanes.ends_with('8') { "i32x8" } else { "i64x4" };
        let text = format!("func @f(v0: ptr, v1: ptr, v2: ptr) {{\nb0:\n  v3 = load.{whole} v1 + 0 align 1\n  v4 = vconst.{whole} x{}\n  v5 = cmp.slt v3, v4\n  v6 = maskload.{lanes} v5, v0 + 32 align 1\n  store v6, v2 + 0 align 1\n  ret\n}}\n", "00".repeat(32));
        let m = parse_module(&text).unwrap();
        let mut code = compile(&m, Some(Cpu::baseline())).remove(0).unwrap();
        let right = judged(&text, &code);
        assert_eq!(right, Verdict::Proven, "{text}");
        let wide = (whole == "i64x4" && form == 0x8c) as u8;
        let at = code.bytes.windows(5).position(|b| b[0] == 0xc4 && b[2] >> 7 == wide && b[3] == form && b[1] & 31 == 2).unwrap_or_else(|| panic!("{:x?}", code.bytes));
        for (byte, change) in [(5, 32), (2, 8), (2, 0x80)] {
            if change == 0x80 && lanes != "i32x8" {
                continue;
            }
            let known = code.bytes[at + byte];
            code.bytes[at + byte] ^= change;
            let wrong = judged(&text, &code);
            assert!(!matches!(wrong, Verdict::Proven | Verdict::Tested(1.., _)), "{wrong:?} with byte {byte} changed\n{text}");
            code.bytes[at + byte] = known;
        }
    }
}

#[test]
fn a_function_of_windows_gives_back_two_more_registers_and_half_of_ten_vectors() {
    let text = "func @f(v0: i64, v1: i64) win64 -> i64 {\nb0:\n  ret v0\n}\n";
    let with = |bytes: &[u8]| Code { frame_size: 32, ..leaf(bytes) };
    let saves_rsi = [0x56, 0x48, 0x89, 0xce, 0x48, 0x89, 0xf0, 0x5e, 0xc3];
    assert_eq!(judged(text, &with(&saves_rsi)), Verdict::Proven);
    let saves_xmm6 = [0x48, 0x83, 0xec, 0x18, 0xc5, 0xf8, 0x29, 0x34, 0x24, 0xc5, 0xc8, 0x57, 0xf6, 0x48, 0x89, 0xc8, 0xc5, 0xf8, 0x28, 0x34, 0x24, 0x48, 0x83, 0xc4, 0x18, 0xc3];
    assert_eq!(judged(text, &with(&saves_xmm6)), Verdict::Proven);
    let loses_rsi = [0x48, 0x89, 0xce, 0x48, 0x89, 0xf0, 0xc3];
    let loses_rdi = [0x48, 0x89, 0xcf, 0x48, 0x89, 0xf8, 0xc3];
    let loses_xmm6 = [0xc5, 0xc8, 0x57, 0xf6, 0x48, 0x89, 0xc8, 0xc3];
    for wrong in [&loses_rsi[..], &loses_rdi, &loses_xmm6] {
        let v = judged(text, &with(wrong));
        assert!(matches!(&v, Verdict::Failed(why) if why.contains("is not restored")), "{v:?}");
    }
}

#[test]
fn a_shift_without_flags_keeps_them_whatever_stands_above_its_number() {
    let text = "func @f(v0: i16, v1: i64) -> i64 {\nb0:\n  v2 = iconst.i64 1\n  v3 = cmp.ule v1, v2\n  v4 = iconst.i16 3\n  v5 = shl v0, v4\n  v6 = zext.i64 v5\n  v7 = zext.i64 v3\n  v8 = add v6, v7\n  ret v8\n}\n";
    let compare_shift_truth = |truth: u8| [0x48, 0x83, 0xfe, 1, 0xb9, 3, 0, 0, 0, 0xc4, 0xe2, 0x71, 0xf7, 0xc7, 0x0f, 0xb7, 0xc0, 0x0f, truth, 0xc1, 0x0f, 0xb6, 0xc9, 0x48, 1, 0xc8, 0xc3];
    let right = judged(text, &leaf(&compare_shift_truth(0x96)));
    assert!(!matches!(right, Verdict::Failed(_) | Verdict::Inconclusive(_)), "{right:?}");
    let wrong = judged(text, &leaf(&compare_shift_truth(0x92)));
    assert!(matches!(wrong, Verdict::Failed(_)), "{wrong:?}");
}

#[test]
fn half_of_the_address_where_a_slot_ends_is_known() {
    let text = "func @f() -> i64 {\n  slot s0 32 align 8\nb0:\n  v0 = slotaddr s0+0\n  v1 = addr v0 + 32\n  v2 = ptrtoint.i64 v1\n  v3 = iconst.i64 63\n  v4 = and v2, v3\n  ret v4\n}\n";
    let under = |mask: u8| Code { slots: vec![Some((-40, 32))], frame_size: 48, ..leaf(&[0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x44, 0x24, 0x20, 0x83, 0xe0, mask, 0x48, 0x83, 0xc4, 0x28, 0xc3]) };
    assert_eq!(judged(text, &under(63)), Verdict::Proven);
    let wrong = judged(text, &under(31));
    assert!(matches!(wrong, Verdict::Failed(_)), "{wrong:?}");
}

#[test]
fn half_of_an_address_put_aside_is_known_behind_a_branch() {
    let text = "func @f(v0: i64) -> i64 {\n  slot s0 32 align 8\nb0:\n  v1 = slotaddr s0+0\n  v2 = iconst.i64 0\n  v3 = cmp.eq v0, v2\n  br v3, b1, b2\nb1:\n  ret v0\nb2:\n  v4 = addr v1 + 32\n  v5 = ptrtoint.i64 v4\n  v6 = iconst.i64 63\n  v7 = and v5, v6\n  ret v7\n}\n";
    let puts_aside = [0x48, 0x83, 0xec, 0x38, 0x48, 0x8d, 0x44, 0x24, 0x20, 0x48, 0x89, 0x44, 0x24, 0x28];
    let branches = [0x48, 0x85, 0xff, 0x75, 0x08, 0x48, 0x89, 0xf8, 0x48, 0x83, 0xc4, 0x38, 0xc3];
    let with = |at: u8, mask: u8| {
        let half = [0x8b, 0x44, 0x24, at, 0x83, 0xe0, mask, 0x48, 0x83, 0xc4, 0x38, 0xc3];
        judged(text, &Code { slots: vec![Some((-56, 32))], frame_size: 64, ..leaf(&[&puts_aside[..], &branches, &half].concat()) })
    };
    assert_eq!(with(0x28, 63), Verdict::Proven);
    for wrong in [with(0x28, 31), with(0x2c, 63)] {
        assert!(matches!(wrong, Verdict::Failed(_)), "{wrong:?}");
    }
}

#[test]
fn a_division_needs_the_sign_of_its_own_number() {
    let text = "func @f(v0: i64, v1: i64) -> i64 {\nb0:\n  v2 = sdiv v0, v1\n  ret v2\n}\n";
    let right = [0x48, 0x89, 0xf8, 0x48, 0x99, 0x48, 0xf7, 0xfe, 0xc3];
    let wrong = [0x48, 0x89, 0xf0, 0x48, 0x99, 0x48, 0x89, 0xf8, 0x48, 0xf7, 0xfe, 0xc3];
    assert_eq!(judged(text, &leaf(&right)), Verdict::Proven);
    assert_ne!(judged(text, &leaf(&wrong)), Verdict::Proven);
}

#[test]
fn the_least_constant_has_no_opposite() {
    let text = "func @f(v0: ptr) -> ptr {\nb0:\n  v1 = addr v0 + -2147483648\n  ret v1\n}\n";
    let right = [0x48, 0x8d, 0x87, 0, 0, 0, 0x80, 0xc3];
    let wrong = [0x48, 0x89, 0xf8, 0x48, 0x2d, 0, 0, 0, 0x80, 0xc3];
    assert_eq!(judged(text, &leaf(&right)), Verdict::Proven);
    assert_ne!(judged(text, &leaf(&wrong)), Verdict::Proven);
}

#[test]
fn a_slot_aligned_when_it_runs_needs_room_to_move() {
    let text = "func @f(v0: i64) -> i64 {\n  slot s0 32 align 32\n  slot s1 64 align 8\nb0:\n  v1 = slotaddr s0+0\n  v2 = slotaddr s1+0\n  v3 = blackbox v2\n  store v0, v3 + 0 align 8\n  v4 = blackbox v1\n  store v0, v4 + 16 align 8\n  v5 = load.i64 v3 + 0 align 8\n  ret v5\n}\n";
    let m = parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    let id = m.find("f").unwrap();
    let mut code = compile(&m, Some(CPUS[0]))[id.0 as usize].take().unwrap();
    assert!(!matches!(judged(text, &code), Verdict::Failed(_)), "{:?}", judged(text, &code));
    let ((low, _), (high, size)) = (code.slots[0].unwrap(), code.slots[1].unwrap());
    assert!(high >= low + 48);
    let shift = high - low - 32;
    let all = reached(&code).unwrap();
    let rsp = |d: &Decoded| d.args().iter().find_map(|a| if let Arg::M(m) = a.0 { (m.base == Some(Reg::RSP)).then_some(m.disp) } else { None });
    let place = all.iter().filter_map(|d| Some((d, rsp(d)?))).max_by_key(|d| d.1).unwrap();
    let last = place.0.end() as usize - 1;
    assert_eq!(code.bytes[last] as i32, place.1);
    code.bytes[last] -= shift as u8;
    code.slots[1] = Some((high - shift, size));
    assert!(matches!(judged(text, &code), Verdict::Failed(_)), "{:?}", judged(text, &code));
}

#[test]
fn three_exclusive_ors_exchange_whatever_is_there() {
    let text = "func @f(v0: f32, v1: i64x2) -> i64x2, f32 {\nb0:\n  ret v1, v0\n}\n";
    let right = [0xc5, 0xf8, 0x57, 0xc1, 0xc5, 0xf0, 0x57, 0xc8, 0xc5, 0xf8, 0x57, 0xc1, 0xc3];
    assert_eq!(judged(text, &leaf(&right)), Verdict::Proven);
    for lost in [3, 7, 11] {
        let mut wrong = right;
        wrong[lost] ^= 1;
        assert_ne!(judged(text, &leaf(&wrong)), Verdict::Proven);
    }
}
