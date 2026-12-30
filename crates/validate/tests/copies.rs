use dream_cpu::Cpu;
use dream_interp::rng::Rng;
use dream_interp::validate::prove;
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::parse::parse_module;
use dream_ir::{BinOp, Cc, FuncId, Function, Inst, InstId, Module, Term, verify};

const COPY: &str = "func @f(v0: ptr, v1: ptr, v2: i64) {
b0:
  memcopy v0, v1, v2 align 1
  ret
}";
const FILL: &str = "func @f(v0: ptr, v1: i8, v2: i64) {
b0:
  memset v0, v1, v2 align 1
  ret
}";
const COMPARE: &str = "func @f(v0: ptr, v1: ptr, v2: i64) -> b1 {
b0:
  v3 = memeq v0, v1, v2
  ret v3
}";
const F: FuncId = FuncId(0);

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn altered(f: &Function, r: &mut Rng) -> Option<(Function, String)> {
    let mut f = f.clone();
    if r.chance(15) {
        let b = r.below(f.blocks.len());
        let block = f.blocks.iter_mut().nth(b)?;
        let Term::Br { then, els, .. } = &mut block.term else { return None };
        std::mem::swap(then, els);
        return Some((f, format!("the ways of b{b} exchanged")));
    }
    let live: Vec<InstId> = f.blocks.iter().flat_map(|b| b.insts.iter().copied()).collect();
    let i = r.pick(&live);
    let step = r.pick(&[1, 8, 16, 32, 64, 128]) * if r.chance(50) { 1 } else { -1 };
    let was = f.insts[i].op;
    f.insts[i].op = match was {
        Inst::Iconst(ty, c) => Inst::Iconst(ty, if r.chance(30) { c.wrapping_mul(2) } else { c.wrapping_add(step) }),
        Inst::Load(ty, p, o, a) => Inst::Load(ty, p, o + step as i32, a),
        Inst::Store(v, p, o, a) if r.chance(70) => Inst::Store(v, p, o + step as i32, a),
        Inst::Store(..) => Inst::Nop,
        Inst::Addr { base, index, scale, disp } => Inst::Addr { base, index, scale, disp: disp + step as i32 },
        Inst::Bin(o, a, b) if r.chance(50) => Inst::Bin(o, b, a),
        Inst::Bin(_, a, b) => Inst::Bin(r.pick(&[BinOp::Add, BinOp::Sub, BinOp::UMin, BinOp::UMax, BinOp::And]), a, b),
        Inst::Cmp(cc, a, b) if r.chance(40) => Inst::Cmp(cc, b, a),
        Inst::Cmp(_, a, b) => Inst::Cmp(r.pick(&[Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Uge, Cc::Slt, Cc::Eq, Cc::Ne]), a, b),
        _ => return None,
    };
    let what = format!("{was:?} became {:?}", f.insts[i].op);
    (f.insts[i].op != was).then_some((f, what))
}

fn agree(m: &Module, f: &Function, fills: bool) -> Result<(), String> {
    for n in (0..=200).chain([223, 224, 225, 255, 256, 257, 288, 289, 319, 320, 321, 383, 384, 385, 448, 511, 512, 513, 640, 767, 900]) {
        for over in if n % 7 == 0 { vec![0, 1, 16, 31, 33, 63] } else { vec![n % 64] } {
            let mut r = Rng::new((n * 64 + over) as u64);
            let mut random = |n: usize| -> Vec<u8> { (0..n).map(|_| r.next() as u8).collect() };
            let (from, to) = (random(over + n), random(over + n));
            let mut c = Machine::with(m, Limits { fuel: 20_000, ..Limits::default() }, Box::new(NoHost)).map_err(|_| "no machine")?;
            c.replace(F, f);
            let fail = |e: &dyn std::fmt::Debug| format!("{n} bytes at {over}: {e:?}");
            let at = |mut p: Val| {
                p.w[0] += over as u64;
                p
            };
            let (p, q) = (c.buffer(&to, 64).map_err(|_| "no room")?, c.buffer(&from, 1).map_err(|_| "no room")?);
            let second = if fills { Val::i8(from.first().map_or(7, |b| *b as i8)) } else { at(q) };
            match c.call(F, &[at(p), second, Val::i64(n as i64)]) {
                Outcome::Returned(_) => {}
                o => return Err(fail(&o)),
            }
            let mut want = to.clone();
            if fills {
                want[over..].fill(second.w[0] as u8);
            } else {
                want[over..].copy_from_slice(&from[over..]);
            }
            let (is, _) = c.read(p, (over + n) as u64).map_err(|_| "unreadable")?;
            if is != want {
                return Err(fail(&is.iter().zip(&want).position(|(a, b)| a != b)));
            }
        }
    }
    Ok(())
}

fn compares(m: &Module, f: &Function) -> Result<(), String> {
    const PAGE: usize = 4096;
    for n in (0..=140).chain([191, 192, 193, 255, 256, 257, 320, 511, 513]) {
        let mut r = Rng::new(n as u64);
        let near = |r: &mut Rng| r.pick(&[0, 0, 1, 40, PAGE - 33, PAGE - 32, PAGE - 31, PAGE - 9, PAGE - 1, PAGE - n.clamp(1, 64)]);
        let mut places: Vec<Option<usize>> = vec![None, Some(n)];
        places.extend((0..n.min(6)).chain(n.saturating_sub(6)..n).map(Some));
        places.extend((0..12).filter(|_| n > 0).map(|_| Some(r.below(n))));
        for differs in places {
            let (over, other, more) = (near(&mut r), near(&mut r), r.pick(&[0, 0, 1, 70]) + (differs == Some(n)) as usize);
            let bytes: Vec<u8> = (0..n + more).map(|_| r.next() as u8).collect();
            let mut second = bytes.clone();
            if let Some(k) = differs {
                second[k] ^= 1 << r.below(8);
            }
            let mut c = Machine::with(m, Limits { fuel: 20_000, ..Limits::default() }, Box::new(NoHost)).map_err(|_| "no machine")?;
            c.replace(F, f);
            let mut given = vec![];
            for (over, bytes) in [(over, &bytes), (other, &second)] {
                let mut p = c.buffer(&[&vec![0; over][..], &bytes[..]].concat(), PAGE as u32).map_err(|_| "no room")?;
                p.w[0] += over as u64;
                given.push(p);
            }
            given.push(Val::i64(n as i64));
            let want = differs.is_none_or(|k| k >= n) as u64;
            match c.call(F, &given) {
                Outcome::Returned(v) if v[0].w[0] == want && v[0].undef[0] == 0 => {}
                o => return Err(format!("{n} bytes at {over} and {other}, differing at {differs:?}: {o:?}")),
            }
        }
    }
    Ok(())
}
fn copies(m: &Module, f: &Function) -> Result<(), String> {
    agree(m, f, false)
}
fn fills(m: &Module, f: &Function) -> Result<(), String> {
    agree(m, f, true)
}

fn wrong_loops_are_never_proven(text: &str, agree: fn(&Module, &Function) -> Result<(), String>, cpu: &str) {
    let m = parse_module(text).unwrap();
    let before = m.bodies[F].as_ref().unwrap();
    let cx = dream_codegen::Ctx { cpu: Cpu::named(cpu).unwrap(), ..Default::default() };
    let after = dream_codegen::expand(before, &cx).unwrap();
    agree(&m, &after).unwrap();
    prove(&m, before, &after).unwrap_or_else(|e| panic!("{cpu}: {e}"));
    let (first, count) = (setting("DREAM_FIRST", 0), setting("DREAM_COPIES", 60));
    let (mut planted, mut wrong, mut proven) = (0, 0, 0);
    for seed in first..first + count {
        let Some((f, what)) = altered(&after, &mut Rng::new(seed)) else { continue };
        if verify::function(&m, &f).is_err() {
            continue;
        }
        planted += 1;
        let is_proven = prove(&m, before, &f).is_ok();
        let right = agree(&m, &f);
        proven += is_proven as u32;
        wrong += right.is_err() as u32;
        if let (true, Err(e)) = (is_proven, right) {
            panic!("{cpu}, seed {seed}, a wrong function was proven: {what}\n{e}");
        }
    }
    println!("{cpu}: {planted} planted, {wrong} wrong, {proven} still proven");
    assert!(wrong * 3 >= planted, "{cpu}: only {wrong} of {planted} are wrong");
}

#[test]
fn a_wrong_loop_is_no_copy_on_x86() {
    wrong_loops_are_never_proven(COPY, copies, "x86-64-v3");
}
#[test]
fn a_wrong_loop_does_not_fill_on_x86() {
    wrong_loops_are_never_proven(FILL, fills, "x86-64-v3");
}
#[test]
fn a_wrong_loop_does_not_fill_with_masks() {
    wrong_loops_are_never_proven(FILL, fills, "znver5");
}
#[test]
fn a_wrong_loop_does_not_compare_on_x86() {
    wrong_loops_are_never_proven(COMPARE, compares, "x86-64-v3");
}
#[test]
fn a_wrong_loop_does_not_compare_on_wide_machines() {
    wrong_loops_are_never_proven(COMPARE, compares, "znver5");
}
