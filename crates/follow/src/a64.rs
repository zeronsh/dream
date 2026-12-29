use crate::act::{Act, CARRY, Calc, Callee, Cell, Do, FLAGS, Goes, Spot};
use crate::whole::{Arch, Relocs};
use dream_a64::abi::{self, Assigner, Reg};
use dream_a64::decode::{Arg, Decoded, Offset, decode};
use dream_a64::op::{Arr, Cond, Extend, Shift, Width};
use dream_ir::{Conv, FuncDecl, Param, Sym, Type};
use dream_obj::{Code, Os, RelocTarget};
use dream_x64::abi::Place;

const SP: u8 = Reg::SP.0;
const LR: u8 = Reg::LR.0;
const ZERO: u32 = 31;
const V: u8 = 32;
const NOBODYS: u128 = 1 << 16 | 1 << 17 | 1 << LR | 1 << (V + 31);

pub struct A64;

fn word(code: &Code, at: u32) -> Option<u32> {
    code.bytes.get(at as usize..at as usize + 4).map(|b| u32::from_le_bytes(b.try_into().unwrap()))
}

fn arranged(a: Arr) -> u8 {
    if a as u8 & 1 != 0 { 16 } else { 8 }
}

fn builds_on_its_result(name: &str) -> bool {
    let narrows_into_the_upper_half = name.ends_with("n2") && name != "trn2";
    narrows_into_the_upper_half
        || matches!(
            name,
            "movk" | "bfm" | "mla" | "mls" | "fmla" | "fmls" | "bsl" | "bit" | "bif" | "tbx" | "aese" | "aesd" | "saba" | "uaba" | "sabal" | "sabal2" | "uabal" | "uabal2" | "sadalp" | "uadalp" | "sdot" | "udot" | "sli" | "sri"
                | "smlal" | "smlal2" | "umlal" | "umlal2" | "smlsl" | "smlsl2" | "umlsl" | "umlsl2" | "sqdmlal" | "sqdmlal2" | "sqdmlsl" | "sqdmlsl2" | "ssra" | "usra" | "srsra" | "ursra" | "suqadd" | "usqadd" | "sha1c"
                | "sha1m" | "sha1p" | "sha1su0" | "sha1su1" | "sha256h" | "sha256h2" | "sha256su0" | "sha256su1" | "sha512h" | "sha512h2" | "sha512su0" | "sha512su1"
        )
}
fn sets_flags(name: &str) -> bool {
    matches!(name, "adds" | "subs" | "ands" | "bics" | "adcs" | "sbcs" | "ccmp" | "ccmn" | "fcmp" | "fcmpe" | "fccmp" | "fccmpe" | "svc")
}
fn only_reads(name: &str) -> bool {
    matches!(name, "msr" | "ccmp" | "ccmn" | "fcmp" | "fcmpe" | "fccmp" | "fccmpe" | "prfm" | "prfum" | "dmb" | "dsb" | "isb" | "nop" | "yield" | "svc" | "cbz" | "cbnz" | "tbz" | "tbnz" | "b" | "dc" | "sys")
}
fn is_atomic(name: &str) -> bool {
    ["ldadd", "ldclr", "ldset", "ldeor", "ldsmax", "ldsmin", "ldumax", "ldumin", "swp", "cas"].iter().any(|n| name.starts_with(n))
}

#[derive(Default)]
struct Doing(Vec<Do>);
impl Doing {
    fn regs(a: Arg) -> impl Iterator<Item = u8> {
        let (first, count) = match a {
            Arg::Gp(_, ZERO) => (0, 0),
            Arg::Gp(_, n) | Arg::GpOrSp(_, n) => (n as u8, 1),
            Arg::Fp(_, n) | Arg::Vec(n, _) | Arg::Quad(n) | Arg::Lane { reg: n, .. } | Arg::ManyLane { first: n, .. } => (V + n as u8, 1),
            Arg::Many { first, count, .. } => (V + first as u8, count as u8),
            _ => (0, 0),
        };
        (0..count).map(move |k| if first < V { first } else { V + (first - V + k) % 32 })
    }
    fn read(&mut self, a: Arg) {
        self.0.extend(Doing::regs(a).map(Do::Read));
        match a {
            Arg::Mem { base, offset } => {
                self.0.push(Do::Read(base as u8));
                match offset {
                    Offset::Reg { index, .. } if index != ZERO => self.0.push(Do::Read(index as u8)),
                    Offset::PostReg(r) => self.0.push(Do::Read(r as u8)),
                    _ => {}
                }
            }
            Arg::Cond(c) => match c {
                Cond::Hs | Cond::Lo => self.0.push(Do::Read(CARRY)),
                Cond::Hi | Cond::Ls => self.0.extend([Do::Read(CARRY), Do::Read(FLAGS)]),
                Cond::Al | Cond::Nv => {}
                _ => self.0.push(Do::Read(FLAGS)),
            },
            _ => {}
        }
    }
    fn set(&mut self, a: Arg) {
        self.0.extend(Doing::regs(a).map(Do::Set));
    }
    fn copy(&mut self, to: Arg, from: Arg, bytes: u8) {
        match (Doing::regs(to).next(), Doing::regs(from).next()) {
            (Some(to), Some(from)) => self.0.push(Do::Move { to: Spot::Reg(to), from: Spot::Reg(from), bytes }),
            (Some(to), None) => self.0.push(Do::Know(to, 0)),
            _ => {}
        }
    }
    fn know(&mut self, to: Arg, n: i64) {
        let n = if let Arg::Gp(Width::W, _) | Arg::GpOrSp(Width::W, _) = to { n as u32 as i64 } else { n };
        self.0.extend(Doing::regs(to).map(|r| Do::Know(r, n)));
    }
}

fn size_of(name: &str, a: Arg) -> u8 {
    match a {
        _ if name.ends_with("sw") => 4,
        Arg::Gp(..) if name.ends_with('b') => 1,
        Arg::Gp(..) if name.ends_with('h') => 2,
        Arg::Gp(Width::W, _) => 4,
        Arg::Fp(log2, _) => 1 << log2,
        Arg::ManyLane { log2, .. } => 1 << log2,
        Arg::Many { arr, .. } => arranged(arr),
        _ => 8,
    }
}

fn accesses(out: &mut Doing, d: &Decoded, k: usize) {
    let Arg::Mem { base, offset } = d.args[k] else { unreachable!() };
    let base = base as u8;
    let stores = d.name.starts_with("st");
    let mut data: Vec<Arg> = d.args[..k].to_vec();
    if d.name.starts_with("stx") || d.name.starts_with("stlx") {
        let told = data.remove(0);
        data.iter().for_each(|a| out.read(*a));
        out.read(d.args[k]);
        return out.set(told);
    }
    out.read(d.args[k]);
    let (at, before, after) = match offset {
        Offset::Imm(v) => (Some(v), 0, 0),
        Offset::PreImm(v) => (Some(0), v, 0),
        Offset::PostImm(v) => (Some(0), 0, v),
        Offset::PostSize(v) => (Some(0), 0, v as i64),
        Offset::Reg { .. } => (None, 0, 0),
        Offset::PostReg(_) => (Some(0), 0, 0),
    };
    let moved = |out: &mut Doing, by: i64| {
        if by != 0 {
            out.0.push(Do::Add { to: base, from: base, by });
        }
    };
    moved(out, before);
    let bytes = size_of(d.name, data[0]);
    let mut place = at;
    for a in data {
        let regs: Vec<u8> = Doing::regs(a).collect();
        let keeps_the_rest = matches!(a, Arg::ManyLane { .. });
        let is_whole = !keeps_the_rest && bytes >= 4 && !d.name.starts_with("ldrs") && !d.name.starts_with("ldurs") && !d.name.starts_with("ldps") && !d.name.ends_with('r') | matches!(d.name, "ldr" | "ldur" | "str" | "stur");
        for r in if regs.is_empty() { vec![ZERO as u8] } else { regs.clone() } {
            let is_zero = regs.is_empty();
            let cell = place.map(|disp| Cell { base, disp });
            match (cell, stores) {
                (Some(c), true) if is_zero || !is_whole => {
                    if !is_zero {
                        out.0.push(Do::Read(r));
                    }
                    out.0.push(Do::Fill { at: c, bytes });
                }
                (Some(c), true) => out.0.push(Do::Move { to: Spot::Cell(c), from: Spot::Reg(r), bytes }),
                (Some(_), false) if is_zero => {}
                (Some(c), false) if !is_whole => out.0.extend([Do::Look { at: c, bytes }, Do::Set(r)]),
                (Some(c), false) => out.0.push(Do::Move { to: Spot::Reg(r), from: Spot::Cell(c), bytes }),
                (None, true) if !is_zero => out.0.push(Do::Read(r)),
                (None, false) if !is_zero => out.0.push(Do::Set(r)),
                _ => {}
            }
            place = place.map(|p| p + bytes as i64);
        }
    }
    moved(out, after);
    if let Offset::PostReg(_) = offset {
        out.0.push(Do::Set(base));
    }
}

fn does(d: &Decoded, linked: bool) -> Vec<Do> {
    let mut out = Doing::default();
    let a = &d.args[..];
    let plain = |s: &[Arg]| matches!(s, [] | [Arg::Shift(Shift::Lsl, 0) | Arg::Extend(Extend::Uxtx, 0)]);
    if let Some(k) = a.iter().position(|a| matches!(a, Arg::Mem { .. })) {
        if is_atomic(d.name) {
            let last = k - 1;
            a[..k].iter().take(if d.name.starts_with("cas") { k } else { last }).for_each(|x| out.read(*x));
            out.read(a[k]);
            if d.name.starts_with("cas") {
                a[..k.div_ceil(2)].iter().for_each(|x| out.set(*x));
            } else {
                out.set(a[last]);
            }
        } else if only_reads(d.name) {
            a.iter().for_each(|x| out.read(*x));
        } else {
            accesses(&mut out, d, k);
        }
        return out.0;
    }
    match (d.name, a) {
        ("add" | "sub", [to @ (Arg::GpOrSp(Width::X, _) | Arg::Gp(Width::X, _)), Arg::GpOrSp(_, n), Arg::Hex(v), Arg::Shift(_, by)]) if !linked => {
            let v = *v << by;
            let by = if d.name == "add" { v } else { -v };
            out.0.extend(Doing::regs(*to).map(|to| Do::Add { to, from: *n as u8, by }));
            return out.0;
        }
        ("add" | "sub", [to, x @ (Arg::GpOrSp(Width::X, _) | Arg::Gp(Width::X, _)), y @ Arg::Gp(Width::X, _), rest @ ..]) if plain(rest) => {
            if let (Some(to), Some(a), Some(b)) = (Doing::regs(*to).next(), Doing::regs(*x).next(), Doing::regs(*y).next()) {
                out.0.push(Do::Sum { to, a, b, minus: d.name == "sub" });
                return out.0;
            }
        }
        ("orr", [to @ Arg::Gp(w, _), Arg::Gp(_, ZERO), from @ Arg::Gp(..), rest @ ..]) if plain(rest) => {
            out.copy(*to, *from, if *w == Width::X { 8 } else { 4 });
            return out.0;
        }
        ("orr", [to @ Arg::Vec(_, arr), x @ Arg::Vec(n, _), Arg::Vec(m, _)]) if n == m => {
            out.copy(*to, *x, arranged(*arr));
            return out.0;
        }
        ("fmov", [to @ (Arg::Fp(3, _) | Arg::Gp(Width::X, _)), from @ (Arg::Fp(3, _) | Arg::Gp(Width::X, _))]) => {
            out.copy(*to, *from, 8);
            return out.0;
        }
        ("orr", [to, Arg::Gp(_, ZERO), Arg::Bits(v)]) => {
            out.know(*to, *v as i64);
            return out.0;
        }
        ("movz" | "movn", [to, Arg::Hex(v), rest @ ..]) => {
            let v = *v << if let [Arg::Shift(_, by)] = rest { *by } else { 0 };
            out.know(*to, if d.name == "movn" { !v } else { v });
            return out.0;
        }
        ("movk", [Arg::Gp(_, r), Arg::Hex(v), rest @ ..]) => {
            let at = if let [Arg::Shift(_, by)] = rest { *by } else { 0 };
            out.0.push(Do::Calc { to: *r as u8, from: *r as u8, how: Calc::Put { half: *v as u16, at } });
            return out.0;
        }
        ("and", [Arg::GpOrSp(Width::X, ZERO), Arg::Gp(_, n), Arg::Bits(_)]) => {
            out.0.push(Do::Align { to: SP, from: *n as u8 });
            return out.0;
        }
        _ => {}
    }
    let reads_all = only_reads(d.name);
    let same = matches!(a, [Arg::Vec(..), Arg::Vec(n, _), Arg::Vec(m, _)] if n == m) && matches!(d.name, "eor" | "sub" | "cmeq" | "bic");
    if !same {
        a.iter().skip(!reads_all as usize).for_each(|x| out.read(*x));
    }
    if builds_on_its_result(d.name) {
        out.read(a[0]);
    }
    if matches!(d.name, "adc" | "adcs" | "sbc" | "sbcs") {
        out.0.push(Do::Read(CARRY));
    }
    if d.name == "svc" {
        out.0.extend([Do::Read(8), Do::Set(0)]);
    }
    if !reads_all && let Some(to) = a.first() {
        out.set(*to);
    }
    if sets_flags(d.name) {
        out.0.push(Do::Set(FLAGS));
        out.0.push(match (d.name, a) {
            ("ands" | "bics", _) => Do::Know(CARRY, 0),
            ("subs", [_, _, Arg::Hex(0), ..]) => Do::Know(CARRY, 1),
            ("adds", [_, _, Arg::Hex(0), ..]) => Do::Know(CARRY, 0),
            ("subs", [_, Arg::Gp(_, n), Arg::Gp(_, m), rest @ ..]) if n == m && plain(rest) => Do::Know(CARRY, 1),
            ("adds", [_, _, Arg::Gp(_, ZERO), ..]) => Do::Know(CARRY, 0),
            _ => Do::Set(CARRY),
        });
    }
    out.0
}

const SWITCHED_VALUE: u8 = 0;
const ZEROES_A_LINE: u32 = 0xd50b_7420;

impl Arch for A64 {
    const COUNT: usize = 64;
    const STACK: u8 = SP;
    const LINK: Option<u8> = Some(LR);
    const KEPT_OF_A_VECTOR: u8 = 8;
    const WHOLE_VECTOR: u8 = 16;
    const FAILED: u8 = CARRY;
    const GIVEN: u128 = 1 << abi::THREAD.0 | 1 << Reg::X18.0;
    const KEPT_BY_A_SWITCH: u128 = 1 << Reg::FP.0 | 1 << SWITCHED_VALUE;
    const RESUMES_ABOVE: i64 = 0;
    const CHAIN_STACK: u32 = Conv::CHAIN_STACK;

    fn is_vector(r: u8) -> bool {
        r >= V
    }
    fn name(r: u8) -> String {
        match r {
            FLAGS => "the flags".into(),
            CARRY => "the carry".into(),
            r => format!("{:?}", Reg(r)),
        }
    }
    fn table_at(code: &Code, start: u32) -> Vec<u32> {
        let entries = (start..).step_by(4).map_while(|at| word(code, at)).map(|w| start as i64 + w as i32 as i64);
        entries.take_while(|to| *to != start as i64 && to % 4 == 0 && (0..code.bytes.len() as i64).contains(to)).map(|to| to as u32).collect()
    }
    fn act(code: &Code, relocs: &Relocs, at: u32) -> Result<Act, String> {
        let w = word(code, at).ok_or("runs past the end of its code")?;
        if w & !31 == ZEROES_A_LINE {
            return Ok(Act { at, len: 4, does: vec![Do::Read((w & 31) as u8)], goes: Goes::On });
        }
        let d = decode(w).ok_or_else(|| format!("{w:#010x} is no instruction"))?;
        let act = |does: Vec<Do>, goes| Ok(Act { at, len: 4, does, goes });
        let linked = relocs.get(&at).map(|r| r.target);
        let to = d.args.iter().find_map(|a| if let Arg::Target(by) = a { Some((at as i64 + by) as u32) } else { None });
        let callee = match linked {
            Some(RelocTarget::Sym(Sym::Func(f))) => Callee::Func(f),
            Some(RelocTarget::TrapOfLibrary) => return act(vec![], Goes::End),
            Some(_) => Callee::Unknown,
            None => Callee::Here(to.unwrap_or(0)),
        };
        let through = |a: &Arg| if let Arg::Gp(_, r) = a { *r as u8 } else { 0 };
        match (d.name, &d.args[..]) {
            ("brk" | "udf", _) => act(vec![], Goes::End),
            ("ret", _) => act(vec![], Goes::Return),
            ("bl", _) => act(vec![], Goes::Call(callee)),
            ("blr", [r]) => act(vec![Do::Read(through(r))], Goes::Call(Callee::Unknown)),
            ("br", [r]) => act(vec![], Goes::Through(through(r))),
            ("b", [Arg::Cond(c), ..]) => {
                let mut out = Doing::default();
                out.read(Arg::Cond(*c));
                let when = match c {
                    Cond::Hs => Some((CARRY, true)),
                    Cond::Lo => Some((CARRY, false)),
                    _ => None,
                };
                act(out.0, match callee {
                    Callee::Here(to) => Goes::Either { to, when, only: None },
                    to => Goes::LeaveIf { to, when },
                })
            }
            ("b", _) => act(vec![], match callee {
                Callee::Here(to) => Goes::To(to),
                to => Goes::Leave(to),
            }),
            ("cbz" | "cbnz" | "tbz" | "tbnz", [r, ..]) => {
                let mut out = Doing::default();
                out.read(*r);
                act(out.0, match callee {
                    Callee::Here(to) => Goes::Either { to, when: None, only: None },
                    to => Goes::LeaveIf { to, when: None },
                })
            }
            ("adr", [r, _]) => {
                let to = to.ok_or("an address without a place")?;
                let r = through(r);
                if A64::table_at(code, to).is_empty() {
                    return act(vec![Do::Set(r)], Goes::Resume(to));
                }
                act(vec![Do::Place { to: r, at: to }], Goes::On)
            }
            ("svc", _) => act(does(&d, false), Goes::System),
            _ => act(does(&d, linked.is_some()), Goes::On),
        }
    }
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> (Vec<Place>, u32) {
        let mut a = Assigner::of(conv);
        let places: Vec<Place> = params.iter().map(|p| place(a.arg(p))).collect();
        let chosen = |k: usize| given.get(k).filter(|r| **r != FuncDecl::BY_ORDER).map(|r| Place::Reg(dream_x64::Reg(*r)));
        (places.iter().enumerate().map(|(k, p)| chosen(k).unwrap_or(*p)).collect(), a.stack_bytes())
    }
    fn results(conv: Conv, tys: &[Type]) -> Vec<u8> {
        let mut a = Assigner::of(conv);
        tys.iter().filter_map(|t| if let abi::Place::Reg(r) = a.ret(*t) { Some(r.0) } else { None }).collect()
    }
    fn told(bits: u64) -> u128 {
        NOBODYS | bits as u128
    }
    fn lost(conv: Conv) -> u128 {
        abi::clobbers(conv).0 as u128
    }
    fn halves_kept(_: Conv) -> u128 {
        abi::CALLEE_SAVED_LOW_HALVES.0 as u128
    }
    fn lost_in_system(_: Os) -> u128 {
        0xfffe
    }
}

fn place(p: abi::Place) -> Place {
    match p {
        abi::Place::Reg(r) => Place::Reg(dream_x64::Reg(r.0)),
        abi::Place::Stack(o) => Place::Stack(o),
    }
}
