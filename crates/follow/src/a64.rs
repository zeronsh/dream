use crate::act::{Act, CARRY, Calc, Callee, Cell, Do, FLAGS, Goes, Only, Spot};
use crate::bits::{ADDRESS, After, BELOW, COMPARES, EQUAL, FLAGS_AT, How, In, NEGATIVE, Of, TOO_FAR, Turn, Wide, is_less, mask};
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

fn only(c: Cond) -> Option<Only> {
    let is: fn(i64) -> bool = match c {
        Cond::Eq => |f| f & EQUAL != 0,
        Cond::Ne => |f| f & EQUAL == 0,
        Cond::Lo => |f| f & BELOW != 0,
        Cond::Hs => |f| f & BELOW == 0,
        Cond::Ls => |f| f & (BELOW | EQUAL) != 0,
        Cond::Hi => |f| f & (BELOW | EQUAL) == 0,
        Cond::Mi => |f| f & NEGATIVE != 0,
        Cond::Pl => |f| f & NEGATIVE == 0,
        Cond::Vs => |f| f & TOO_FAR != 0,
        Cond::Vc => |f| f & TOO_FAR == 0,
        Cond::Lt => |f| is_less(f),
        Cond::Ge => |f| !is_less(f),
        Cond::Le => |f| f & EQUAL != 0 || is_less(f),
        Cond::Gt => |f| f & EQUAL == 0 && !is_less(f),
        _ => return None,
    };
    Some(Only { of: None, is })
}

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

fn signed_to(name: &str, to: Arg) -> u8 {
    match to {
        Arg::Gp(w, _) if ["ldrs", "ldurs", "ldps"].iter().any(|n| name.starts_with(n)) => w.bits() as u8,
        _ => 0,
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
                    if keeps_the_rest && !is_zero {
                        out.0.push(Do::Read(r));
                    }
                    out.0.push(if is_zero { Do::Clear { at: c, bytes } } else if keeps_the_rest { Do::Fill { at: c, bytes } } else { Do::Short { to: Spot::Cell(c), from: Spot::Reg(r), bytes, signed: 0 } });
                }
                (Some(c), true) => out.0.push(Do::Move { to: Spot::Cell(c), from: Spot::Reg(r), bytes }),
                (Some(_), false) if is_zero => {}
                (Some(c), false) if keeps_the_rest => out.0.extend([Do::Look { at: c, bytes }, Do::Set(r)]),
                (Some(c), false) if !is_whole => out.0.push(Do::Short { to: Spot::Reg(r), from: Spot::Cell(c), bytes, signed: signed_to(d.name, a) }),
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
        ("and", [Arg::GpOrSp(Width::X, to) | Arg::Gp(Width::X, to), Arg::Gp(_, n), Arg::Bits(by)]) if (*by as i64) < 0 && (*by as i64).trailing_zeros() + by.count_ones() == 64 => {
            out.read(a[1]);
            out.0.push(Do::Down { to: *to as u8, from: *n as u8, by: *by as i64 });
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
    if d.name == "ins" {
        out.0.extend(Doing::regs(a[0]).map(Do::Merge));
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

fn number(a: Arg) -> Option<u64> {
    match a {
        Arg::Hex(v) | Arg::Dec(v) => Some(v as u64),
        Arg::Bits(v) => Some(v),
        _ => None,
    }
}
fn general(a: Arg) -> Option<(u32, In)> {
    match a {
        Arg::Gp(w, ZERO) => Some((w.bits(), In::number(0))),
        Arg::Gp(w, n) | Arg::GpOrSp(w, n) => Some((w.bits(), In::reg(n as u8))),
        _ => None,
    }
}
fn operand(a: &[Arg]) -> Option<In> {
    if let Some(n) = number(a[0]) {
        return Some(In::number(if let Some(Arg::Shift(Shift::Lsl, by)) = a.get(1) { n << by } else { n }));
    }
    let (_, x) = general(a[0])?;
    let turn = match a.get(1) {
        None | Some(Arg::Shift(_, 0)) => None,
        Some(Arg::Shift(Shift::Lsl, by)) => Some(Turn::Left(*by)),
        Some(Arg::Shift(Shift::Lsr, by)) => Some(Turn::Right(*by)),
        Some(Arg::Shift(Shift::Asr, by)) => Some(Turn::Arithmetic(*by)),
        Some(Arg::Shift(Shift::Ror, by)) => Some(Turn::Around(*by)),
        Some(Arg::Extend(e, by)) => Some(Turn::Widen { bits: 8 << (*e as u32 & 3), signed: *e as u32 >= 4, by: *by }),
        _ => return None,
    };
    Some(In { turn, ..x })
}
fn ask(out: &mut Vec<Wide>, of: In, bits: u32, what: &'static str) {
    if let Of::Reg(..) = of.of {
        out.push(Wide::Ask { of, bits, mask: mask(bits), signed: false, what });
    }
}

fn wide(d: &Decoded) -> Vec<Wide> {
    let mut out = vec![];
    let a = &d.args[..];
    let flags = In::reg(FLAGS_AT);
    for x in a {
        match *x {
            Arg::Cond(c) if !matches!(c, Cond::Al | Cond::Nv) => ask(&mut out, flags, 64, "chooses by a comparison of"),
            Arg::Mem { base, offset } => {
                ask(&mut out, In::reg(base as u8), 64, ADDRESS);
                if let Offset::Reg { index, extend, .. } = offset
                    && index != ZERO
                {
                    ask(&mut out, In::reg(index as u8), 8 << (extend as u32 & 3), ADDRESS);
                }
            }
            _ => {}
        }
    }
    if a.iter().any(|a| matches!(a, Arg::Mem { .. })) {
        if is_atomic(d.name) || d.name.starts_with("stx") || d.name.starts_with("stlx") || d.name.starts_with("stlr") {
            let bits = |w: u32| if d.name.ends_with('b') { 8 } else if d.name.ends_with('h') { 16 } else { w };
            let skip = !is_atomic(d.name) && !d.name.starts_with("stlr");
            let data = a.iter().take_while(|a| !matches!(a, Arg::Mem { .. })).count();
            let told = is_atomic(d.name) && !d.name.starts_with("cas");
            a[..data - told as usize].iter().skip(skip as usize).for_each(|x| {
                if let Some((w, x)) = general(*x) {
                    ask(&mut out, x, bits(w), "gives memory");
                }
            });
        } else if d.name.starts_with("st") && a.iter().any(|a| matches!(a, Arg::Mem { offset: Offset::Reg { .. } | Offset::PostReg(_), .. })) {
            for (w, x) in a.iter().filter_map(|x| general(*x)) {
                ask(&mut out, x, w.min(8 * size_of(d.name, a[0]) as u32), "gives memory");
            }
        }
        return out;
    }
    let Some(&first) = a.first() else { return out };
    match (d.name, a) {
        ("cbz" | "cbnz", _) => {
            let (bits, x) = general(first).unwrap();
            ask(&mut out, x, bits, "goes by");
            return out;
        }
        ("tbz" | "tbnz", [_, k, ..]) => {
            let (Some((_, x)), Some(k)) = (general(first), number(*k)) else { return out };
            out.push(Wide::Ask { of: x, bits: 64, mask: 1 << k, signed: false, what: "goes by" });
            return out;
        }
        ("scvtf" | "ucvtf" | "fmov", [Arg::Fp(..), x, ..]) => {
            if let Some((bits, x)) = general(*x) {
                ask(&mut out, x, bits, "makes a float of");
            }
            return out;
        }
        ("ccmp" | "ccmn", [x, y, ..]) => {
            let (bits, x) = general(*x).unwrap();
            ask(&mut out, x, bits, COMPARES);
            if let Some(y) = operand(&[*y]) {
                ask(&mut out, y, bits, COMPARES);
            }
            return out;
        }
        _ => {}
    }
    let Some((bits, _)) = general(first) else { return out };
    let to = if let Arg::Gp(_, n) | Arg::GpOrSp(_, n) = first { n as u8 } else { ZERO as u8 };
    let sets_the_flags = sets_flags(d.name);
    let mut make = |how, x: In, y: In| {
        if to as u32 != ZERO || matches!(first, Arg::GpOrSp(..)) {
            out.push(Wide::Make { to, how, a: x, b: y, bits, after: After::Zeroes });
        }
        if sets_the_flags {
            let how = if let How::And = how { How::AndForFlags } else { How::Whole };
            out.push(Wide::Make { to: FLAGS_AT, how, a: x, b: y, bits, after: After::Signs });
            if d.name == "subs" {
                out.push(Wide::Compare { a: x, b: y, bits, by_and: false });
            }
        }
    };
    let of = |k: usize| a.get(k).and_then(|x| general(*x)).map(|x| x.1);
    let n = |k: usize| a.get(k).and_then(|x| number(*x)).unwrap_or(0) as u32;
    let not = |x: In| In { not: true, ..x };
    let name = d.name.trim_end_matches('s');
    match d.name {
        "add" | "adds" | "sub" | "subs" | "and" | "ands" | "orr" | "eor" | "bic" | "bics" | "orn" | "eon" => {
            let (Some(x), Some(y)) = (of(1), operand(&a[2..])) else { return out };
            match name {
                "add" => make(How::Sum, x, y),
                "sub" => make(How::Minus, x, y),
                "and" => make(How::And, x, y),
                "bic" => make(How::And, x, not(y)),
                "orr" => make(How::Or, x, y),
                "orn" => make(How::Or, x, not(y)),
                "eor" => make(How::Xor, x, y),
                _ => make(How::Xor, x, not(y)),
            }
        }
        "adc" | "adcs" | "sbc" | "sbcs" => make(How::Minus, of(1).unwrap(), of(2).unwrap()),
        "sdiv" | "udiv" | "smulh" | "umulh" | "lsrv" | "asrv" | "rorv" => {
            let (x, y) = (of(1).unwrap(), of(2).unwrap());
            let how = match d.name {
                "umulh" => How::High,
                "sdiv" | "udiv" | "smulh" => How::Whole,
                n => How::ByAnother { shrinks: n != "rorv" },
            };
            make(how, x, y);
        }
        "lslv" => make(How::ByLeft, of(1).unwrap(), of(2).unwrap()),
        "madd" | "msub" | "smaddl" | "umaddl" | "smsubl" | "umsubl" => {
            let turn = match d.name {
                "madd" | "msub" => None,
                n => Some(Turn::Widen { bits: 32, signed: n.starts_with('s'), by: 0 }),
            };
            let (x, y, z) = (In { turn, ..of(1).unwrap() }, In { turn, ..of(2).unwrap() }, of(3).unwrap());
            make(How::Times, x, y);
            if to as u32 != ZERO {
                out.push(Wide::More { to, a: z, bits, after: After::Zeroes });
            }
        }
        "csel" | "csinc" | "csinv" | "csneg" => {
            let (x, y) = (of(1).unwrap(), of(2).unwrap());
            match d.name {
                "csel" => match a[3] {
                    Arg::Cond(Cond::Lo | Cond::Ls) => make(How::IfBelow, y, x),
                    Arg::Cond(Cond::Hi | Cond::Hs) => make(How::IfAbove, y, x),
                    _ => make(How::One, x, y),
                },
                "csinv" => make(How::One, x, not(y)),
                _ if x == y && y == In::number(0) && d.name == "csinc" => make(How::Truth, x, y),
                _ => make(How::OneMoved, x, y),
            }
        }
        "ubfm" | "sbfm" | "bfm" => {
            let (r, s) = (n(2), n(3));
            let x = of(1).unwrap();
            if d.name == "bfm" {
                let (at, len) = if s >= r { (0, s - r + 1) } else { (bits - r, s + 1) };
                let x = In { turn: Some(Turn::Right(if s >= r { r } else { 0 })), ..x };
                make(How::Put { at, bits: len }, of(0).unwrap(), x);
            } else if s >= r {
                let len = s - r + 1;
                make(How::Field { at: r, bits: len, signed: d.name == "sbfm", by: 0 }, x, x);
            } else {
                make(How::Field { at: 0, bits: s + 1, signed: d.name == "sbfm", by: bits - r }, x, x);
            }
        }
        "extr" => make(How::Pair(n(3)), of(1).unwrap(), of(2).unwrap()),
        "clz" => make(How::Top, of(1).unwrap(), In::number(0)),
        "cls" => make(How::Whole, of(1).unwrap(), In::number(0)),
        "rbit" => make(How::TurnBits, of(1).unwrap(), In::number(0)),
        "rev" => make(How::TurnBytes, of(1).unwrap(), In::number(0)),
        "rev16" => make(How::TurnBytesOf(2), of(1).unwrap(), In::number(0)),
        "rev32" => make(How::TurnBytesOf(4), of(1).unwrap(), In::number(0)),
        _ if d.name.starts_with("crc32") => {
            let size = match d.name.as_bytes()[d.name.len() - 1] {
                b'b' => 8,
                b'h' => 16,
                b'w' => 32,
                _ => 64,
            };
            ask(&mut out, of(1).unwrap(), 32, "counts in");
            ask(&mut out, of(2).unwrap(), size, "counts in");
        }
        _ => {}
    }
    out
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
            return Ok(Act { at, len: 4, does: vec![Do::Read((w & 31) as u8)], wide: vec![], goes: Goes::On });
        }
        let d = decode(w).ok_or_else(|| format!("{w:#010x} is no instruction"))?;
        let act = |does: Vec<Do>, goes| Ok(Act { at, len: 4, does, wide: wide(&d), goes });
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
            ("blr", [r]) if at >= 4 && relocs.get(&(at - 4)).is_some_and(|r| r.target == RelocTarget::ThreadSlot) => act(vec![Do::Read(through(r)), Do::Read(0)], Goes::AskForThread { given: 0 }),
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
                    Callee::Here(to) => Goes::Either { to, when, only: only(*c) },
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bits::{Bits, compared, decided};

    #[test]
    fn a_jump_after_two_known_numbers_goes_where_the_numbers_say() {
        let numbers = [0, 1, 2, 7, 0x7fff_ffff, 0x8000_0000, 0xffff_fffe, 0xffff_ffff, 1 << 32, i64::MAX as u64, 1 << 63, !1, !0];
        for bits in [32, 64] {
            for (a, b) in numbers.iter().flat_map(|a| numbers.map(|b| (*a, b))) {
                let flags = compared(Bits::of(a), Bits::of(b), bits, false);
                let (a, b) = (a & mask(bits), b & mask(bits));
                let signed = |x: u64| (x << (64 - bits)) as i64 >> (64 - bits);
                let (x, y) = (signed(a), signed(b));
                let less = signed(a.wrapping_sub(b));
                let too_far = less as i128 != x as i128 - y as i128;
                for (c, goes) in [
                    (Cond::Eq, a == b),
                    (Cond::Ne, a != b),
                    (Cond::Lo, a < b),
                    (Cond::Hs, a >= b),
                    (Cond::Ls, a <= b),
                    (Cond::Hi, a > b),
                    (Cond::Mi, less < 0),
                    (Cond::Pl, less >= 0),
                    (Cond::Vs, too_far),
                    (Cond::Vc, !too_far),
                    (Cond::Lt, x < y),
                    (Cond::Ge, x >= y),
                    (Cond::Le, x <= y),
                    (Cond::Gt, x > y),
                ] {
                    assert_eq!(decided(flags, only(c).unwrap().is), Some(goes), "{a:#x} {b:#x} {bits} {c:?}");
                }
            }
        }
    }
}
