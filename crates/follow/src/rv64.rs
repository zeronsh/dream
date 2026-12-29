use crate::act::{Act, CARRY, Calc, Callee, Cell, Do, FLAGS, Goes, Only, LANES_OF, Spot};
use crate::whole::{Arch, Relocs, table};
use dream_ir::{Conv, FuncDecl, Param, Sym, Type};
use dream_obj::{Code, Os, RelocKind, RelocTarget};
use dream_rv64::abi::{self, Assigner, Reg};
use dream_rv64::compress::{distance_of, expand, is_short};
use dream_rv64::decode::find;
use dream_rv64::imm::store_distance;
use dream_x64::abi::Place;

const ZERO: u8 = Reg::ZERO.0;
const RA: u8 = Reg::RA.0;
const SP: u8 = Reg::SP.0;
const T6: u8 = Reg::T6.0;
const F: u8 = 32;
const V: u8 = 64;
const VECTORS: u128 = 0xffff_ffff << V;
const NOBODYS: u128 = 1 << RA | 1 << Reg::T5.0 | 1 << T6 | 1 << abi::FLOAT_SCRATCH.0;
const LONGEST_WAY_THROUGH_A_TABLE: u32 = 24;

pub struct Rv64;

fn word(code: &Code, at: u32) -> Result<(u32, u32), String> {
    let part = |at: u32| code.bytes.get(at as usize..at as usize + 2).map(|b| u16::from_le_bytes([b[0], b[1]]) as u32).ok_or("runs past the end of its code");
    let low = part(at)?;
    match is_short(low as u8) {
        true if low == 0 => Ok((0, 2)),
        true => expand(low as u16).map(|w| (w, 2)).ok_or_else(|| format!("{low:#06x} is no instruction")),
        false => Ok((low | part(at + 2)? << 16, 4)),
    }
}
fn first(w: u32) -> u8 {
    (w >> 7 & 31) as u8
}
fn second(w: u32) -> u8 {
    (w >> 15 & 31) as u8
}
fn third(w: u32) -> u8 {
    (w >> 20 & 31) as u8
}

#[derive(Default)]
struct Doing(Vec<Do>);
impl Doing {
    fn read(&mut self, r: u8) {
        if r != ZERO {
            self.0.push(Do::Read(r));
        }
    }
    fn set(&mut self, r: u8) {
        if r != ZERO {
            self.0.push(Do::Set(r));
        }
    }
    fn put(&mut self, d: Do, to: u8) {
        if to != ZERO {
            self.0.push(d);
        }
    }
    fn copy(&mut self, to: u8, from: u8, bytes: u8) {
        match from {
            ZERO => self.put(Do::Know(to, 0), to),
            _ => self.put(Do::Move { to: Spot::Reg(to), from: Spot::Reg(from), bytes }, to),
        }
    }
}

fn load(out: &mut Doing, to: u8, at: Cell, bytes: u8) {
    out.read(at.base);
    if bytes >= 4 {
        return out.0.push(Do::Move { to: Spot::Reg(to), from: Spot::Cell(at), bytes });
    }
    out.0.push(Do::Look { at, bytes });
    out.set(to);
}
fn store(out: &mut Doing, from: u8, at: Cell, bytes: u8) {
    out.read(at.base);
    if from != ZERO && bytes >= 4 {
        return out.0.push(Do::Move { to: Spot::Cell(at), from: Spot::Reg(from), bytes });
    }
    out.read(from);
    out.0.push(Do::Fill { at, bytes });
}

fn is_one_register(name: &str) -> bool {
    name.starts_with("vms") || name.starts_with("vmf") || name.starts_with("vred") || name.starts_with("vfred") || matches!(name, "vmv.s.x" | "vfmv.s.f" | "vmandn.mm" | "vmand.mm" | "vmor.mm" | "vmxor.mm" | "vmnand.mm")
}

fn of_vectors(out: &mut Doing, w: u32, name: &str, args: &str) {
    if args.ends_with(['N', 'M']) && (args.ends_with('N') || w >> 25 & 1 == 0) {
        out.read(V);
    }
    if let Some(size) = matches!(args, "v,b,M").then_some(w >> 12 & 7) {
        let bytes = LANES_OF + if size == 0 { 0 } else { size as u8 - 4 };
        let at = Cell { base: second(w), disp: 0 };
        out.0.push(Do::ByLanes);
        return if name.starts_with("vl") { load(out, V + first(w), at, bytes) } else { store(out, V + first(w), at, bytes) };
    }
    let whole = match name {
        "vmv1r.v" => 1,
        "vmv2r.v" => 2,
        "vmv4r.v" => 4,
        _ => 0,
    };
    if whole != 0 {
        return (0..whole).for_each(|k| out.copy(V + first(w) + k, V + third(w) + k, 16));
    }
    if args == "v,b,t,M" {
        out.read(second(w));
        out.read(third(w));
        out.0.push(Do::ByLanes);
        return out.0.push(Do::Group { to: V + first(w), wider: false });
    }
    out.0.push(Do::ByLanes);
    let accumulates = args.starts_with("v,x,w") || args.starts_with("v,S,w");
    for c in args.bytes() {
        match c {
            b's' => out.read(second(w)),
            b't' => out.read(third(w)),
            b'S' => out.read(F + second(w)),
            b'x' => out.read(V + second(w)),
            b'w' => out.read(V + third(w)),
            b'v' if accumulates => out.read(V + first(w)),
            _ => {}
        }
    }
    match args.as_bytes()[0] {
        b'd' => out.set(first(w)),
        b'D' => out.set(F + first(w)),
        _ if is_one_register(name) => out.set(V + first(w)),
        _ => out.0.push(Do::Group { to: V + first(w), wider: name.starts_with("vw") || name.starts_with("vfw") }),
    }
}

fn does(w: u32, name: &str, args: &str) -> Vec<Do> {
    let mut out = Doing::default();
    let (d, s, t) = (first(w), second(w), third(w));
    let imm = (w as i32 >> 20) as i64;
    let bytes = 1u8 << (w >> 12 & 3);
    match (name, args) {
        ("addi", _) if s == ZERO => out.put(Do::Know(d, imm), d),
        ("addi", _) if imm == 0 => out.copy(d, s, 8),
        ("addi", _) => out.put(Do::Add { to: d, from: s, by: imm }, d),
        ("addiw", _) if s == ZERO => out.put(Do::Know(d, imm), d),
        ("addiw", _) => out.put(Do::Calc { to: d, from: s, how: Calc::AddWord(imm) }, d),
        ("slli", _) if s != ZERO => out.put(Do::Calc { to: d, from: s, how: Calc::Left(imm as u32 & 63) }, d),
        ("srli", _) if s != ZERO => out.put(Do::Calc { to: d, from: s, how: Calc::Right(imm as u32 & 63) }, d),
        ("lui", _) => out.put(Do::Know(d, (w & !0xfff) as i32 as i64), d),
        ("add", _) if s == ZERO || t == ZERO => out.copy(d, s | t, 8),
        ("add" | "sub", _) if s != ZERO && t != ZERO => out.put(Do::Sum { to: d, a: s, b: t, minus: name == "sub" }, d),
        ("and", _) if s != ZERO && t != ZERO => out.put(Do::Round { to: d, a: s, b: t }, d),
        ("fsgnj.d", _) if s == t => out.copy(F + d, F + s, 8),
        ("fmv.x.d", _) => out.copy(d, F + s, 8),
        ("fmv.d.x", _) if s != ZERO => out.copy(F + d, s, 8),
        (_, "d,o") => load(&mut out, d, Cell { base: s, disp: imm }, bytes),
        (_, "D,o") => load(&mut out, F + d, Cell { base: s, disp: imm }, bytes),
        (_, "t,q") => store(&mut out, t, Cell { base: s, disp: store_distance(w) as i64 }, bytes),
        (_, "T,q") => store(&mut out, F + t, Cell { base: s, disp: store_distance(w) as i64 }, bytes),
        ("vsetivli" | "vsetvli", _) => {
            if name == "vsetvli" {
                out.read(s);
            }
            out.0.push(Do::Lanes { count: s, from: (name == "vsetvli").then_some(s), kind: (w >> 20 & 0x3ff) as u16 });
            out.set(d);
        }
        _ if name.starts_with('v') => of_vectors(&mut out, w, name, args),
        _ => {
            for c in args.bytes() {
                match c {
                    b's' | b'b' => out.read(s),
                    b't' => out.read(t),
                    b'S' => out.read(F + s),
                    b'T' => out.read(F + t),
                    b'R' => out.read(F + (w >> 27) as u8),
                    _ => {}
                }
            }
            if w & 0x7f == 0x2f && !name.starts_with("lr") {
                out.0.push(Do::Fill { at: Cell { base: s, disp: 0 }, bytes: bytes });
            }
            match args.as_bytes().first() {
                Some(b'd') => out.set(d),
                Some(b'D') => out.set(F + d),
                _ => {}
            }
        }
    }
    out.0
}

fn pair(code: &Code, relocs: &Relocs, at: u32) -> Result<Option<Act>, String> {
    let (w, _) = word(code, at)?;
    if w & 0x7f != 0x17 {
        return Ok(None);
    }
    let (next, _) = word(code, at + 4)?;
    let (base, d) = (first(w), first(next));
    let mut out = Doing::default();
    let is_jump = next & 0x7f == 0x67;
    let act = |does: Doing, goes| Ok(Some(Act { at, len: 8, does: does.0, goes }));
    let Some(r) = relocs.get(&at) else {
        if !is_jump || second(next) != base {
            return Err("an address without a target".into());
        }
        let to = (at as i64 + ((w & !0xfff) as i32 as i64) + (next as i32 >> 20) as i64) as u32;
        out.set(base);
        return act(out, if d == ZERO { Goes::To(to) } else { Goes::Call(Callee::Here(to)) });
    };
    if r.kind == RelocKind::FarCall {
        let callee = match r.target {
            RelocTarget::TrapOfLibrary => return act(out, Goes::End),
            RelocTarget::Sym(Sym::Func(f)) => Callee::Func(f),
            _ => Callee::Unknown,
        };
        return act(out, if d == ZERO { Goes::Leave(callee) } else { Goes::Call(callee) });
    }
    out.set(base);
    let form = find(next).ok_or("an address nobody uses")?;
    match form.args {
        "d,s,i" | "d,o" => out.set(d),
        "D,o" => out.set(F + d),
        "t,q" => out.read(third(next)),
        "T,q" => out.read(F + third(next)),
        _ => return Err("an address nobody uses".into()),
    }
    act(out, if let RelocTarget::Code(to) = r.target { Goes::Resume(to) } else { Goes::On })
}

fn table_before(code: &Code, at: u32) -> Option<u32> {
    let near = code.relocs.iter().filter(|r| r.kind == RelocKind::FarPair && r.offset < at && r.offset + LONGEST_WAY_THROUGH_A_TABLE >= at).max_by_key(|r| r.offset)?;
    let RelocTarget::Rodata(o) = near.target else { return None };
    let start = (o as i64 + near.addend) as u32;
    (first(word(code, near.offset).ok()?.0) == T6 && code.rodata_relocs.iter().any(|r| r.offset == start)).then_some(start)
}

impl Arch for Rv64 {
    const COUNT: usize = 96;
    const STACK: u8 = SP;
    const LINK: Option<u8> = Some(RA);
    const KEPT_OF_A_VECTOR: u8 = 16;
    const WHOLE_VECTOR: u8 = 16;
    const FAILED: u8 = abi::FAILED.0;
    const GIVEN: u128 = 1 << abi::THREAD.0 | 1 << Reg::TP.0 | 1 << Reg::GP.0;
    const KEPT_BY_A_SWITCH: u128 = 1 << abi::FRAME.0 | 1 << Reg::A0.0 | 1 << Reg::ZERO.0;
    const RESUMES_ABOVE: i64 = abi::SWITCH_IMAGE as i64;
    const CHAIN_STACK: u32 = abi::CHAIN_STACK;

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
    fn act(code: &Code, relocs: &Relocs, at: u32) -> Result<Act, String> {
        if let Some(act) = pair(code, relocs, at)? {
            return Ok(act);
        }
        let (w, len) = word(code, at)?;
        let act = |does: Vec<Do>, goes| Ok(Act { at, len, does, goes });
        if w == 0 {
            return act(vec![], Goes::End);
        }
        let form = find(w).ok_or_else(|| format!("{w:#010x} is no instruction"))?;
        let (d, s, t) = (first(w), second(w), third(w));
        let to = distance_of(w).map(|by| at.wrapping_add_signed(by));
        let mut out = Doing::default();
        match form.name {
            "ecall" => {
                out.read(Reg::A7.0);
                out.set(Reg::A0.0);
                act(out.0, Goes::System)
            }
            "ebreak" | "unimp" => act(vec![], Goes::End),
            "jal" => act(vec![], if d == ZERO { Goes::To(to.unwrap()) } else { Goes::Call(Callee::Here(to.unwrap())) }),
            "jalr" if d == ZERO && s == RA => act(vec![], Goes::Return),
            "jalr" => {
                out.read(s);
                let goes = match table_before(code, at) {
                    _ if d != ZERO => Goes::Call(Callee::Unknown),
                    Some(start) => Goes::Table(table(code, start)),
                    None => Goes::Leave(Callee::Unknown),
                };
                act(out.0, goes)
            }
            "bne" if s == SP && to.unwrap() < at => act(vec![], Goes::Grows { until: t }),
            _ if form.args == "s,t,p" => {
                out.read(s);
                out.read(t);
                let when = match form.name {
                    "beq" if t == ZERO => Some((s, false)),
                    "bne" if t == ZERO => Some((s, true)),
                    _ => None,
                };
                let is: fn(i64, i64) -> bool = match form.name {
                    "beq" => |a, b| a == b,
                    "bne" => |a, b| a != b,
                    "blt" => |a, b| a < b,
                    "bge" => |a, b| a >= b,
                    "bltu" => |a, b| (a as u64) < b as u64,
                    "bgeu" => |a, b| a as u64 >= b as u64,
                    _ => return Err("a comparison nobody here knows".into()),
                };
                act(out.0, Goes::Either { to: to.unwrap(), when, only: Some(Only { a: s, b: t, is }) })
            }
            _ => act(does(w, form.name, form.args), Goes::On),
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
        NOBODYS | (bits & !abi::SOME_VECTORS) as u128 | if bits & abi::SOME_VECTORS != 0 { VECTORS } else { 0 }
    }
    fn lost(conv: Conv) -> u128 {
        abi::clobbers(conv).0 as u128 | VECTORS
    }
    fn halves_kept(_: Conv) -> u128 {
        0
    }
    fn lost_in_system(_: Os) -> u128 {
        VECTORS
    }
}

fn place(p: abi::Place) -> Place {
    match p {
        abi::Place::Reg(r) => Place::Reg(dream_x64::Reg(r.0)),
        abi::Place::Stack(o) => Place::Stack(o),
    }
}
