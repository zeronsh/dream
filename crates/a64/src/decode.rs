use crate::forms::{Form, find};
use crate::op::{Arr, Cond, Extend, Shift, Width};
use std::fmt;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Offset {
    Imm(i64),
    PreImm(i64),
    PostImm(i64),
    PostSize(u32),
    Reg { index: u32, extend: Extend, by: Option<u32> },
    PostReg(u32),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Arg {
    Gp(Width, u32),
    GpOrSp(Width, u32),
    Fp(u32, u32),
    Vec(u32, Arr),
    Quad(u32),
    Lane { reg: u32, log2: u32, lane: u32 },
    Many { first: u32, count: u32, arr: Arr },
    ManyLane { first: u32, log2: u32, lane: u32 },
    Hex(i64),
    Bits(u64),
    Mask(u64),
    Dec(i64),
    Code(u32),
    Shift(Shift, u32),
    Extend(Extend, u32),
    Float(f64),
    Cond(Cond),
    Target(i64),
    Page(i64),
    Mem { base: u32, offset: Offset },
    Name(&'static str),
    System(u32),
    Prefetch(u32),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Decoded {
    pub name: &'static str,
    pub word: u32,
    pub args: Vec<Arg>,
}

pub fn decode(word: u32) -> Option<Decoded> {
    let read = |f: &Form| Some(Decoded { name: f.name, word, args: f.args.iter().map(|a| a(word)).collect::<Option<_>>()? });
    find(word).find_map(read)
}

pub fn disassemble(bytes: &[u8]) -> Vec<(u32, String)> {
    let line = |(i, w): (usize, &[u8])| {
        let (at, word) = (i as u32 * 4, u32::from_le_bytes(w.try_into().unwrap()));
        (at, decode(word).map_or_else(|| format!(".word {word:#010x}"), |d| d.text(at as u64)))
    };
    bytes.chunks_exact(4).enumerate().map(line).collect()
}

fn gp(w: Width, n: u32, end: &str) -> String {
    match (w, n) {
        (Width::W, 31) => format!("w{end}"),
        (Width::X, 31) if end == "sp" => "sp".into(),
        (Width::X, 31) => format!("x{end}"),
        (Width::W, n) => format!("w{n}"),
        (Width::X, n) => format!("x{n}"),
    }
}
fn arrangement(a: Arr) -> &'static str {
    ["8b", "16b", "4h", "8h", "2s", "4s", "1d", "2d"][a as usize]
}
fn lane_name(log2: u32) -> &'static str {
    ["b", "h", "s", "d", "4b"][log2 as usize]
}
fn shift_name(s: Shift) -> &'static str {
    ["lsl", "lsr", "asr", "ror"][s as usize]
}
fn extend_name(e: Extend) -> &'static str {
    ["uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx"][e as usize]
}
pub fn cond_name(c: Cond) -> &'static str {
    ["eq", "ne", "hs", "lo", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"][c as usize]
}
fn hex(v: i64) -> String {
    if v < 0 { format!("-{:#x}", v.unsigned_abs()) } else { format!("{v:#x}") }
}
fn list(first: u32, count: u32, end: &str) -> String {
    let names: Vec<String> = (0..count).map(|k| format!("v{}.{end}", (first + k) % 32)).collect();
    format!("{{ {} }}", names.join(", "))
}

impl Arg {
    fn text(&self, at: u64) -> String {
        match *self {
            Arg::Gp(w, n) => gp(w, n, "zr"),
            Arg::GpOrSp(w, n) => gp(w, n, "sp"),
            Arg::Fp(log2, n) => format!("{}{n}", ["b", "h", "s", "d", "q"][log2 as usize]),
            Arg::Vec(n, a) => format!("v{n}.{}", arrangement(a)),
            Arg::Quad(n) => format!("v{n}.1q"),
            Arg::Lane { reg, log2, lane } => format!("v{reg}.{}[{lane}]", lane_name(log2)),
            Arg::Many { first, count, arr } => list(first, count, arrangement(arr)),
            Arg::ManyLane { first, log2, lane } => format!("{}[{lane}]", list(first, 1, lane_name(log2))),
            Arg::Hex(v) => format!("#{}", hex(v)),
            Arg::Bits(v) => format!("#{v:#x}"),
            Arg::Mask(v) => format!("#{v:#016x}"),
            Arg::Code(0) => "#0".into(),
            Arg::Code(v) => format!("#{v:#x}"),
            Arg::Dec(v) => format!("#{v}"),
            Arg::Shift(s, by) => format!("{} #{by}", shift_name(s)),
            Arg::Extend(e, 0) => extend_name(e).into(),
            Arg::Extend(e, by) => format!("{} #{by}", extend_name(e)),
            Arg::Float(v) => format!("#{v:.8}"),
            Arg::Cond(c) => cond_name(c).into(),
            Arg::Target(d) => format!("{:#x}", at.wrapping_add(d as u64)),
            Arg::Page(d) => format!("{:#x}", (at & !0xfff).wrapping_add(d as u64)),
            Arg::Name(n) => n.into(),
            Arg::System(s) => system_name(s),
            Arg::Prefetch(p) => prefetch_name(p),
            Arg::Mem { base, offset } => {
                let base = gp(Width::X, base, "sp");
                match offset {
                    Offset::Imm(0) => format!("[{base}]"),
                    Offset::Imm(v) => format!("[{base}, #{}]", hex(v)),
                    Offset::PreImm(v) => format!("[{base}, #{}]!", hex(v)),
                    Offset::PostImm(v) => format!("[{base}], #{}", hex(v)),
                    Offset::PostSize(v) => format!("[{base}], #{v}"),
                    Offset::PostReg(r) => format!("[{base}], x{r}"),
                    Offset::Reg { index, extend, by } => {
                        let w = if matches!(extend, Extend::Uxtw | Extend::Sxtw) { Width::W } else { Width::X };
                        let index = gp(w, index, "zr");
                        match (extend, by) {
                            (Extend::Uxtx, None) => format!("[{base}, {index}]"),
                            (Extend::Uxtx, Some(n)) => format!("[{base}, {index}, lsl #{n}]"),
                            (e, None) => format!("[{base}, {index}, {}]", extend_name(e)),
                            (e, Some(n)) => format!("[{base}, {index}, {} #{n}]", extend_name(e)),
                        }
                    }
                }
            }
        }
    }
}

fn system_name(s: u32) -> String {
    let known = [("NZCV", 0x5a10), ("FPCR", 0x5a20), ("FPSR", 0x5a21), ("TPIDR_EL0", 0x5e82), ("TPIDRRO_EL0", 0x5e83), ("CNTFRQ_EL0", 0x5f00), ("CNTVCT_EL0", 0x5f02)];
    match known.iter().find(|k| k.1 == s) {
        Some(k) => k.0.into(),
        None => format!("S{}_{}_C{}_C{}_{}", 2 + (s >> 14), s >> 11 & 7, s >> 7 & 15, s >> 3 & 15, s & 7),
    }
}
fn prefetch_name(p: u32) -> String {
    let (kind, level, policy) = (p >> 3, p >> 1 & 3, p & 1);
    if kind == 3 {
        return format!("#{p:#x}");
    }
    format!("{}{}{}", ["pld", "pli", "pst"][kind as usize], ["l1", "l2", "l3", "slc"][level as usize], ["keep", "strm"][policy as usize])
}

impl Decoded {
    fn is_zero(&self, k: usize) -> bool {
        matches!(self.args.get(k), Some(Arg::Gp(_, 31)))
    }
    fn number(&self, k: usize) -> i64 {
        match self.args[k] {
            Arg::Hex(v) | Arg::Dec(v) => v,
            Arg::Bits(v) => v as i64,
            _ => 0,
        }
    }
    fn width(&self) -> i64 {
        if self.word >> 31 != 0 { 64 } else { 32 }
    }

    pub fn alias(&self) -> (&'static str, Vec<Arg>) {
        let mut a = self.args.clone();
        let mut without = |k: &[usize]| {
            let mut n = 0;
            a.retain(|_| {
                n += 1;
                !k.contains(&(n - 1))
            });
            a.clone()
        };
        let sp = |k: usize| matches!(self.args[k], Arg::GpOrSp(_, 31));
        let plain = self.args.len() == 3 || self.args.get(3) == Some(&Arg::Shift(Shift::Lsl, 0));
        let all = |name| (name, self.args.clone());
        match self.name {
            "orr" if self.word >> 24 & 0x1f == 0x0a && plain && self.is_zero(1) => ("mov", without(&[1])),
            "orr" if self.word >> 23 & 0x3f == 0x24 && self.is_zero(1) && !self.move_wide_does(self.number(2) as u64) => {
                let v = self.number(2);
                ("mov", vec![self.args[0], Arg::Hex(if self.width() == 64 { v } else { v as i32 as i64 })])
            }
            "orr" if matches!(self.args[..], [Arg::Vec(..), Arg::Vec(n, _), Arg::Vec(m, _)] if n == m) => ("mov", without(&[2])),
            "add" if self.word >> 22 & 0x1ff == 0x44 && (sp(0) || sp(1)) && self.number(2) == 0 => ("mov", without(&[2])),
            "orn" if self.word >> 24 & 0x1f == 0x0a && self.is_zero(1) => ("mvn", without(&[1])),
            "not" => all("mvn"),
            "ands" if self.is_zero(0) => ("tst", without(&[0])),
            "subs" if self.is_zero(0) => ("cmp", without(&[0])),
            "adds" if self.is_zero(0) => ("cmn", without(&[0])),
            "sub" if self.word >> 24 & 0x1f == 0x0b && self.word >> 21 & 1 == 0 && self.is_zero(1) => ("neg", without(&[1])),
            "subs" if self.word >> 24 & 0x1f == 0x0b && self.word >> 21 & 1 == 0 && self.is_zero(1) => ("negs", without(&[1])),
            "sbc" if self.is_zero(1) => ("ngc", without(&[1])),
            "sbcs" if self.is_zero(1) => ("ngcs", without(&[1])),
            "madd" if self.is_zero(3) => ("mul", without(&[3])),
            "msub" if self.is_zero(3) => ("mneg", without(&[3])),
            "smaddl" if self.is_zero(3) => ("smull", without(&[3])),
            "smsubl" if self.is_zero(3) => ("smnegl", without(&[3])),
            "umaddl" if self.is_zero(3) => ("umull", without(&[3])),
            "umsubl" if self.is_zero(3) => ("umnegl", without(&[3])),
            "lslv" => all("lsl"),
            "lsrv" => all("lsr"),
            "asrv" => all("asr"),
            "rorv" => all("ror"),
            "extr" if self.args[1] == self.args[2] => ("ror", without(&[2])),
            "movz" | "movn" => self.moved(),
            "csinc" | "csinv" | "csneg" => self.selected(),
            "sbfm" | "bfm" | "ubfm" => self.field(),
            "umov" if matches!(self.args[1], Arg::Lane { log2: 2 | 3, .. }) => all("mov"),
            "ins" | "dup" if !matches!(self.args[0], Arg::Vec(..)) => all("mov"),
            _ => all(self.name),
        }
    }
    fn move_wide_does(&self, v: u64) -> bool {
        let parts = |v: u64| (0..self.width() as u32 / 16).filter(|k| v >> (16 * k) & 0xffff != 0).count();
        let inverted = if self.width() == 64 { !v } else { !v & 0xffff_ffff };
        parts(v) <= 1 || parts(inverted) <= 1
    }
    fn moved(&self) -> (&'static str, Vec<Arg>) {
        let v = (self.word >> 5 & 0xffff) as u64;
        let shift = (self.word >> 21 & 3) * 16;
        let wide = self.width() == 64;
        if v == 0 && shift != 0 || self.name == "movn" && v == 0xffff && !wide {
            return (self.name, self.args.clone());
        }
        let v = if self.name == "movn" { !(v << shift) } else { v << shift };
        ("mov", vec![self.args[0], Arg::Hex(if wide { v as i64 } else { v as i32 as i64 })])
    }
    fn selected(&self) -> (&'static str, Vec<Arg>) {
        let Arg::Cond(c) = self.args[3] else { unreachable!() };
        let (set, one) = [("cset", "cinc"), ("csetm", "cinv"), ("", "cneg")][["csinc", "csinv", "csneg"].iter().position(|n| *n == self.name).unwrap()];
        if self.args[1] != self.args[2] || matches!(c, Cond::Al | Cond::Nv) {
            return (self.name, self.args.clone());
        }
        let c = Arg::Cond(c.negate());
        if !self.is_zero(1) || set.is_empty() { (one, vec![self.args[0], self.args[1], c]) } else { (set, vec![self.args[0], c]) }
    }
    fn field(&self) -> (&'static str, Vec<Arg>) {
        let (r, s, bits) = (self.number(2), self.number(3), self.width());
        let kind = ["sbfm", "bfm", "ubfm"].iter().position(|n| *n == self.name).unwrap();
        let [d, n, ..] = self.args[..] else { unreachable!() };
        let narrow = |a: Arg| if let Arg::Gp(_, n) = a { Arg::Gp(Width::W, n) } else { a };
        if kind != 1 && s == bits - 1 {
            return (if kind == 0 { "asr" } else { "lsr" }, vec![d, n, Arg::Dec(r)]);
        }
        if kind == 2 && s + 1 == r {
            return ("lsl", vec![d, n, Arg::Dec(bits - 1 - s)]);
        }
        let extended = match (kind, r, s) {
            (0, 0, 7) => Some("sxtb"),
            (0, 0, 15) => Some("sxth"),
            (0, 0, 31) => Some("sxtw"),
            (2, 0, 7) if bits == 32 => Some("uxtb"),
            (2, 0, 15) if bits == 32 => Some("uxth"),
            _ => None,
        };
        if let Some(name) = extended {
            return (name, vec![d, narrow(n)]);
        }
        if s < r {
            return (["sbfiz", "bfi", "ubfiz"][kind], vec![d, n, Arg::Dec(bits - r), Arg::Dec(s + 1)]);
        }
        (["sbfx", "bfxil", "ubfx"][kind], vec![d, n, Arg::Dec(r), Arg::Dec(s - r + 1)])
    }

    pub fn plain(&self, at: u64) -> String {
        let args: Vec<String> = self.args.iter().filter(|a| **a != Arg::Shift(Shift::Lsl, 0)).map(|a| a.text(at)).collect();
        format!("{} {}", self.name, args.join(", "))
    }
    pub fn text(&self, at: u64) -> String {
        let (name, args) = self.alias();
        if name == "b" && args.len() == 2 {
            let Arg::Cond(c) = args[0] else { unreachable!() };
            return format!("b.{} {}", cond_name(c), args[1].text(at));
        }
        if name == "ret" && args == [Arg::Gp(Width::X, 30)] {
            return "ret".into();
        }
        if self.word & 0x3fa0_8c1f == 0x3820_001f {
            return format!("st{} {}, {}", &name[2..], args[0].text(at), args[2].text(at));
        }
        let args: Vec<String> = args.iter().filter(|a| **a != Arg::Shift(Shift::Lsl, 0)).map(|a| a.text(at)).collect();
        if args.is_empty() { name.into() } else { format!("{name} {}", args.join(", ")) }
    }
}
impl fmt::Display for Decoded {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text(0))
    }
}

pub fn shapes() -> impl Iterator<Item = (&'static str, u32, u32)> {
    crate::forms::shapes()
}
