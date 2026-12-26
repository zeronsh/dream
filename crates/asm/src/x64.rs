use crate::text::{Bad, Line, R, Tok, bad, lines};
use crate::{File, Operand, Reg};
use std::collections::HashMap;
use std::sync::OnceLock;

const TABLE: &str = include_str!("x64.table");
const OLD: [&str; 8] = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
const HIGH: [&str; 4] = ["ah", "ch", "dh", "bh"];
const LOW: [&str; 8] = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"];
const CONDITIONS: [&[&str]; 16] = [
    &["o"],
    &["no"],
    &["b", "c", "nae"],
    &["ae", "nb", "nc"],
    &["e", "z"],
    &["ne", "nz"],
    &["be", "na"],
    &["a", "nbe"],
    &["s"],
    &["ns"],
    &["p", "pe"],
    &["np", "po"],
    &["l", "nge"],
    &["ge", "nl"],
    &["le", "ng"],
    &["g", "nle"],
];
const SIZES: [(&str, u16); 8] = [("byte", 1), ("word", 2), ("dword", 4), ("qword", 8), ("tbyte", 10), ("xmmword", 16), ("ymmword", 32), ("zmmword", 64)];
const SP: u8 = 4;

struct Form {
    kind: u8,
    prefix: u8,
    map: u8,
    wide: bool,
    length: u8,
    opcode: u8,
    digit: Option<u8>,
    imm: u8,
    reg_in_imm: bool,
    roles: Vec<u8>,
    shapes: Vec<Vec<Shape>>,
    scale: u8,
    broadcast: u8,
    flags: Vec<u8>,
    raw: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Shape {
    Reg(u8),
    Cl,
    Mem(u16),
    Many(u8),
    Imm,
}

#[derive(Clone, PartialEq, Debug)]
enum Arg {
    Reg { reg: Reg, size: u8, high: bool },
    Imm(i64),
    Mem(Mem),
}
#[derive(Clone, PartialEq, Debug, Default)]
struct Mem {
    size: u16,
    base: Option<u8>,
    index: Option<(Reg, u8, u8)>,
    disp: i64,
    label: Option<String>,
    segment: u8,
}
#[derive(Default, Debug)]
struct Decor {
    mask: u8,
    zero: bool,
    broadcast: u8,
    round: Option<u8>,
    sae: bool,
}

enum Piece {
    Label(String),
    Bytes(Vec<u8>, Option<(usize, String, u32)>),
    Jump { short: Vec<u8>, near: Vec<u8>, to: String, at: u32 },
}

pub(crate) struct Seen {
    pub regs: Vec<(Reg, u32)>,
    pub changed: Vec<(Reg, u32)>,
    pub names: Vec<(String, u32, bool)>,
    pub implied: Vec<(&'static str, Reg, u32)>,
    pub jumps: bool,
    pub stack: Option<u32>,
    pub memory: Option<u32>,
    pub writes: Option<u32>,
    pub system: Option<u32>,
    pub raw: bool,
    pub apart: bool,
    pub newer: Option<(String, u32)>,
}
impl Seen {
    pub(crate) fn new() -> Seen {
        Seen { regs: vec![], changed: vec![], names: vec![], implied: vec![], jumps: false, stack: None, memory: None, writes: None, system: None, raw: false, apart: false, newer: None }
    }
}

fn table() -> &'static HashMap<&'static str, &'static str> {
    static T: OnceLock<HashMap<&'static str, &'static str>> = OnceLock::new();
    T.get_or_init(|| TABLE.lines().filter_map(|l| l.split_once(' ')).collect())
}

pub(crate) fn mnemonics() -> impl Iterator<Item = &'static str> {
    TABLE.lines().filter_map(|l| l.split(' ').next())
}

fn shape(s: &str) -> Shape {
    match s.as_bytes() {
        [b'v', k] => Shape::Many(match k {
            b'x' => 16,
            b'y' => 32,
            _ => 64,
        }),
        [b'm', n @ ..] => Shape::Mem(std::str::from_utf8(n).unwrap().parse::<u16>().map_or(0, |n| n / 8)),
        [b'i', ..] => Shape::Imm,
        [b'c'] => Shape::Cl,
        [k] => Shape::Reg(match k {
            b'b' => 1,
            b'w' => 2,
            b'd' => 4,
            b'q' => 8,
            b'x' => 16,
            b'y' => 32,
            b'z' => 64,
            _ => 0,
        }),
        _ => unreachable!("{s}"),
    }
}

fn form(s: &str) -> Form {
    let hex = |s: &str| u8::from_str_radix(s, 16).unwrap();
    let kind = s.as_bytes()[0];
    if kind == b'R' {
        let raw = (1..s.len()).step_by(2).map(|i| hex(&s[i..i + 2])).collect();
        return Form { kind, prefix: 0, map: 0, wide: false, length: 0, opcode: 0, digit: None, imm: 0, reg_in_imm: false, roles: vec![], shapes: vec![], scale: 0, broadcast: 0, flags: vec![], raw };
    }
    let mut parts = s.split('.');
    let head = parts.next().unwrap();
    let c = |i: usize| head.as_bytes()[i] - b'0';
    let roles = parts.next().unwrap().bytes().collect();
    let shapes = parts.next().unwrap();
    let shapes = if shapes.is_empty() { vec![] } else { shapes.split(',').map(|a| a.split('|').map(shape).collect()).collect() };
    let more = parts.next().unwrap_or("");
    let digits = |s: &str| s.bytes().take_while(u8::is_ascii_digit).count();
    let n = digits(more);
    let (scale, more) = (more[..n].parse().unwrap_or(0), &more[n..]);
    let (broadcast, flags) = match more.strip_prefix('b') {
        Some(m) => (m[..digits(m)].parse().unwrap(), &m[digits(m)..]),
        None => (0, more),
    };
    Form {
        kind,
        prefix: c(1),
        map: c(2),
        wide: c(3) == 1,
        length: c(4),
        opcode: hex(&head[5..7]),
        digit: (head.as_bytes()[7] != b'-').then(|| c(7)),
        imm: c(8),
        reg_in_imm: head.ends_with('i'),
        roles,
        shapes,
        scale,
        broadcast,
        flags: flags.bytes().collect(),
        raw: vec![],
    }
}

pub(crate) fn register(name: &str) -> Option<(Reg, u8, bool)> {
    let all = |k: usize, size: u8| Some((Reg::general(k as u8), size, false));
    let at = |l: &[&str], n: &str| l.iter().position(|x| *x == n);
    if let Some(k) = at(&LOW, name) {
        return all(k, 1);
    }
    if let Some(k) = at(&HIGH, name) {
        return Some((Reg::general(k as u8), 1, true));
    }
    if let Some(k) = at(&OLD, name) {
        return all(k, 2);
    }
    let numbered = |s: &str, most: u8| s.parse::<u8>().ok().filter(|n| *n < most && n.to_string() == s);
    for (prefix, size) in [("xmm", 16), ("ymm", 32), ("zmm", 64)] {
        if let Some(n) = name.strip_prefix(prefix).and_then(|s| numbered(s, 32)) {
            return Some((Reg::vector(n), size, false));
        }
    }
    if let Some(n) = name.strip_prefix('k').and_then(|s| numbered(s, 8)) {
        return Some((Reg { file: File::Mask, n }, 0, false));
    }
    let rest = name.strip_prefix('r');
    if let Some(k) = rest.and_then(|r| at(&OLD, r)) {
        return all(k, 8);
    }
    if let Some(k) = name.strip_prefix('e').and_then(|r| at(&OLD, r)) {
        return all(k, 4);
    }
    let rest = rest?;
    let (n, size) = match rest.as_bytes().last()? {
        b'b' => (&rest[..rest.len() - 1], 1),
        b'w' => (&rest[..rest.len() - 1], 2),
        b'd' => (&rest[..rest.len() - 1], 4),
        _ => (rest, 8),
    };
    numbered(n, 16).filter(|n| *n >= 8).and_then(|n| all(n as usize, size))
}

fn implied(name: &str, repeats: bool, args: usize) -> (&'static [Reg], &'static [Reg]) {
    const A: Reg = Reg::general(0);
    const C: Reg = Reg::general(1);
    const D: Reg = Reg::general(2);
    const B: Reg = Reg::general(3);
    const S: Reg = Reg::general(6);
    const T: Reg = Reg::general(7);
    const X0: Reg = Reg::vector(0);
    const R11: Reg = Reg::general(11);
    const UPPER: &[Reg] = &{
        let mut all = [X0; 16];
        let mut i = 0;
        while i < 16 {
            all[i] = Reg::vector(i as u8);
            i += 1;
        }
        all
    };
    match name {
        "cpuid" => (&[A, C], &[A, B, C, D]),
        "rdtsc" => (&[], &[A, D]),
        "rdtscp" => (&[], &[A, C, D]),
        "rdpmc" | "rdmsr" | "xgetbv" => (&[C], &[A, D]),
        "wrmsr" | "xsetbv" => (&[A, C, D], &[]),
        "xsave" | "xsaveopt" | "xsavec" | "xsaves" | "xsave64" | "xsaveopt64" | "xsavec64" | "xsaves64" => (&[A, D], &[]),
        "xrstor" | "xrstors" | "xrstor64" | "xrstors64" => (&[A, D], UPPER),
        "fxrstor" | "fxrstor64" | "vzeroupper" | "vzeroall" => (&[], UPPER),
        "syscall" => (&[A], &[A, C, R11]),
        "mul" => (&[A], &[A, D]),
        "imul" if args == 1 => (&[A], &[A, D]),
        "div" | "idiv" => (&[A, D], &[A, D]),
        "mulx" => (&[D], &[]),
        "cmpxchg" => (&[A], &[A]),
        "cmpxchg8b" | "cmpxchg16b" => (&[A, B, C, D], &[A, D]),
        "cbw" | "cwde" | "cdqe" | "xlatb" | "lahf" => (&[A], &[A]),
        "sahf" | "clzero" => (&[A], &[]),
        "cwd" | "cdq" | "cqo" => (&[A], &[D]),
        "lodsb" | "lodsw" | "lodsd" | "lodsq" if args == 0 => if repeats { (&[S, C], &[A, S, C]) } else { (&[S], &[A, S]) },
        "stosb" | "stosw" | "stosd" | "stosq" if args == 0 => if repeats { (&[A, T, C], &[T, C]) } else { (&[A, T], &[T]) },
        "movsb" | "movsw" | "movsd" | "movsq" | "cmpsb" | "cmpsw" | "cmpsd" | "cmpsq" if args == 0 => if repeats { (&[S, T, C], &[S, T, C]) } else { (&[S, T], &[S, T]) },
        "scasb" | "scasw" | "scasd" | "scasq" if args == 0 => if repeats { (&[A, T, C], &[T, C]) } else { (&[A, T], &[T]) },
        "pcmpestri" | "vpcmpestri" => (&[A, D], &[C]),
        "pcmpestrm" | "vpcmpestrm" => (&[A, D], &[X0]),
        "pcmpistri" | "vpcmpistri" => (&[], &[C]),
        "pcmpistrm" | "vpcmpistrm" => (&[], &[X0]),
        "blendvps" | "blendvpd" | "pblendvb" | "sha256rnds2" => (&[X0], &[]),
        "maskmovdqu" | "vmaskmovdqu" => (&[T], &[]),
        "monitor" | "monitorx" => (&[A, C, D], &[]),
        "mwait" => (&[A, C], &[]),
        "mwaitx" => (&[A, B, C], &[]),
        "umwait" | "tpause" => (&[A, D], &[]),
        "rdpkru" => (&[C], &[A, D]),
        "wrpkru" => (&[A, C, D], &[]),
        "loop" | "loope" | "loopne" => (&[C], &[C]),
        "jrcxz" => (&[C], &[]),
        "xbegin" => (&[], &[A]),
        _ => (&[], &[]),
    }
}
fn only_reads(name: &str) -> bool {
    let name = name.strip_prefix('v').unwrap_or(name);
    matches!(name, "cmp" | "test" | "bt" | "comiss" | "comisd" | "ucomiss" | "ucomisd" | "ptest" | "testps" | "testpd" | "push" | "call" | "jmp" | "mul" | "div" | "idiv" | "out" | "kortestb" | "kortestw" | "kortestd" | "kortestq" | "ktestb" | "ktestw" | "ktestd" | "ktestq" | "pcmpestri" | "pcmpestrm" | "pcmpistri" | "pcmpistrm" | "wrfsbase" | "wrgsbase" | "maskmovdqu" | "umonitor" | "umwait" | "tpause" | "invpcid" | "enqcmd" | "enqcmds" | "movdir64b" | "ptwrite" | "incsspd" | "incsspq" | "senduipi")
        || matches!(name, "comish" | "ucomish")
}
fn uses_the_stack(name: &str) -> bool {
    matches!(name, "push" | "pop" | "call" | "pushfq" | "popfq" | "pushf" | "popf" | "leave" | "enter")
}
fn beyond_registers(name: &str, args: usize) -> bool {
    if args == 0 {
        return !matches!(name, "cbw" | "cwde" | "cdqe" | "cwd" | "cdq" | "cqo" | "clc" | "stc" | "cmc" | "cld" | "std" | "cpuid" | "emms" | "endbr64" | "lahf" | "sahf" | "nop" | "ud0" | "ud1" | "ud2" | "vzeroall" | "vzeroupper" | "xgetbv" | "int3");
    }
    name.starts_with('f') || name.starts_with("rd") || name.starts_with("wr") || name.starts_with("inv") || name.starts_with("vm") && !name.starts_with("vmov") && !name.starts_with("vmp") && !name.starts_with("vmax") && !name.starts_with("vmin") && !name.starts_with("vmul")
        || matches!(name, "clzero" | "call" | "encodekey128" | "encodekey256" | "in" | "incsspd" | "incsspq" | "int" | "lar" | "lkgs" | "lldt" | "lmsw" | "loadiwkey" | "lsl" | "ltr" | "maskmovdqu" | "monitor" | "monitorx" | "mwait" | "mwaitx" | "out" | "pop" | "ptwrite" | "push" | "senduipi" | "sldt" | "smsw" | "str" | "tpause" | "umonitor" | "umwait" | "urdmsr" | "uwrmsr" | "verr" | "verw" | "vp2intersectd" | "vp2intersectq" | "xbegin")
}
fn single_operand_source(name: &str) -> bool {
    matches!(name, "imul" | "fld" | "fild" | "fldcw" | "ldmxcsr" | "vldmxcsr" | "xrstor" | "xrstors" | "xrstor64" | "xrstors64" | "fxrstor" | "fxrstor64" | "clflush" | "clflushopt" | "clwb" | "cldemote" | "fadd" | "fsub" | "fsubr" | "fmul" | "fdiv" | "fdivr" | "fcom" | "fcomp" | "fiadd" | "fisub" | "fisubr" | "fimul" | "fidiv" | "fidivr" | "ficom" | "ficomp" | "lgdt" | "lidt")
}
fn implied_memory(name: &str, args: usize) -> (bool, bool) {
    let string = args == 0 && matches!(name.as_bytes().last(), Some(b'b' | b'w' | b'd' | b'q'));
    match name {
        "maskmovdqu" | "vmaskmovdqu" => (true, true),
        "xlatb" => (true, false),
        _ if string && (name.starts_with("lods") || name.starts_with("cmps") || name.starts_with("scas")) => (true, false),
        _ if string && (name.starts_with("movs") || name.starts_with("stos")) => (true, true),
        _ => (false, false),
    }
}
fn leaves(name: &str) -> bool {
    matches!(name, "ret" | "retf" | "iretq" | "iretd" | "iret" | "sysretq" | "sysretl" | "sysexit" | "retfq")
}

struct Reader<'a> {
    operands: &'a [Operand],
    regs: &'a [Reg],
    labels: &'a [String],
    seen: Seen,
}
impl Reader<'_> {
    fn reg(&mut self, w: &str, at: u32) -> Option<(Reg, u8, bool, bool)> {
        let (name, view) = w.split_once('.').map_or((w, None), |(n, v)| (n, Some(v)));
        if let Some(k) = self.operands.iter().position(|o| o.name == name) {
            let (o, r) = (&self.operands[k], self.regs[k]);
            let size = match (view, o.file) {
                (None, File::Vector) => o.bytes.max(16),
                (None, File::General) => o.bytes,
                (None, File::Mask) => 0,
                (Some("b"), File::General) => 1,
                (Some("w"), File::General) => 2,
                (Some("d"), File::General) => 4,
                (Some("q"), File::General) => 8,
                (Some("x"), File::Vector) => 16,
                (Some("y"), File::Vector) => 32,
                (Some("z"), File::Vector) => 64,
                _ => return None,
            };
            self.seen.names.push((name.to_string(), at, false));
            return Some((r, size, false, true));
        }
        let (reg, size, high) = register(w)?;
        self.seen.regs.push((reg, at));
        Some((reg, size, high, false))
    }
    fn mem(&mut self, l: &mut Line, size: u16) -> R<Mem> {
        let mut m = Mem { size, ..Mem::default() };
        let open = l.at();
        l.expect('[')?;
        let mut minus = l.eat('-');
        loop {
            let at = l.at();
            let named = l.word().filter(|w| l.constant(w).is_none());
            if let Some(w) = named {
                l.bump();
                if let Some((reg, size, high, _)) = self.reg(w, at) {
                    if minus {
                        return bad(at, "a register is added to an address, never subtracted");
                    }
                    let scale = if l.eat('*') { l.atom()? } else { 1 };
                    if high || reg.file == File::Mask || reg.file == File::General && size != 8 {
                        return bad(at, format!("an address is made of 64-bit registers; write `{}.q` if all 64 bits of it are meant", w.split('.').next().unwrap_or(w)));
                    }
                    if !matches!(scale, 1 | 2 | 4 | 8) {
                        return bad(at, "a register in an address counts once, twice, four or eight times");
                    }
                    let is_base = scale == 1 && reg.file == File::General && m.base.is_none();
                    if is_base {
                        m.base = Some(reg.n);
                    } else if m.index.is_none() {
                        m.index = Some((reg, size, scale as u8));
                    } else {
                        return bad(at, "an address has one base and one index");
                    }
                } else if self.labels.iter().any(|l| l == w) {
                    m.label = Some(w.to_string());
                } else {
                    return bad(at, format!("`{w}` is neither a register nor an operand, constant or label"));
                }
            } else {
                let n = l.product()?;
                m.disp += if minus { -n } else { n };
            }
            if l.eat(']') {
                break;
            }
            minus = l.is('-');
            if !l.eat('+') && !l.eat('-') {
                return bad(l.at(), "expected `+`, `-` or `]`");
            }
        }
        if let (Some(b), Some((r, s, 1))) = (m.base, m.index)
            && r == Reg::general(SP)
        {
            (m.base, m.index) = (Some(SP), Some((Reg::general(b), s, 1)));
        }
        if m.index.is_some_and(|i| i.0 == Reg::general(SP)) {
            return bad(open, "`rsp` is no index");
        }
        if m.label.is_some() && (m.base.is_some() || m.index.is_some()) {
            return bad(open, "a label is an address by itself");
        }
        if i32::try_from(m.disp).is_err() {
            return bad(open, "the distance in an address has 32 bits");
        }
        Ok(m)
    }
    fn arg(&mut self, l: &mut Line, d: &mut Decor) -> R<Option<Arg>> {
        let at = l.at();
        let mut a = None;
        if l.is('[') {
            a = Some(Arg::Mem(self.mem(l, 0)?));
        } else if l.at_number() {
            l.eat('#');
            a = Some(Arg::Imm(l.number()?));
        } else if let Some(w) = l.word() {
            let size = SIZES.iter().find(|s| s.0 == w || s.0 == format!("{w}word") || w == "oword" && s.1 == 16);
            let segment = match w {
                "fs" => 0x64,
                "gs" => 0x65,
                _ => 0,
            };
            l.bump();
            if segment != 0 {
                l.expect(':')?;
                a = Some(Arg::Mem(Mem { segment, ..self.mem(l, 0)? }));
            } else if let Some(&(_, size)) = size.filter(|_| matches!(l.peek(), Tok::Sign('[')) || matches!(l.peek(), Tok::Word(w) if w == "ptr" || w == "fs" || w == "gs")) {
                if l.word() == Some("ptr") {
                    l.bump();
                }
                let segment = match l.word() {
                    Some("fs") => 0x64,
                    Some("gs") => 0x65,
                    _ => 0,
                };
                if segment != 0 {
                    l.bump();
                    l.expect(':')?;
                }
                a = Some(Arg::Mem(Mem { segment, ..self.mem(l, size)? }));
            } else if let Some((reg, size, high, _)) = self.reg(w, at) {
                a = Some(Arg::Reg { reg, size, high });
            } else {
                return bad(at, format!("`{w}` is neither a register nor an operand or a constant"));
            }
        }
        while l.is('{') {
            let at = l.at();
            l.bump();
            let mut text = String::new();
            while !l.is('}') {
                match l.bump() {
                    Tok::Word(w) => text += w,
                    Tok::Int(n) => text += &n.to_string(),
                    Tok::Sign(c) => text.push(*c),
                    _ => return bad(at, "expected `}`"),
                }
            }
            l.bump();
            match text.as_str() {
                "z" => d.zero = true,
                "sae" => d.sae = true,
                "rn-sae" => d.round = Some(0),
                "rd-sae" => d.round = Some(1),
                "ru-sae" => d.round = Some(2),
                "rz-sae" => d.round = Some(3),
                t => match (t.strip_prefix("1to").and_then(|n| n.parse().ok()), self.reg(t, at)) {
                    (Some(n @ (2 | 4 | 8 | 16 | 32)), _) => d.broadcast = n,
                    (_, Some((Reg { file: File::Mask, n: n @ 1.. }, ..))) => d.mask = n,
                    _ => return bad(at, format!("`{{{t}}}` is no mask, repetition or rounding")),
                },
            }
        }
        Ok(a)
    }
}

fn fits(s: &[Shape], a: &Arg, broadcast: bool) -> bool {
    s.iter().any(|s| match (s, a) {
        (Shape::Reg(n), Arg::Reg { size, .. }) => n == size,
        (Shape::Cl, Arg::Reg { reg, size: 1, high: false }) => *reg == Reg::general(1),
        (Shape::Mem(n), Arg::Mem(m)) => !m.index.is_some_and(|i| i.0.file == File::Vector) && (m.size == *n || m.size == 0 || *n == 0 || broadcast),
        (Shape::Many(n), Arg::Mem(m)) => m.index.is_some_and(|i| i.0.file == File::Vector && i.1 == *n),
        (Shape::Imm, Arg::Imm(_)) => true,
        _ => false,
    })
}

struct Fields {
    reg: u8,
    v: u8,
    rm: Arg,
}

fn encode(f: &Form, args: &[Arg], d: &Decor) -> Option<(Vec<u8>, Option<usize>)> {
    if f.kind == b'R' {
        return Some((f.raw.clone(), None));
    }
    let has = |c: u8| f.flags.contains(&c);
    let is_evex = f.kind == b'E';
    if (d.mask != 0 && !has(b'k') && !has(b'K') || d.mask == 0 && has(b'K')) || d.zero && !has(b'z') || (d.broadcast != 0) != (is_evex && f.broadcast != 0 && d.broadcast != 0) || d.round.is_some() && !has(b'R') || d.sae && !has(b'S') {
        return None;
    }
    let mut x = Fields { reg: f.digit.unwrap_or(0), v: 0, rm: Arg::Imm(0) };
    let (mut plus, mut imm, mut in_imm, mut high, mut must_rex) = (None, 0i64, 0u8, false, false);
    for (role, a) in f.roles.iter().zip(args) {
        if let Arg::Reg { reg, size, high: h } = a {
            high |= *h;
            must_rex |= *size == 1 && !h && reg.n >= 4 && reg.file == File::General;
            if !is_evex && reg.n >= 16 {
                return None;
            }
        }
        let n = if let Arg::Reg { reg, high, .. } = a { reg.n + 4 * *high as u8 } else { 0 };
        match (role, a) {
            (b'r', _) => x.reg = n,
            (b'v', _) => x.v = n,
            (b'4', _) => in_imm = n,
            (b'+', _) => plus = Some(n),
            (b'm', Arg::Reg { .. }) => x.rm = Arg::Reg { reg: Reg::general(n), size: 0, high: false },
            (b'm', _) => x.rm = a.clone(),
            (b'i', Arg::Imm(n)) => imm = *n,
            (b'c', _) => {}
            _ => return None,
        }
    }
    let to_memory = matches!(x.rm, Arg::Mem(_));
    if to_memory && (d.round.is_some() || d.sae) || !to_memory && d.broadcast != 0 {
        return None;
    }
    if d.broadcast != 0 && d.broadcast as u16 * f.broadcast as u16 != f.scale as u16 {
        return None;
    }
    let bits = f.imm as u32 * 8;
    if (1..64).contains(&bits) && !f.reg_in_imm {
        let (low, top) = (-(1i64 << (bits - 1)), 1i64 << bits);
        let widens = f.kind == b'L' && bits <= 32 && {
            let size = args.iter().zip(&f.roles).find_map(|(a, r)| match a {
                _ if !matches!(r, b'm' | b'r' | b'+') => None,
                Arg::Reg { size, .. } => Some(*size as u32),
                Arg::Mem(m) => Some(m.size as u32),
                _ => None,
            });
            size.is_none_or(|s| s * 8 > bits) && !matches!(f.opcode, 0xc0 | 0xc1 | 0xba) && f.map == 0
        };
        let top = if widens { top / 2 } else { top };
        let (low, imm_of_type) = match args.iter().zip(&f.roles).find(|(_, r)| matches!(r, b'm' | b'r')) {
            Some((Arg::Reg { size: 4, .. } | Arg::Mem(Mem { size: 4, .. }), _)) if widens && (1 << 31..1i64 << 32).contains(&imm) => (low, imm as i32 as i64),
            Some((Arg::Reg { size: 2, .. } | Arg::Mem(Mem { size: 2, .. }), _)) if widens && (1 << 15..1i64 << 16).contains(&imm) => (low, imm as i16 as i64),
            _ => (low, imm),
        };
        imm = imm_of_type;
        if imm < low || imm >= top {
            return None;
        }
    }
    let mut o = vec![];
    let (mut b, mut ix) = (0, 0);
    match &x.rm {
        Arg::Reg { reg, .. } => {
            b = reg.n;
            ix = if is_evex { reg.n >> 4 << 3 } else { 0 };
        }
        Arg::Mem(m) => {
            b = m.base.unwrap_or(0);
            ix = m.index.map_or(0, |i| i.0.n);
            if m.segment != 0 {
                o.push(m.segment);
            }
            if ix >= 16 && !is_evex {
                return None;
            }
        }
        _ => {}
    }
    if let Some(n) = plus {
        b = n;
    }
    let bit = |n: u8, k: u32| n >> k & 1;
    match f.kind {
        b'L' => {
            o.extend_from_slice(match f.prefix {
                1 => &[0x66],
                2 => &[0xf3],
                3 => &[0xf2],
                4 => &[0x9b],
                5 => &[0x66, 0xf2],
                6 => &[0x66, 0xf3],
                7 => &[0x9b, 0x66],
                _ => &[],
            });
            let rex = (f.wide as u8) << 3 | bit(x.reg, 3) << 2 | bit(ix, 3) << 1 | bit(b, 3);
            if rex != 0 || must_rex {
                if high {
                    return None;
                }
                o.push(0x40 | rex);
            }
            o.extend_from_slice(match f.map {
                1 => &[0x0f],
                2 => &[0x0f, 0x38],
                3 => &[0x0f, 0x3a],
                _ => &[],
            });
        }
        b'V' => {
            let low = (!x.v & 15) << 3 | f.length << 2 | f.prefix;
            if f.map == 1 && !f.wide && bit(ix, 3) == 0 && bit(b, 3) == 0 {
                o.extend([0xc5, (bit(x.reg, 3) ^ 1) << 7 | low]);
            } else {
                o.extend([0xc4, (bit(x.reg, 3) ^ 1) << 7 | (bit(ix, 3) ^ 1) << 6 | (bit(b, 3) ^ 1) << 5 | f.map, (f.wide as u8) << 7 | low]);
            }
        }
        _ => {
            let high_v = if let Arg::Mem(Mem { index: Some((Reg { file: File::Vector, n }, ..)), .. }) = &x.rm { bit(*n, 4) } else { bit(x.v, 4) };
            let length = d.round.unwrap_or(if d.sae { 0 } else { f.length });
            let special = d.broadcast != 0 || d.round.is_some() || d.sae;
            o.extend([
                0x62,
                (bit(x.reg, 3) ^ 1) << 7 | (bit(ix, 3) ^ 1) << 6 | (bit(b, 3) ^ 1) << 5 | (bit(x.reg, 4) ^ 1) << 4 | f.map,
                (f.wide as u8) << 7 | (!x.v & 15) << 3 | 4 | f.prefix,
                (d.zero as u8) << 7 | length << 5 | (special as u8) << 4 | (high_v ^ 1) << 3 | d.mask,
            ]);
        }
    }
    let turns_once = f.kind == b'L' && f.map == 0 && matches!(f.opcode, 0xc0 | 0xc1) && imm == 1;
    o.push(if turns_once { f.opcode + 0x10 } else { f.opcode + plus.map_or(0, |n| n & 7) });
    let mut link = None;
    let low = (x.reg & 7) << 3;
    match &x.rm {
        Arg::Reg { reg, .. } => o.push(0xc0 | low | reg.n & 7),
        Arg::Mem(Mem { label: Some(_), disp, .. }) => {
            o.push(low | 5);
            link = Some(o.len());
            o.extend((*disp as i32).to_le_bytes());
        }
        Arg::Mem(m) => {
            let scale = match (is_evex, d.broadcast) {
                (true, 0) => f.scale.max(1) as i64,
                (true, _) => f.broadcast as i64,
                _ => 1,
            };
            let short = (m.disp % scale == 0 && (-128..128).contains(&(m.disp / scale))).then_some(m.disp / scale);
            let mode = match (m.base, m.disp, short) {
                (None, ..) => 0,
                (Some(b), 0, _) if b & 7 != 5 => 0,
                (_, _, Some(_)) => 1,
                _ => 2,
            };
            match (m.base, m.index) {
                (Some(b), None) if b & 7 != 4 => o.push(mode << 6 | low | b & 7),
                (b, i) => {
                    let (n, by) = i.map_or((4, 1), |i| (i.0.n, i.2));
                    o.extend([mode << 6 | low | 4, (by.trailing_zeros() as u8) << 6 | (n & 7) << 3 | b.unwrap_or(5) & 7]);
                }
            }
            match mode {
                1 => o.push(short.unwrap() as u8),
                2 => o.extend((m.disp as i32).to_le_bytes()),
                _ if m.base.is_none() => o.extend((m.disp as i32).to_le_bytes()),
                _ => {}
            }
        }
        _ => {}
    }
    if turns_once {
        return Some((o, link));
    }
    if f.reg_in_imm {
        o.push(in_imm << 4 | (imm & 15) as u8);
    } else {
        o.extend_from_slice(&imm.to_le_bytes()[..f.imm as usize]);
    }
    Some((o, link))
}

fn condition(name: &str) -> Option<u8> {
    CONDITIONS.iter().position(|c| c.contains(&name)).map(|k| k as u8)
}

fn choose(name: &str, forms: &str, args: &[Arg], d: &Decor, at: u32) -> R<(Vec<u8>, Option<usize>)> {
    let forms: Vec<Form> = forms.split(' ').map(form).collect();
    let fitting: Vec<&Form> = forms.iter().filter(|f| f.shapes.len() == args.len() && f.shapes.iter().zip(args).all(|(s, a)| fits(s, a, d.broadcast != 0))).collect();
    let unsized_memory = args.iter().any(|a| matches!(a, Arg::Mem(Mem { size: 0, .. })));
    if unsized_memory && d.broadcast == 0 {
        let size = |f: &Form| f.shapes.iter().zip(args).find_map(|(s, a)| if let Arg::Mem(_) = a { s.iter().find_map(|s| if let Shape::Mem(n) = s { Some(*n) } else { None }) } else { None });
        let mut sizes: Vec<u16> = fitting.iter().filter_map(|f| size(f)).collect();
        sizes.dedup();
        if sizes.len() > 1 {
            return bad(at, format!("how much of the memory does `{name}` touch? write `byte`, `word`, `dword` or `qword` before the `[`"));
        }
    }
    let newer = matches!(name, "vpdpbusd" | "vpdpbusds" | "vpdpwssd" | "vpdpwssds" | "vpmadd52luq" | "vpmadd52huq" | "vcvtneps2bf16");
    let cost = |f: &Form, bytes: usize| ((f.kind == b'E') != newer, bytes);
    let best = fitting.iter().filter_map(|f| encode(f, args, d).map(|e| (cost(f, e.0.len()), e))).reduce(|a, b| if b.0 < a.0 { b } else { a });
    match best {
        Some(b) => Ok(b.1),
        None if fitting.is_empty() => {
            let count = |f: &&Form| f.shapes.len() == args.len();
            let mut known: Vec<String> = forms.iter().filter(count).map(|f| f.shapes.iter().map(|s| shown(s)).collect::<Vec<_>>().join(", ")).collect();
            known.dedup();
            let why = match known.len() {
                0 => format!("`{name}` does not take {} operands", args.len()),
                n => format!("`{name}` does not take these operands; it takes {}{}", known[..n.min(4)].iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(" or "), if n > 4 { " and others" } else { "" }),
            };
            bad(at, why)
        }
        None => bad(at, format!("`{name}` cannot be written with these operands: a number is too large for it, or it has no such mask, repetition or rounding")),
    }
}
fn shown(s: &[Shape]) -> String {
    let one = |s: &Shape| match s {
        Shape::Reg(1) => "r8".into(),
        Shape::Reg(2) => "r16".into(),
        Shape::Reg(4) => "r32".into(),
        Shape::Reg(8) => "r64".into(),
        Shape::Reg(16) => "xmm".into(),
        Shape::Reg(32) => "ymm".into(),
        Shape::Reg(64) => "zmm".into(),
        Shape::Reg(_) => "k".into(),
        Shape::Cl => "cl".into(),
        Shape::Mem(0) => "[..]".into(),
        Shape::Mem(n) => format!("m{}", n * 8),
        Shape::Many(n) => format!("[{}..]", ["xmm", "ymm", "zmm"][(n / 32) as usize]),
        Shape::Imm => "number".into(),
    };
    s.iter().map(one).collect::<Vec<String>>().join("|")
}

fn is_newer(name: &str, bytes: &[u8]) -> bool {
    let first = bytes.iter().find(|b| !matches!(b, 0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 | 0x67));
    matches!(name, "lzcnt" | "tzcnt" | "movbe") || matches!(first, Some(0xc4 | 0xc5 | 0x62))
}

pub(crate) fn assemble(text: &str, operands: &[Operand], regs: &[Reg], consts: &[(String, i64)]) -> R<(Vec<u8>, Seen)> {
    let lines = lines(text)?;
    let labels: Vec<String> = lines.iter().filter_map(|l| if let [(Tok::Word(w), _), (Tok::Sign(':'), _), ..] = &l[..] { Some(w.clone()) } else { None }).collect();
    let seen = Seen::new();
    let mut p = Reader { operands, regs, labels: &labels, seen };
    let mut out = vec![];
    let mut backwards = None;
    for toks in &lines {
        let mut l = Line::new(toks, consts);
        while let (Tok::Word(w), Tok::Sign(':')) = (l.peek(), l.after(1)) {
            if matches!(w.as_str(), "fs" | "gs") {
                break;
            }
            if out.iter().any(|p| matches!(p, Piece::Label(o) if o == w)) {
                return bad(l.at(), format!("the label `{w}` is set twice"));
            }
            out.push(Piece::Label(w.clone()));
            l.bump();
            l.bump();
            p.seen.jumps = true;
        }
        if l.over() {
            continue;
        }
        let mut first = vec![];
        let (name, at) = loop {
            let at = l.at();
            let Some(w) = l.word() else { return bad(at, "expected an instruction") };
            l.bump();
            match w {
                "lock" => first.push(0xf0),
                "rep" | "repe" | "repz" => first.push(0xf3),
                "repne" | "repnz" => first.push(0xf2),
                _ => break (w, at),
            }
        };
        let repeats = first.iter().any(|b| *b != 0xf0);
        if let Some(size) = [(".byte", 1), (".word", 2), (".long", 4), (".quad", 8)].iter().find(|s| s.0 == name).map(|s| s.1) {
            let mut o = vec![];
            loop {
                o.extend_from_slice(&l.number()?.to_le_bytes()[..size]);
                if !l.eat(',') {
                    break;
                }
            }
            if !l.over() {
                return bad(l.at(), "expected `,`");
            }
            p.seen.raw = true;
            out.push(Piece::Bytes(o, None));
            continue;
        }
        if leaves(name) {
            return bad(at, format!("`{name}` would leave the function around the assembly; end at the last line instead"));
        }
        match name {
            "std" => backwards = Some(at),
            "cld" => backwards = None,
            _ => {}
        }
        if uses_the_stack(name) {
            p.seen.stack.get_or_insert(at);
        }
        let jump = match name {
            "jmp" => Some((vec![0xeb], vec![0xe9])),
            "call" => Some((vec![], vec![0xe8])),
            "loop" => Some((vec![0xe2], vec![])),
            "loope" | "loopz" => Some((vec![0xe1], vec![])),
            "loopne" | "loopnz" => Some((vec![0xe0], vec![])),
            "jrcxz" => Some((vec![0xe3], vec![])),
            "xbegin" => Some((vec![], vec![0xc7, 0xf8])),
            _ => name.strip_prefix('j').and_then(condition).map(|c| (vec![0x70 | c], vec![0x0f, 0x80 | c])),
        };
        if let Some((short, near)) = jump {
            if let Some(w) = l.word().filter(|w| labels.iter().any(|l| l == w)) {
                let to = w.to_string();
                l.bump();
                if !l.over() {
                    return bad(l.at(), "a jump has one target");
                }
                for r in implied(name, false, 1).1 {
                    p.seen.implied.push((if name == "xbegin" { "xbegin" } else { "loop" }, *r, at));
                }
                p.seen.jumps = true;
                if matches!(name, "xbegin" | "call") {
                    p.seen.system.get_or_insert(at);
                }
                out.push(Piece::Jump { short, near, to, at });
                continue;
            }
            if !matches!(name, "jmp" | "call") {
                return bad(l.at(), "a jump goes to a label of the same text");
            }
        }
        let (mut args, mut d, mut spots) = (vec![], Decor::default(), vec![]);
        if !l.over() {
            loop {
                spots.push(l.at());
                match p.arg(&mut l, &mut d)? {
                    Some(a) => args.push(a),
                    None if d.sae || d.round.is_some() => _ = spots.pop(),
                    None => return bad(l.at(), "expected an operand"),
                }
                if !l.eat(',') {
                    break;
                }
            }
        }
        if !l.over() {
            return bad(l.at(), "expected `,` or the end of the line");
        }
        if let ("blendvps" | "blendvpd" | "pblendvb" | "sha256rnds2", [_, _, Arg::Reg { reg, .. }]) = (name, &args[..])
            && *reg == Reg::vector(0)
        {
            args.pop();
        }
        let direct = match (name, &args[..]) {
            ("jmp", [_]) => return bad(at, "a jump goes to a label of the same text"),
            ("call", [Arg::Reg { reg: Reg { file: File::General, n }, size: 8, .. }]) => Some(if *n >= 8 { vec![0x41, 0xff, 0xd0 | n & 7] } else { vec![0xff, 0xd0 | n] }),
            ("call", _) => return bad(at, "`call` takes a label of the same text or a register with the address"),
            ("mov", [Arg::Reg { size: 8, reg, .. }, Arg::Imm(n)]) if (0..1i64 << 32).contains(n) && i32::try_from(*n).is_err() => {
                let mut o = if reg.n >= 8 { vec![0x41] } else { vec![] };
                o.push(0xb8 | reg.n & 7);
                o.extend_from_slice(&(*n as u32).to_le_bytes());
                Some(o)
            }
            _ => None,
        };
        let (bytes, link) = match direct {
            Some(b) => (b, None),
            None => {
                let forms = table().get(name).ok_or_else(|| Bad { at, message: format!("`{name}` is not an instruction known here") })?;
                choose(name, forms, &args, &d, at)?
            }
        };
        if p.seen.newer.is_none() && is_newer(name, &bytes) {
            p.seen.newer = Some((name.into(), at));
        }
        let (reads, writes) = implied(name, repeats, args.len());
        let known: &'static str = table().get_key_value(name).map_or("", |k| k.0);
        for r in reads.iter().chain(writes) {
            p.seen.implied.push((known, *r, at));
        }
        p.seen.apart |= name.contains("gather") || name.contains("cmulc") || name.starts_with("vp2intersect") || name == "mulx";
        let of_memory = implied_memory(name, args.len());
        if of_memory.0 {
            p.seen.memory.get_or_insert(at);
        } else if beyond_registers(name, args.len()) {
            p.seen.system.get_or_insert(at);
        }
        if of_memory.1 {
            p.seen.writes.get_or_insert(at);
        }
        for (k, a) in args.iter().enumerate() {
            if matches!(a, Arg::Mem(_)) && !matches!(name, "lea" | "nop") {
                p.seen.memory.get_or_insert(spots[k]);
                if (k == 0 && !only_reads(name) && !name.starts_with("prefetch") || matches!(name, "xchg" | "xadd")) && !single_operand_source(name) {
                    p.seen.writes.get_or_insert(spots[k]);
                }
            }
        }
        let single_mul = name == "imul" && args.len() == 1;
        let both = matches!(name, "xchg" | "xadd");
        for (k, a) in args.iter().enumerate() {
            if let Arg::Reg { reg, .. } = a
                && (k == 0 && !only_reads(name) && !single_mul || k == 1 && both || k == 1 && name == "mulx")
            {
                p.seen.changed.push((*reg, spots[k]));
            }
        }
        p.seen.changed.extend(writes.iter().map(|r| (*r, at)));
        first.extend(&bytes);
        let shift = first.len() - bytes.len();
        let label = args.iter().find_map(|a| if let Arg::Mem(m) = a { m.label.clone() } else { None });
        out.push(Piece::Bytes(first, link.zip(label).map(|(o, l)| (o + shift, l, at))));
    }
    if let Some(at) = backwards {
        return bad(at, "all other code relies on the direction flag being clear: `cld` must follow");
    }
    Ok((settle(&out)?, p.seen))
}

fn settle(out: &[Piece]) -> R<Vec<u8>> {
    let mut long: Vec<bool> = out.iter().map(|p| matches!(p, Piece::Jump { short, .. } if short.is_empty())).collect();
    loop {
        let (mut starts, mut at) = (vec![], 0i64);
        for (p, long) in out.iter().zip(&long) {
            starts.push(at);
            at += match p {
                Piece::Label(_) => 0,
                Piece::Bytes(b, _) => b.len() as i64,
                Piece::Jump { near, .. } if *long => near.len() as i64 + 4,
                Piece::Jump { short, .. } => short.len() as i64 + 1,
            };
        }
        let place = |name: &str| out.iter().position(|p| matches!(p, Piece::Label(l) if l == name)).map(|k| starts[k]);
        let mut grew = false;
        for (k, p) in out.iter().enumerate() {
            if let Piece::Jump { short, near, to, at } = p
                && !long[k]
            {
                let by = place(to).unwrap() - (starts[k] + short.len() as i64 + 1);
                if i8::try_from(by).is_err() {
                    if near.is_empty() {
                        return bad(*at, "the label is too far away for this jump");
                    }
                    long[k] = true;
                    grew = true;
                }
            }
        }
        if grew {
            continue;
        }
        let mut o: Vec<u8> = vec![];
        for (k, p) in out.iter().enumerate() {
            match p {
                Piece::Label(_) => {}
                Piece::Bytes(b, link) => {
                    let from = o.len();
                    o.extend_from_slice(b);
                    if let Some((spot, l, _)) = link {
                        let spot = &mut o[from + spot..from + spot + 4];
                        let beyond = i32::from_le_bytes(spot.try_into().unwrap());
                        let by = (place(l).unwrap() - (from + b.len()) as i64) as i32;
                        spot.copy_from_slice(&by.wrapping_add(beyond).to_le_bytes());
                    }
                }
                Piece::Jump { short, near, to, .. } => {
                    o.extend_from_slice(if long[k] { near } else { short });
                    let after = o.len() as i64 + if long[k] { 4 } else { 1 };
                    let by = place(to).unwrap() - after;
                    if long[k] { o.extend_from_slice(&(by as i32).to_le_bytes()) } else { o.push(by as u8) }
                }
            }
        }
        return Ok(o);
    }
}
