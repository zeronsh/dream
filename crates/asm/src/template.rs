use crate::text::{Bad, R, bad};
use crate::{Arch, File, Reg, a64, register, rv64, x64};

pub const PREFIX: &str = "asm.";

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Touches {
    Nothing,
    Reads,
    Everything,
}

#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub struct Operand {
    pub name: String,
    pub file: File,
    pub bytes: u8,
    pub reg: Option<Reg>,
    pub input: bool,
    pub output: Option<u8>,
}

#[derive(Clone, PartialEq, Eq, Debug, Hash)]
pub struct Template {
    pub arch: Arch,
    pub touches: Touches,
    pub stack: u32,
    pub operands: Vec<Operand>,
    pub changes: Vec<Reg>,
    pub consts: Vec<(String, i64)>,
    pub text: String,
}

fn code(r: Reg) -> String {
    let file = match r.file {
        File::General => 'g',
        File::Vector => 'v',
        File::Mask => 'k',
    };
    format!("{file}{}", r.n)
}
fn from_code(s: &str) -> Reg {
    let file = match s.as_bytes()[0] {
        b'g' => File::General,
        b'v' => File::Vector,
        _ => File::Mask,
    };
    Reg { file, n: s[1..].parse().unwrap() }
}

impl Template {
    pub fn name(&self) -> String {
        let touches = match self.touches {
            Touches::Nothing => 'n',
            Touches::Reads => 'r',
            Touches::Everything => 'e',
        };
        let mut s = format!("{PREFIX}{touches}.{}.{}.", self.arch.name(), self.stack);
        let list = |l: Vec<String>| l.join(",");
        s += &list(self.operands.iter().map(|o| format!("{}`{}`{}`{}{}", o.name, code(Reg { file: o.file, n: o.bytes }), o.reg.map_or("-".into(), code), if o.input { "i" } else { "o" }, o.output.map_or(String::new(), |k| k.to_string()))).collect());
        s += "|";
        s += &list(self.changes.iter().map(|r| code(*r)).collect());
        s += "|";
        s += &list(self.consts.iter().map(|(n, v)| format!("{n}`{v}")).collect());
        s += "|";
        s + &self.text
    }
    pub fn settled(&self) -> Template {
        let words = |l: &str| l.split_whitespace().collect::<Vec<_>>().join("`");
        Template { text: self.text.lines().map(words).filter(|l| !l.is_empty()).collect::<Vec<_>>().join(";"), ..self.clone() }
    }
    pub fn is_name(name: &str) -> bool {
        name.starts_with(PREFIX)
    }
    pub fn touches(name: &str) -> Option<Touches> {
        Some(match name.strip_prefix(PREFIX)?.as_bytes().first()? {
            b'n' => Touches::Nothing,
            b'r' => Touches::Reads,
            _ => Touches::Everything,
        })
    }
    pub fn never_stops(name: &str) -> bool {
        let text = name.splitn(4, '|').nth(3).unwrap_or(":");
        !text.contains(':') && !text.split(|c: char| !c.is_ascii_alphanumeric() && c != '.').any(|w| matches!(w, "div" | "idiv" | "int3" | "ud0" | "ud1" | "ud2" | "brk"))
    }
    pub fn read(name: &str) -> Option<Template> {
        let touches = Template::touches(name)?;
        let mut head = name.strip_prefix(PREFIX)?.splitn(4, '.').skip(1);
        let (arch, stack) = (Arch::from_name(head.next()?)?, head.next()?.parse().ok()?);
        let mut parts = head.next()?.splitn(4, '|');
        let mut list = || parts.next().map(|p| p.split(',').filter(|s| !s.is_empty()).map(str::to_string).collect::<Vec<_>>());
        let operand = |o: &String| {
            let p: Vec<&str> = o.split('`').collect();
            let kind = from_code(p[1]);
            Operand { name: p[0].into(), file: kind.file, bytes: kind.n, reg: (p[2] != "-").then(|| from_code(p[2])), input: p[3].starts_with('i'), output: p[3][1..].parse().ok() }
        };
        let operands = list()?.iter().map(operand).collect();
        let changes = list()?.iter().map(|r| from_code(r)).collect();
        let consts = list()?.iter().filter_map(|c| c.split_once('`').map(|(n, v)| (n.to_string(), v.parse().unwrap()))).collect();
        Some(Template { arch, touches, stack, operands, changes, consts, text: parts.next()?.into() })
    }
    pub fn inputs(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.operands.len()).filter(|k| self.operands[*k].input)
    }
    pub fn outputs(&self) -> impl Iterator<Item = usize> + '_ {
        (0..self.operands.len() as u8).filter_map(|n| self.operands.iter().position(|o| o.output == Some(n)))
    }
    pub fn loses_the_way_back(&self) -> bool {
        self.arch == Arch::Rv64 && self.changes.contains(&Reg::general(1))
    }
    pub fn encode(&self, regs: &[Reg]) -> Result<Vec<u8>, Bad> {
        self.assembled(regs).map(|r| r.0)
    }
    fn assembled(&self, regs: &[Reg]) -> R<(Vec<u8>, x64::Seen)> {
        match self.arch {
            Arch::X64 => x64::assemble(&self.text, &self.operands, regs, &self.consts),
            Arch::A64 => a64::assemble(&self.text, &self.operands, regs, &self.consts),
            Arch::Rv64 => rv64::assemble(&self.text, &self.operands, regs, &self.consts),
        }
    }
    pub fn is_after_v2(&self) -> Option<(String, u32)> {
        if self.arch != Arch::X64 {
            return None;
        }
        let named = self.assembled(&self.some_registers()).ok().and_then(|a| a.1.newer);
        named.or_else(|| self.operands.iter().find(|o| o.file == File::Mask || o.bytes > 16).map(|o| (o.name.clone(), u32::MAX)))
    }
    pub fn some_registers(&self) -> Vec<Reg> {
        let mut taken: Vec<Reg> = self.operands.iter().filter_map(|o| o.reg).chain(self.changes.iter().copied()).collect();
        let mut free = |file: File| {
            let order: &[u8] = match (self.arch, file) {
                (Arch::X64, File::General) => &[0, 1, 2, 6, 7, 8, 9, 10, 11, 3, 5, 12, 13, 14],
                (Arch::A64, File::General) => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26],
                (Arch::Rv64, File::General) => &[10, 11, 12, 13, 14, 15, 16, 17, 5, 6, 7, 28, 29, 9, 18, 19, 20, 21, 22, 23, 24, 25],
                _ => &[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30],
            };
            let n = if self.arch == Arch::X64 && file == File::Vector { 15 } else { order.len() };
            let r = order[..n].iter().map(|n| Reg { file, n: *n }).find(|r| !taken.contains(r))?;
            taken.push(r);
            Some(r)
        };
        self.operands.iter().map(|o| o.reg.or_else(|| free(o.file)).unwrap_or(Reg { file: o.file, n: 0 })).collect()
    }
    pub fn too_many(&self) -> bool {
        let regs = self.some_registers();
        regs.iter().enumerate().any(|(k, r)| {
            let taken = self.changes.contains(r) || regs[..k].iter().zip(&self.operands).any(|(p, o)| p == r && (o.reg.is_none() || self.operands[k].reg.is_none()));
            self.operands[k].reg.is_none() && taken || self.operands[k].reg.is_some() && regs[..k].iter().zip(&self.operands).any(|(p, o)| p == r && o.reg.is_none())
        })
    }
    fn is_of_the_thread(arch: Arch, r: Reg) -> bool {
        r.file == File::General && matches!((arch, r.n), (Arch::X64, 15) | (Arch::A64, 27 | 28) | (Arch::Rv64, 26 | 27))
    }
    pub fn reserved(arch: Arch, r: Reg) -> Option<&'static str> {
        match (arch, r.n) {
            _ if r.file != File::General => None,
            (Arch::X64, 4) | (Arch::A64, 32) | (Arch::Rv64, 2) => Some("is the stack pointer"),
            _ if Template::is_of_the_thread(arch, r) => Some("holds the address of what belongs to the thread"),
            (Arch::A64, 18) => Some("belongs to the system on some machines"),
            (Arch::Rv64, 3 | 4) => Some("belongs to the linker and the C library"),
            (Arch::A64, 29) | (Arch::Rv64, 8) => Some("holds the frame"),
            (Arch::A64, 31) | (Arch::Rv64, 0) => Some("is always zero"),
            _ => None,
        }
    }
    pub fn check(&self) -> Result<bool, Bad> {
        for (k, o) in self.operands.iter().enumerate() {
            if register(self.arch, &o.name).is_some() {
                return bad(u32::MAX, format!("`{}` is the name of a register, so it cannot name an operand", o.name));
            }
            if self.operands[..k].iter().any(|p| p.reg.is_some() && p.reg == o.reg && (p.input && o.input || p.output.is_some() && o.output.is_some())) {
                return bad(u32::MAX, format!("`{}` is in a register that is already taken", o.name));
            }
        }
        for r in self.operands.iter().filter_map(|o| o.reg) {
            if matches!((self.arch, r.file, r.n), (Arch::X64, File::Vector, 15) | (Arch::A64, File::Vector, 31) | (Arch::A64, File::General, 16 | 17) | (Arch::Rv64, File::Vector, 31) | (Arch::Rv64, File::General, 1 | 30 | 31)) {
                return bad(u32::MAX, format!("`{}` is used between instructions, so no operand can be in it; name another register", self.shown(r)));
            }
        }
        for r in self.operands.iter().filter_map(|o| o.reg).chain(self.changes.iter().copied()) {
            if let Some(why) = Template::reserved(self.arch, r) {
                return bad(u32::MAX, format!("`{}` {why}: it cannot be used here", self.shown(r)));
            }
        }
        if self.too_many() {
            return bad(u32::MAX, "there are more operands than registers");
        }
        let regs = self.some_registers();
        let (_, seen) = self.assembled(&regs)?;
        let declared = |r: Reg| self.operands.iter().any(|o| o.reg == Some(r)) || self.changes.contains(&r);
        let harmless = |r: Reg| r.file == File::General && matches!((self.arch, r.n), (Arch::X64, 4) | (Arch::A64, 31 | 32) | (Arch::Rv64, 0 | 2));
        for (r, at) in &seen.regs {
            if Template::is_of_the_thread(self.arch, *r) {
                if seen.changed.iter().any(|c| c.0 == *r) {
                    let why = Template::reserved(self.arch, *r).unwrap_or_default();
                    return bad(*at, format!("`{}` {why}: it can be read here and not written", self.shown(*r)));
                }
                if self.touches != Touches::Everything {
                    let word = if self.touches == Touches::Nothing { "pure" } else { "reads" };
                    return bad(*at, format!("`{word}` says that the same operands give the same result, and `{}` is none of them: leave the word away", self.shown(*r)));
                }
                continue;
            }
            if !declared(*r) && !harmless(*r) {
                return bad(*at, format!("`{0}` belongs to the code around: bind an operand to it with `in {0}`, or say `changes {0}`", self.shown(*r)));
            }
        }
        for (name, r, at) in &seen.implied {
            if !declared(*r) && !harmless(*r) {
                return bad(*at, format!("`{name}` uses `{0}` without naming it: bind an operand to it with `in {0}`, or say `changes {0}`", self.shown(*r)));
            }
        }
        for (r, at) in &seen.changed {
            if harmless(*r) && (self.arch == Arch::X64 || matches!((self.arch, r.n), (Arch::A64, 32) | (Arch::Rv64, 2))) && self.stack == 0 {
                return bad(*at, "the stack pointer moves: say how many bytes below it are used at most, with `stack 16`");
            }
            for (o, own) in self.operands.iter().zip(&regs) {
                if own == r && o.input && o.output.is_none() && !self.changes.contains(r) && !self.operands.iter().zip(&regs).any(|(p, reg)| p.output.is_some() && reg == r) {
                    return bad(*at, format!("`{0}` is only given and must stay as it is: say `changes {0}`, or return it with `-> ({0}: ..)`", o.name));
                }
            }
        }
        if let Some(at) = seen.stack
            && self.stack == 0
        {
            return bad(at, "this uses the stack: say how many bytes of it at most, with `stack 16`");
        }
        if self.touches != Touches::Everything {
            let word = if self.touches == Touches::Nothing { "pure" } else { "reads" };
            if seen.raw && self.touches == Touches::Nothing {
                return bad(u32::MAX, "`pure` cannot be checked for bytes that are written as numbers: leave the word away");
            }
            if let Some(at) = seen.system {
                return bad(at, format!("`{word}` says that nothing else than registers {}is touched, and this touches the machine: leave the word away", if word == "pure" { "" } else { "and memory " }));
            }
            if let Some(at) = seen.writes {
                return bad(at, format!("`{word}` says that memory stays as it is, and this writes it: leave the word away"));
            }
            if let Some(at) = seen.memory
                && self.touches == Touches::Nothing
            {
                return bad(at, "`pure` says that the result depends on the operands alone, and this reads memory: say `reads`");
            }
            if self.touches == Touches::Nothing && self.stack > 0 {
                return bad(u32::MAX, "`pure` and `stack` exclude each other: leave `pure` away");
            }
        }
        for (o, r) in self.operands.iter().zip(&regs) {
            if o.output.is_some() && !o.input && !seen.raw && !seen.changed.iter().any(|c| c.0 == *r) {
                return bad(u32::MAX, format!("`{}` is returned and never written", o.name));
            }
        }
        for o in &self.operands {
            if o.reg.is_none() && !seen.names.iter().any(|n| n.0 == o.name) {
                return bad(u32::MAX, format!("`{}` is never named in the assembly", o.name));
            }
        }
        Ok(self.may_share(&seen))
    }
    fn may_share(&self, seen: &x64::Seen) -> bool {
        if seen.jumps || seen.apart {
            return false;
        }
        let one = self.text.lines().flat_map(|l| l.split(';')).filter(|l| !l.trim().is_empty()).count() == 1;
        one && !self.outputs().any(|k| seen.names.iter().filter(|n| n.0 == self.operands[k].name).count() > 1)
    }
    pub fn shown(&self, r: Reg) -> String {
        const OLD: [&str; 8] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi"];
        match (self.arch, r.file) {
            (Arch::X64, File::General) => OLD.get(r.n as usize).map_or_else(|| format!("r{}", r.n), |s| s.to_string()),
            (Arch::X64, File::Vector) => format!("xmm{}", r.n),
            (Arch::Rv64, _) => rv64::name_of(r).into(),
            (_, File::Mask) => format!("k{}", r.n),
            (Arch::A64, File::General) if r.n == 32 => "sp".into(),
            (Arch::A64, File::General) => format!("x{}", r.n),
            (Arch::A64, File::Vector) => format!("v{}", r.n),
        }
    }
}

pub fn mnemonics(arch: Arch) -> Vec<&'static str> {
    match arch {
        Arch::X64 => x64::mnemonics().collect(),
        Arch::A64 => a64::mnemonics().collect(),
        Arch::Rv64 => rv64::mnemonics().collect(),
    }
}
