use crate::text::{Bad, Line, R, Tok, bad, lines};
use crate::x64::Seen;
use crate::{File, Operand, Reg};
use std::collections::HashMap;
use std::sync::OnceLock;

const TABLE: &str = include_str!("a64.table");
const WORDS: &str = include_str!("a64.words");
const SHAPES: [&str; 9] = ["8b", "16b", "4h", "8h", "2s", "4s", "1d", "2d", "1q"];
const CONDITIONS: [&str; 16] = ["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"];
const EXTENSIONS: [&str; 8] = ["uxtb", "uxth", "uxtw", "uxtx", "sxtb", "sxth", "sxtw", "sxtx"];
const SHIFTS: [&str; 4] = ["lsl", "lsr", "asr", "ror"];
const ZERO: u8 = 31;
const SP: u8 = 32;

#[derive(Clone, PartialEq, Debug)]
struct Arg {
    key: String,
    regs: Vec<Reg>,
    n: Option<i64>,
    real: Option<f64>,
    word: Option<String>,
    at: u32,
}

fn table() -> &'static HashMap<&'static str, &'static str> {
    static T: OnceLock<HashMap<&'static str, &'static str>> = OnceLock::new();
    T.get_or_init(|| TABLE.lines().filter_map(|l| l.split_once('|')).collect())
}
fn words(of: &str) -> impl Iterator<Item = (&'static str, u32)> {
    let line = WORDS.lines().find_map(|l| l.strip_prefix(of)?.strip_prefix(' ')).unwrap_or("");
    line.split(' ').filter_map(|w| w.split_once(':')).map(|(n, v)| (n, u32::from_str_radix(v, 16).unwrap()))
}
fn named(of: &str, name: &str) -> Option<u32> {
    words(of).find(|w| w.0 == name).map(|w| w.1)
}

pub(crate) fn mnemonics() -> impl Iterator<Item = &'static str> {
    const BY_HAND: [&str; 23] = ["adds", "subs", "cmp", "cmn", "b", "bl", "blr", "cbz", "cbnz", "tbz", "tbnz", "adr", "prfm", "mrs", "msr", "dmb", "dsb", "isb", "dc", "ic", "at", "tlbi", "bti"];
    TABLE.lines().filter_map(|l| l.split('|').next()).chain(BY_HAND)
}

pub(crate) fn register(name: &str) -> Option<(Reg, char)> {
    match name {
        "sp" => return Some((Reg::general(SP), 'x')),
        "wsp" => return Some((Reg::general(SP), 'w')),
        "xzr" => return Some((Reg::general(ZERO), 'x')),
        "wzr" => return Some((Reg::general(ZERO), 'w')),
        "lr" => return Some((Reg::general(30), 'x')),
        "fp" => return Some((Reg::general(29), 'x')),
        _ => {}
    }
    let kind = name.chars().next()?;
    let rest = &name[kind.len_utf8()..];
    let n = rest.parse::<u8>().ok().filter(|n| n.to_string() == rest)?;
    match kind {
        'x' | 'w' if n < 31 => Some((Reg::general(n), kind)),
        'b' | 'h' | 's' | 'd' | 'q' | 'v' if n < 32 => Some((Reg::vector(n), kind)),
        _ => None,
    }
}

struct Reader<'a> {
    operands: &'a [Operand],
    regs: &'a [Reg],
    seen: Seen,
}
impl Reader<'_> {
    fn reg(&mut self, w: &str, at: u32, element: bool) -> Option<(Reg, String)> {
        let (name, view) = w.split_once('.').map_or((w, None), |(n, v)| (n, Some(v)));
        let vector = |v: &str| (SHAPES.contains(&v) || element && matches!(v, "b" | "h" | "s" | "d" | "4b" | "2h")).then(|| format!("v.{v}"));
        if let Some(k) = self.operands.iter().position(|o| o.name == name) {
            let (o, r) = (&self.operands[k], self.regs[k]);
            let key = match (view, o.file) {
                (None, File::General) => if o.bytes > 4 { "x" } else { "w" }.to_string(),
                (None, _) => match o.bytes {
                    1 => "b",
                    2 => "h",
                    4 => "s",
                    8 => "d",
                    _ => "q",
                }
                .to_string(),
                (Some(v @ ("w" | "x")), File::General) => v.to_string(),
                (Some(_), File::General) => return None,
                (Some(v), _) => match vector(v) {
                    Some(v) => v,
                    None if matches!(v, "b" | "h" | "s" | "d" | "q") => v.to_string(),
                    None => return None,
                },
            };
            self.seen.names.push((name.to_string(), at, false));
            return Some((r, key));
        }
        let (r, kind) = register(name)?;
        let key = match (kind, view) {
            ('v', Some(v)) => vector(v)?,
            ('v', None) | (_, Some(_)) => return None,
            (k, None) => k.to_string(),
        };
        self.seen.regs.push((r, at));
        Some((r, key))
    }
    fn number(&self, l: &mut Line) -> R<i64> {
        l.eat('#');
        l.number()
    }
    fn arg(&mut self, l: &mut Line, labels: &[String]) -> R<Arg> {
        let at = l.at();
        let plain = |key: &str| Arg { key: key.into(), regs: vec![], n: None, real: None, word: None, at };
        if l.eat('{') {
            let (mut regs, mut keys): (Vec<Reg>, Vec<String>) = (vec![], vec![]);
            loop {
                let (at, w) = (l.at(), l.word());
                l.bump();
                let Some((r, key)) = w.and_then(|w| self.reg(w, at, true)).filter(|r| r.0.file == File::Vector) else { return bad(at, "expected a vector register such as `v0.16b`") };
                let through = l.eat('-');
                regs.push(r);
                keys.push(key.clone());
                if through {
                    let (at, w) = (l.at(), l.word());
                    l.bump();
                    let Some((last, _)) = w.and_then(|w| self.reg(w, at, true)) else { return bad(at, "expected the last register") };
                    let n = (last.n + 32 - r.n) % 32;
                    if n > 3 {
                        return bad(at, "a list has at most four registers");
                    }
                    for k in 1..=n {
                        regs.push(Reg::vector((r.n + k) % 32));
                        keys.push(key.clone());
                    }
                }
                if !l.eat(',') {
                    break;
                }
            }
            l.expect('}')?;
            if regs.windows(2).any(|p| (p[0].n + 1) % 32 != p[1].n) {
                return bad(at, "the registers of a list follow one another; name them in the signature with `in`");
            }
            let mut a = Arg { regs, key: format!("{{{}}}", keys.join(",")), ..plain("") };
            if l.eat('[') {
                a.n = Some(l.number()?);
                l.expect(']')?;
                a.key += "[]";
            }
            return Ok(a);
        }
        if l.eat('[') {
            let (at, w) = (l.at(), l.word());
            l.bump();
            let Some((r, key)) = w.and_then(|w| self.reg(w, at, false)) else { return bad(at, "expected the register with the address") };
            if key != "x" {
                return bad(at, "an address is a 64-bit register");
            }
            let mut a = Arg { regs: vec![r], ..plain("[x") };
            if l.eat(',') {
                let at = l.at();
                let named = l.word().filter(|w| l.constant(w).is_none());
                if let Some(w) = named {
                    l.bump();
                    let Some((r, key)) = self.reg(w, at, false).filter(|r| r.0.file == File::General) else { return bad(at, format!("`{w}` is no index")) };
                    a.regs.push(r);
                    a.key += ",";
                    a.key += &key;
                    if l.eat(',') {
                        let at = l.at();
                        let Some(w) = l.word().filter(|w| *w == "lsl" || EXTENSIONS.contains(w)) else { return bad(at, "expected `lsl`, `uxtw`, `sxtw` or `sxtx`") };
                        l.bump();
                        a.word = Some(w.into());
                        a.n = Some(if l.at_number() { self.number(l)? } else { 0 });
                    }
                } else {
                    a.n = Some(self.number(l)?);
                    a.key += ",#";
                }
            }
            l.expect(']')?;
            a.key += "]";
            if l.eat('!') {
                a.key += "!";
            }
            return Ok(a);
        }
        l.eat('#');
        if let (Tok::Float(_), _) | (Tok::Sign('-'), Tok::Float(_)) = (l.peek(), l.after(1)) {
            let minus = l.eat('-');
            let Tok::Float(f) = l.bump() else { unreachable!() };
            return Ok(Arg { real: Some(if minus { -f } else { *f }), ..plain("#f") });
        }
        if l.at_number() {
            return Ok(Arg { n: Some(l.number()?), ..plain("#") });
        }
        let Some(w) = l.word() else { return bad(at, "expected an operand") };
        l.bump();
        if labels.iter().any(|l| l == w) {
            return Ok(Arg { word: Some(w.into()), ..plain("label") });
        }
        if SHIFTS.contains(&w) || EXTENSIONS.contains(&w) || w == "msl" {
            let n = if l.at_number() { self.number(l)? } else { 0 };
            return Ok(Arg { n: Some(n), word: Some(w.into()), ..plain(w) });
        }
        if let Some((r, key)) = self.reg(w, at, l.is('[')) {
            let mut a = Arg { regs: vec![r], ..plain(&key) };
            if l.eat('[') {
                a.n = Some(l.number()?);
                l.expect(']')?;
                a.key += "[]";
            }
            return Ok(a);
        }
        let same = match w {
            "hs" => "cs",
            "lo" => "cc",
            w => w,
        };
        if let Some(c) = CONDITIONS.iter().position(|c| *c == same) {
            return Ok(Arg { n: Some(c as i64), word: Some(w.into()), ..plain("cc") });
        }
        Ok(Arg { word: Some(w.into()), ..plain("word") })
    }
}

fn numbered(rule: &str, n: i64) -> Option<u32> {
    if let Some(only) = rule.strip_prefix('=') {
        return (only.parse() == Ok(n)).then_some(0);
    }
    let mut parts = rule.split(':');
    let mut int = || parts.next().unwrap().parse::<i64>().unwrap();
    let (from, to, step) = (int(), int(), int());
    if n < from || n > to || (n - from) % step.max(1) != 0 {
        return None;
    }
    let how = parts.next().unwrap();
    let v = match how {
        "" => n,
        "m1" => n - 1,
        "x1" => n ^ 1,
        "q" => n / 90,
        "h" => (n - 90) / 180,
        _ if how.starts_with('r') => how[1..].parse::<i64>().unwrap() - n,
        _ => n >> how[1..].parse::<u32>().unwrap(),
    };
    Some(parts.next().unwrap().split('/').filter(|s| !s.is_empty()).fold(0, |all, s| {
        let mut p = s.split('.').map(|x| x.parse::<u32>().unwrap());
        let (to, from, len) = (p.next().unwrap(), p.next().unwrap(), p.next().unwrap());
        all | ((v >> from) as u32 & ((1u64 << len) - 1) as u32) << to
    }))
}

fn by_form(form: &str, args: &[Arg]) -> Option<u32> {
    let mut parts = form.split(' ');
    let mut word = u32::from_str_radix(parts.next().unwrap(), 16).unwrap();
    let mut rest = args.iter();
    for p in parts {
        let a = rest.next()?;
        if let Some(rule) = p.strip_prefix("cc").or_else(|| p.strip_prefix('#').filter(|_| !p.starts_with("#@"))) {
            if a.key != if p.starts_with('#') { "#" } else { "cc" } {
                return if a.key == "#f" && rule == "=0" && a.real == Some(0.0) { continue_with(word, rest.as_slice()) } else { None };
            }
            word |= numbered(rule, a.n?)?;
            continue;
        }
        let mut fields = p.split('@');
        let key = fields.next().unwrap();
        if matches!(key, "sp" | "wsp") {
            if a.regs[..] != [Reg::general(SP)] || a.key != if key == "sp" { "x" } else { "w" } {
                return None;
            }
            continue;
        }
        if key != a.key || a.word.is_some() && a.key.starts_with('[') {
            return None;
        }
        let places = fields.next().unwrap_or("");
        if !places.is_empty() {
            for (place, r) in places.split(',').zip(&a.regs) {
                let digits = place.trim_end_matches(['z', 's', 'l']);
                let how = &place[digits.len()..];
                if r.file == File::General && (r.n == ZERO && !how.contains('z') || r.n == SP && !how.contains('s')) {
                    return None;
                }
                if how.contains('l') && r.n > 15 {
                    return None;
                }
                for at in digits.split('+').filter(|d| !d.is_empty()) {
                    word |= (r.n as u32).min(31) << at.parse::<u32>().unwrap();
                }
            }
        }
        for f in fields {
            word |= numbered(&f[1..], a.n?)?;
        }
    }
    rest.next().is_none().then_some(word)
}
fn continue_with(word: u32, rest: &[Arg]) -> Option<u32> {
    rest.is_empty().then_some(word)
}

pub(crate) fn bit_pattern(v: u64, bits: u32) -> Option<u32> {
    let v = if bits == 32 { v & 0xffff_ffff | v << 32 } else { v };
    if v == 0 || v == u64::MAX {
        return None;
    }
    let mut size = 64;
    while size > 2 {
        let half = size / 2;
        let mask = (1u64 << half) - 1;
        if v & mask != v >> half & mask {
            break;
        }
        size = half;
    }
    let mask = u64::MAX >> (64 - size);
    let e = v & mask;
    let ones = e.count_ones();
    let run = u64::MAX >> (64 - ones);
    let turn = |x: u64, by: u32| if by == 0 { x } else { (x >> by | x << (size - by)) & mask };
    let by = (0..size).find(|by| turn(run, *by) == e)?;
    let n = (size == 64) as u32;
    let imms = (!(size * 2 - 1) & 0x3f) | (ones - 1);
    Some(n << 12 | by << 6 | imms & 0x3f)
}
fn small_float(f: f64) -> Option<u32> {
    let b = f.to_bits();
    let (sign, exp, frac) = (b >> 63, (b >> 52 & 0x7ff) as i64 - 1023, b & ((1 << 52) - 1));
    if frac & ((1 << 48) - 1) != 0 || !(-3..=4).contains(&exp) {
        return None;
    }
    let e = if exp >= 1 { (exp - 1) as u32 } else { (exp + 3) as u32 | 4 };
    Some((sign as u32) << 7 | e << 4 | (frac >> 48) as u32)
}

fn reg(a: &Arg, keys: &str, sp: bool) -> Option<u32> {
    let r = *a.regs.first()?;
    if !keys.split(' ').any(|k| k == a.key) || r.file == File::General && r.n == if sp { ZERO } else { SP } {
        return None;
    }
    Some((r.n as u32).min(31))
}

fn by_hand(name: &str, a: &[Arg]) -> Option<u32> {
    let wide = |a: &Arg| (a.key == "x") as u32;
    let (sums, logic) = (["add", "adds", "sub", "subs"], ["and", "orr", "eor", "ands"]);
    let shortened = |n: &str, at: usize| {
        let mut all: Vec<Arg> = a.to_vec();
        let zero = Arg { key: a[0].key.clone(), regs: vec![Reg::general(ZERO)], n: None, real: None, word: None, at: 0 };
        all.insert(at, zero);
        by_hand(n, &all)
    };
    match (name, a) {
        ("cmp" | "cmn", [_, ..]) if a[0].regs.len() == 1 => {
            let zero = Arg { key: a[0].key.clone(), regs: vec![Reg::general(ZERO)], n: None, real: None, word: None, at: 0 };
            let all: Vec<Arg> = [zero].into_iter().chain(a.iter().cloned()).collect();
            return summed(if name == "cmp" { 3 } else { 1 }, &all, true);
        }
        ("mov", [d, m]) if d.key == m.key && matches!(d.key.as_str(), "w" | "x") => {
            let wide = wide(d) << 31;
            return Some(match (reg(d, "w x", false), reg(m, "w x", false)) {
                (Some(d), Some(m)) => 0x2a00_03e0 | wide | m << 16 | d,
                _ => 0x1100_0000 | wide | reg(m, "w x", true)? << 5 | reg(d, "w x", true)?,
            });
        }
        ("tst", [_, _, ..]) => return shortened("ands", 0),
        ("neg" | "negs", [_, _, ..]) => return shortened(if name == "neg" { "sub" } else { "subs" }, 1),
        ("mvn", [_, _, ..]) => return shortened("orn", 1),
        ("bic" | "orn" | "eon" | "bics", [d, s, m, more @ ..]) if d.key.len() == 1 => {
            let k = ["bic", "orn", "eon", "bics"].iter().position(|n| *n == name).unwrap() as u32;
            if m.key == "#" && name != "bics" {
                let all = [d.clone(), s.clone(), Arg { n: Some(!m.n?), ..m.clone() }];
                return by_hand(logic[k as usize], &all);
            }
            return shifted(0x0a20_0000 | k << 29, d, s, m, more, true);
        }
        _ => {}
    }
    if let Some(k) = sums.iter().position(|n| *n == name) {
        let k = [0, 1, 2, 3][k];
        return summed(k, a, false);
    }
    if let (Some(k), [d, s, m, more @ ..]) = (logic.iter().position(|n| *n == name), a)
        && d.key.len() == 1
    {
        if m.key == "#" {
            let bits = 32 << wide(d);
            let v = m.n? as u64;
            if bits == 32 && v >> 32 != 0 && v >> 32 != 0xffff_ffff || !more.is_empty() || s.key != d.key {
                return None;
            }
            return Some(0x1200_0000 | wide(d) << 31 | (k as u32) << 29 | bit_pattern(v, bits)? << 10 | reg(s, "w x", false)? << 5 | reg(d, "w x", k != 3)?);
        }
        return shifted(0x0a00_0000 | (k as u32) << 29, d, s, m, more, true);
    }
    match (name, a) {
        ("mov", [d, m]) if m.key == "#" => {
            let v = if d.key == "w" { m.n? as u32 as u64 } else { m.n? as u64 };
            let halves = if d.key == "w" { 2 } else { 4 };
            let top = if d.key == "w" { 0xffff_ffff } else { u64::MAX };
            let rd = reg(d, "w x", false);
            for (op, v) in [(0x5280_0000, v), (0x1280_0000, !v & top)] {
                if let Some(h) = (0..halves).find(|h| v & !(0xffff << (h * 16)) == 0) {
                    return Some(op | wide(d) << 31 | h << 21 | ((v >> (h * 16)) as u32 & 0xffff) << 5 | rd?);
                }
            }
            Some(0x3200_03e0 | wide(d) << 31 | bit_pattern(v, 32 << wide(d))? << 10 | reg(d, "w x", true)?)
        }
        ("movz" | "movn" | "movk", [d, n, s]) if s.key == "lsl" && n.key == "#" => {
            let (n, s) = (u32::try_from(n.n?).ok().filter(|n| *n < 1 << 16)?, s.n?);
            if s % 16 != 0 || !(0..32 << wide(d)).contains(&s) {
                return None;
            }
            let op = match name {
                "movz" => 0x5280_0000,
                "movn" => 0x1280_0000,
                _ => 0x7280_0000,
            };
            Some(op | wide(d) << 31 | (s as u32 / 16) << 21 | n << 5 | reg(d, "w x", false)?)
        }
        ("lsl", [d, s, n]) if n.key == "#" && d.key == s.key => {
            let bits = 32 << wide(d);
            let n = u32::try_from(n.n?).ok().filter(|n| *n < bits)?;
            Some(0x5300_0000 | wide(d) << 31 | wide(d) << 22 | (bits - n) % bits << 16 | (bits - 1 - n) << 10 | reg(s, "w x", false)? << 5 | reg(d, "w x", false)?)
        }
        ("fmov", [d, n]) if n.key == "#f" || n.key == "#" => {
            let f = small_float(n.real.or(n.n.map(|n| n as f64))?)?;
            let vector = |op: u32| Some(op | f >> 5 << 16 | (f & 31) << 5 | d.regs[0].n as u32);
            match d.key.as_str() {
                "h" => Some(0x1ee0_1000 | f << 13 | d.regs[0].n as u32),
                "s" => Some(0x1e20_1000 | f << 13 | d.regs[0].n as u32),
                "d" => Some(0x1e60_1000 | f << 13 | d.regs[0].n as u32),
                "v.4h" => vector(0x0f00_fc00),
                "v.8h" => vector(0x4f00_fc00),
                "v.2s" => vector(0x0f00_f400),
                "v.4s" => vector(0x4f00_f400),
                "v.2d" => vector(0x6f00_f400),
                _ => None,
            }
        }
        ("movi", [d, n]) if matches!(d.key.as_str(), "d" | "v.2d") => {
            let v = n.n? as u64;
            let bytes = v.to_le_bytes();
            if bytes.iter().any(|b| !matches!(b, 0 | 255)) {
                return None;
            }
            let m = bytes.iter().enumerate().fold(0, |m, (i, b)| m | ((*b & 1) as u32) << i);
            Some(if d.key == "d" { 0x2f00_e400 } else { 0x6f00_e400 } | m >> 5 << 16 | (m & 31) << 5 | d.regs[0].n as u32)
        }
        ("movi" | "mvni" | "orr" | "bic", [d, n, s]) if n.key == "#" && matches!(s.key.as_str(), "lsl" | "msl") => {
            let (v, by) = (u32::try_from(n.n?).ok().filter(|n| *n < 256)?, s.n?);
            let half = matches!(d.key.as_str(), "v.4h" | "v.8h");
            if by % 8 != 0 || !(0..if half { 16 } else { 32 }).contains(&by) || !half && !matches!(d.key.as_str(), "v.2s" | "v.4s") {
                return None;
            }
            let ones = s.key == "msl";
            if ones && (half || !matches!(by, 8 | 16) || !name.starts_with('m')) {
                return None;
            }
            let mode = if ones { 12 | (by as u32 / 8 - 1) } else { (if half { 8 } else { 0 }) | (by as u32 / 8) << 1 | !name.starts_with('m') as u32 };
            let full = matches!(d.key.as_str(), "v.8h" | "v.4s") as u32;
            let inverts = matches!(name, "mvni" | "bic") as u32;
            Some(0x0f00_0400 | full << 30 | inverts << 29 | v >> 5 << 16 | mode << 12 | (v & 31) << 5 | d.regs[0].n as u32)
        }
        ("bfxil" | "sbfx" | "ubfx", [d, s, from, len]) => {
            let bits = 32 << wide(d);
            let (from, len) = (u32::try_from(from.n?).ok()?, u32::try_from(len.n?).ok()?);
            if len == 0 || from + len > bits || d.key != s.key {
                return None;
            }
            let op = match name {
                "bfxil" => 0x3300_0000,
                "sbfx" => 0x1300_0000,
                _ => 0x5300_0000,
            };
            Some(op | wide(d) << 31 | wide(d) << 22 | from << 16 | (from + len - 1) << 10 | reg(s, "w x", false)? << 5 | reg(d, "w x", false)?)
        }
        _ if matches!(name, "ldraa" | "ldrab") => None,
        _ if name.starts_with("ldr") || name.starts_with("str") || name.starts_with("prf") => moved(name, a),
        _ if name.starts_with("ld") || name.starts_with("st") => {
            let [list, m] = a else { return None };
            if m.key != "[x],#" || !list.key.starts_with('{') {
                return None;
            }
            let one = list.key.trim_start_matches('{').split([',', '}']).next()?;
            let size = match one {
                "v.b" => 1,
                "v.h" => 2,
                "v.s" => 4,
                "v.d" | "v.8b" | "v.4h" | "v.2s" | "v.1d" => 8,
                _ => 16,
            };
            let each = if name.ends_with('r') {
                match one.as_bytes().last()? {
                    b'b' => 1,
                    b'h' => 2,
                    b's' => 4,
                    _ => 8,
                }
            } else {
                size
            };
            if m.n? != each * list.regs.len() as i64 {
                return None;
            }
            let through = Arg { key: "[x],x".into(), regs: vec![m.regs[0], Reg::general(ZERO)], n: None, ..m.clone() };
            let form = table().get(name)?.split('|').find_map(|f| by_form(f, &[list.clone(), Arg { regs: vec![m.regs[0], Reg::general(0)], ..through.clone() }]))?;
            Some(form | 31 << 16)
        }
        _ => None,
    }
}
fn shifted(op: u32, d: &Arg, s: &Arg, m: &Arg, more: &[Arg], turns: bool) -> Option<u32> {
    if d.key != s.key || s.key != m.key {
        return None;
    }
    let wide = (d.key == "x") as u32;
    let (how, by) = match more {
        [] => (0, 0),
        [x] => (SHIFTS.iter().position(|s| *s == x.key).filter(|k| turns || *k < 3)? as u32, u32::try_from(x.n?).ok().filter(|n| *n < 32 << wide)?),
        _ => return None,
    };
    Some(op | wide << 31 | how << 22 | by << 10 | reg(m, "w x", false)? << 16 | reg(s, "w x", false)? << 5 | reg(d, "w x", false)?)
}
fn summed(k: u32, a: &[Arg], compares: bool) -> Option<u32> {
    let [d, s, m, more @ ..] = a else { return None };
    if !matches!(d.key.as_str(), "w" | "x") || d.key != s.key {
        return None;
    }
    let (wide, sets) = ((d.key == "x") as u32, k & 1 != 0);
    let has_sp = [d, s].iter().any(|r| r.regs[0].n == SP);
    if m.key == "#" {
        let (mut k, mut n) = (k, m.n?);
        if n < 0 {
            (k, n) = (k ^ 2, -n);
        }
        let (n, up) = match (more, n) {
            ([], 0..4096) => (n, 0),
            ([], _) if n & 4095 == 0 && n >> 12 < 4096 => (n >> 12, 1),
            ([x], 0..4096) if x.key == "lsl" && matches!(x.n, Some(0 | 12)) => (n, (x.n == Some(12)) as u32),
            _ => return None,
        };
        let rd = if compares { 31 } else { reg(d, "w x", !sets)? };
        return Some(0x1100_0000 | wide << 31 | k << 29 | up << 22 | (n as u32) << 10 | reg(s, "w x", true)? << 5 | rd);
    }
    let how = more.first().map(|x| x.key.as_str());
    let extends = how.is_some_and(|h| EXTENSIONS.contains(&h));
    if !extends && !has_sp {
        return shifted(0x0b00_0000 | k << 29, d, s, m, more, false);
    }
    let by = u32::try_from(more.first().map_or(Some(0), |x| x.n)?).ok().filter(|n| *n < 5)?;
    let kind = match how {
        None | Some("lsl") => 2 + wide,
        Some(h) => EXTENSIONS.iter().position(|e| *e == h)? as u32,
    };
    if more.len() > 1 || m.key == "x" && kind & 3 != 3 || m.key == "w" && kind & 3 == 3 && wide == 1 || wide == 0 && m.key == "x" {
        return None;
    }
    let rd = if compares { 31 } else { reg(d, "w x", !sets)? };
    Some(0x0b20_0000 | wide << 31 | k << 29 | reg(m, "w x", false)? << 16 | kind << 13 | by << 10 | reg(s, "w x", true)? << 5 | rd)
}
fn moved(name: &str, a: &[Arg]) -> Option<u32> {
    let [t, m] = a else { return None };
    let (base, size) = if name.starts_with("prf") {
        let n = match (&t.word, t.n) {
            (Some(w), _) => named("prfm", w)?,
            (_, Some(n @ 0..32)) => n as u32,
            _ => return None,
        };
        (0xf980_0000 | n, 8)
    } else {
        let form = table().get(name)?.split('|').find(|f| f.split(' ').nth(1).is_some_and(|p| p.split('@').next() == Some(&t.key)) && f.ends_with(" [x]@5s"))?;
        let size = match (name.as_bytes().last()?, t.key.as_str()) {
            (b'b', _) | (_, "b") => 1,
            (b'h', _) | (_, "h") => 2,
            (b'w', _) | (_, "w" | "s") => 4,
            (_, "q") => 16,
            _ => 8,
        };
        (u32::from_str_radix(&form[..8], 16).unwrap() | reg(t, &t.key, false)?, size)
    };
    let at = reg(&Arg { key: "x".into(), regs: vec![m.regs.first().copied()?], ..m.clone() }, "x", true)? << 5;
    match m.key.as_str() {
        "[x]" => Some(base | at),
        "[x,#]" => {
            let n = m.n?;
            if n >= 0 && n % size == 0 && n / size < 4096 {
                return Some(base | at | ((n / size) as u32) << 10);
            }
            (-256..256).contains(&n).then_some((base & !(1 << 24)) | at | (n as u32 & 511) << 12)
        }
        "[x,x]" | "[x,w]" => {
            let by = m.n.unwrap_or(0);
            if by != 0 && 1 << by != size {
                return None;
            }
            let kind = match (m.word.as_deref(), m.key.as_str()) {
                (None | Some("lsl"), "[x,x]") => 3,
                (Some("sxtx"), "[x,x]") => 7,
                (Some("uxtw"), "[x,w]") => 2,
                (Some("sxtw"), "[x,w]") => 6,
                _ => return None,
            };
            let index = Arg { key: "x".into(), regs: vec![m.regs[1]], ..m.clone() };
            Some((base & !(1 << 24)) | 1 << 21 | 2 << 10 | at | kind << 13 | ((by != 0) as u32) << 12 | reg(&index, "x", false)? << 16)
        }
        _ => None,
    }
}

fn system(name: &str, a: &[Arg]) -> Option<R<u32>> {
    let word = |a: &Arg| a.word.clone().unwrap_or_default();
    let unknown = |a: &Arg| Some(bad(a.at, format!("`{}` is not known to `{name}`", word(a))));
    let place = |a: &Arg| {
        let w = word(a);
        named("reg", &w).or_else(|| {
            let mut p = w.strip_prefix('s')?.split('_').map(|p| p.trim_start_matches('c').parse::<u32>().ok());
            let mut next = |most: u32| p.next()?.filter(|n| *n < most);
            Some(next(4)? << 14 | next(8)? << 11 | next(16)? << 7 | next(16)? << 3 | next(8)?)
        })
    };
    match (name, a) {
        ("mrs", [t, s]) if s.key == "word" => match (place(s), reg(t, "x", false)) {
            (Some(p), Some(t)) => Some(Ok(0xd520_0000 | p << 5 | t)),
            (None, _) => unknown(s),
            _ => None,
        },
        ("msr", [s, t]) if s.key == "word" => match (place(s), reg(t, "x", false)) {
            (Some(p), Some(t)) => Some(Ok(0xd500_0000 | p << 5 | t)),
            (None, _) => unknown(s),
            _ => None,
        },
        ("isb", []) => Some(Ok(0xd503_3fdf)),
        ("dmb" | "dsb" | "isb", [k]) => {
            let n = match (&k.word, k.n) {
                (Some(w), _) => named(name, w),
                (_, Some(n @ 0..16)) => Some(n as u32),
                _ => None,
            };
            let Some(n) = n else { return unknown(k) };
            Some(Ok(match name {
                "dmb" => 0xd503_30bf,
                "dsb" => 0xd503_309f,
                _ => 0xd503_30df,
            } | n << 8))
        }
        ("dc" | "ic" | "at" | "tlbi", [k, rest @ ..]) => {
            let Some(n) = named(name, &word(k)) else { return unknown(k) };
            let t = match rest {
                [] => 31,
                [t] => reg(t, "x", false)?,
                _ => return None,
            };
            Some(Ok(0xd508_0000 | n << 5 | t))
        }
        ("bti", []) => Some(Ok(0xd503_241f)),
        ("bti", [k]) => named("bti", &word(k)).map(Ok).or_else(|| unknown(k)),
        _ => None,
    }
}

fn writes_nothing(name: &str) -> bool {
    matches!(name, "cmp" | "cmn" | "tst" | "ccmp" | "ccmn" | "fcmp" | "fcmpe" | "fccmp" | "fccmpe" | "msr" | "prfm" | "prfum" | "dc" | "ic" | "at" | "tlbi" | "blr" | "cbz" | "cbnz" | "tbz" | "tbnz" | "setf8" | "setf16" | "rmif" | "wfet" | "wfit")
        || name.starts_with("st") && !matches!(name, "stxr" | "stxrb" | "stxrh" | "stlxr" | "stlxrb" | "stlxrh" | "stxp" | "stlxp")
}
fn beyond_registers(name: &str) -> bool {
    matches!(name, "mrs" | "msr" | "sys" | "sysl" | "dc" | "ic" | "at" | "tlbi" | "svc" | "hvc" | "smc" | "hlt" | "dmb" | "dsb" | "isb" | "sb" | "ssbb" | "pssbb" | "csdb" | "esb" | "wfe" | "wfi" | "wfet" | "wfit" | "sev" | "sevl" | "yield" | "dgh" | "clrex" | "bl" | "irg" | "paciasp" | "pacibsp" | "autiasp" | "autibsp" | "paciaz" | "pacibz" | "autiaz" | "autibz" | "xpaclri")
        || name.starts_with("blr")
        || name.starts_with("sm") && matches!(name, "smstart" | "smstop")
}
fn writes_second(name: &str) -> bool {
    matches!(name, "ldp" | "ldnp" | "ldpsw" | "ldxp" | "ldaxp") || ["ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin", "swp"].iter().any(|p| name.starts_with(p))
}
fn writes_first(name: &str) -> bool {
    !writes_nothing(name) && !["ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin", "swp"].iter().any(|p| name.starts_with(p))
}

enum Piece {
    Label(String),
    Word(u32),
    Jump { word: u32, bits: u32, at_bit: u32, to: String, at: u32 },
}

pub(crate) fn assemble(text: &str, operands: &[Operand], regs: &[Reg], consts: &[(String, i64)]) -> R<(Vec<u8>, Seen)> {
    let lines = lines(text)?;
    let labels: Vec<String> = lines.iter().filter_map(|l| if let [(Tok::Word(w), _), (Tok::Sign(':'), _), ..] = &l[..] { Some(w.clone()) } else { None }).collect();
    let mut p = Reader { operands, regs, seen: Seen::new() };
    let mut out: Vec<Piece> = vec![];
    for toks in &lines {
        let mut l = Line::new(toks, consts);
        while let (Tok::Word(w), Tok::Sign(':')) = (l.peek(), l.after(1)) {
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
        let at = l.at();
        let Some(name) = l.word() else { return bad(at, "expected an instruction") };
        l.bump();
        if matches!(name, ".inst" | ".long") {
            p.seen.raw = true;
            loop {
                out.push(Piece::Word(l.number()? as u32));
                if !l.eat(',') {
                    break;
                }
            }
            continue;
        }
        if matches!(name, "ret" | "br" | "eret" | "retaa" | "retab" | "braa" | "brab" | "braaz" | "brabz") {
            return bad(at, format!("`{name}` would leave the function around the assembly; end at the last line instead"));
        }
        let mut args = vec![];
        if !l.over() {
            loop {
                let mut a = p.arg(&mut l, &labels)?;
                if a.key == "[x]" && l.is(',') {
                    l.bump();
                    let next = p.arg(&mut l, &labels)?;
                    match next.key.as_str() {
                        "#" => (a.key, a.n) = ("[x],#".into(), next.n),
                        "x" => {
                            a.key = "[x],x".into();
                            a.regs.extend(next.regs);
                        }
                        _ => return bad(next.at, "expected how far the address moves"),
                    }
                }
                args.push(a);
                if !l.eat(',') {
                    break;
                }
            }
        }
        if !l.over() {
            return bad(l.at(), "expected `,` or the end of the line");
        }
        for (k, a) in args.iter().enumerate() {
            let list = a.key.starts_with('{');
            if k == 0 && writes_first(name) && !a.key.starts_with('[') || k == 1 && writes_second(name) && !a.key.starts_with('[') || k == 1 && name.starts_with("casp") {
                let n = if list { a.regs.len() } else { 1 };
                p.seen.changed.extend(a.regs[..n.min(a.regs.len())].iter().map(|r| (*r, a.at)));
            }
            if a.key.ends_with('!') || a.key.starts_with("[x],") {
                p.seen.changed.push((a.regs[0], a.at));
            }
        }
        if args.iter().any(|a| a.key.starts_with('[')) && !name.starts_with("prf") {
            p.seen.memory.get_or_insert(at);
            if !name.starts_with("ld") || ["ldadd", "ldclr", "ldeor", "ldset", "ldsmax", "ldsmin", "ldumax", "ldumin", "ldxr", "ldaxr", "ldxp", "ldaxp"].iter().any(|p| name.starts_with(p)) {
                p.seen.writes.get_or_insert(at);
            }
        }
        p.seen.apart |= name.starts_with("stx") || name.starts_with("stlx") || name.starts_with("ldp") || name.starts_with("ldxp") || name.starts_with("ldaxp");
        if beyond_registers(name) {
            p.seen.system.get_or_insert(at);
        }
        if matches!(name, "bl" | "blr") {
            p.seen.changed.push((Reg::general(30), at));
            p.seen.implied.push(("bl", Reg::general(30), at));
            p.seen.stack.get_or_insert(at);
        }
        if args.iter().any(|a| (a.key.ends_with('!') || a.key.starts_with("[x],")) && a.regs[0] == Reg::general(SP)) {
            p.seen.stack.get_or_insert(at);
        }
        let to = args.last().filter(|a| a.key == "label");
        let jump = match (name, &args[..]) {
            ("b", [_]) => Some((0x1400_0000, 26, 0)),
            ("bl", [_]) => Some((0x9400_0000, 26, 0)),
            ("cbz" | "cbnz", [r, _]) => reg(r, "w x", false).map(|n| (0x3400_0000 | (name == "cbnz") as u32 * (1 << 24) | (r.key == "x") as u32 * (1 << 31) | n, 19, 5)),
            ("tbz" | "tbnz", [r, n, _]) => match (reg(r, "w x", false), n.n) {
                (Some(t), Some(b)) if (0..if r.key == "x" { 64 } else { 32 }).contains(&b) => Some((0x3600_0000 | (name == "tbnz") as u32 * (1 << 24) | (b as u32 >> 5) << 31 | (b as u32 & 31) << 19 | t, 14, 5)),
                _ => None,
            },
            ("adr", [r, _]) => reg(r, "x", false).map(|n| (0x1000_0000 | n, 21, 5)),
            _ => name.strip_prefix("b.").and_then(|c| {
                let c = match c {
                    "hs" => "cs",
                    "lo" => "cc",
                    c => c,
                };
                CONDITIONS.iter().position(|x| *x == c).map(|c| (0x5400_0000 | c as u32, 19, 5))
            }),
        };
        if let Some((word, bits, at_bit)) = jump {
            let Some(to) = to else { return bad(at, "a jump goes to a label of the same text") };
            p.seen.jumps = true;
            out.push(Piece::Jump { word, bits, at_bit, to: to.word.clone().unwrap(), at });
            continue;
        }
        let known = table().get(name);
        if known.is_none() && !mnemonics().any(|m| m == name) {
            return bad(at, format!("`{name}` is not an instruction known here"));
        }
        if name.starts_with("casp") && args.len() == 5 && (args[0].regs[0].n % 2 != 0 || args[2].regs[0].n % 2 != 0 || args[1].regs[0].n != args[0].regs[0].n + 1 || args[3].regs[0].n != args[2].regs[0].n + 1) {
            return bad(at, format!("`{name}` takes pairs of neighbouring registers that begin with an even number; name them in the signature with `in`"));
        }
        if matches!(name, "bfi" | "bfc" | "bfxil" | "sbfiz" | "sbfx" | "ubfiz" | "ubfx")
            && let [d, .., from, len] = &args[..]
            && from.n.zip(len.n).is_some_and(|(f, l)| f + l > if d.key == "x" { 64 } else { 32 })
        {
            return bad(len.at, "the bits would reach beyond the register");
        }
        let word = match system(name, &args) {
            Some(r) => r?,
            None => by_hand(name, &args).or_else(|| known?.split('|').find_map(|f| by_form(f, &args))).ok_or_else(|| {
                let kinds: Vec<&str> = known.map_or(vec![], |k| k.split('|').filter(|f| f.split(' ').count() == args.len() + 1).collect());
                let show = |f: &str| f.split(' ').skip(1).map(|p| if p.starts_with("cc") { "cc" } else { p.split(['@', '=', ':']).next().unwrap().trim_end_matches(|c: char| c.is_ascii_digit()) }).collect::<Vec<_>>().join(", ");
                let some: Vec<String> = kinds.iter().take(4).map(|f| format!("`{}`", show(f))).collect();
                Bad { at, message: if some.is_empty() { format!("`{name}` does not take these operands") } else { format!("`{name}` does not take these operands or numbers; it takes {}{}", some.join(" or "), if kinds.len() > 4 { " and others" } else { "" }) } }
            })?,
        };
        out.push(Piece::Word(word));
    }
    let mut starts = vec![];
    let mut at = 0i64;
    for piece in &out {
        starts.push(at);
        at += !matches!(piece, Piece::Label(_)) as i64;
    }
    let mut o = vec![];
    for (k, piece) in out.iter().enumerate() {
        let word = match piece {
            Piece::Label(_) => continue,
            Piece::Word(w) => *w,
            Piece::Jump { word, bits, at_bit, to, at } => {
                let target = out.iter().position(|p| matches!(p, Piece::Label(l) if l == to)).unwrap();
                let by = starts[target] - starts[k];
                if *bits == 21 {
                    word | ((by << 2 >> 2) as u32 & 0x7ffff) << 5
                } else {
                    if by < -(1 << (bits - 1)) || by >= 1 << (bits - 1) {
                        return bad(*at, "the label is too far away for this jump");
                    }
                    word | (by as u32 & ((1u32 << bits) - 1)) << at_bit
                }
            }
        };
        o.extend_from_slice(&word.to_le_bytes());
    }
    Ok((o, p.seen))
}
