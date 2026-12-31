use crate::cx::{Cx, Part};
use crate::homes::{Home, Record};
use crate::layout::{Kind, Lay, Tag};
use dream_ir::{FuncId, Module};
use dream_thir::{DefId, FloatTy, Ty, TyKind};
use std::sync::OnceLock;

const MOST_ITEMS: usize = 8;
const MOST_TEXT: usize = 80;
const MOST_NESTED: usize = 4;
const DEEPEST: u32 = 4;
const LARGEST: u64 = 1 << 40;
const GROUP: u64 = 16;

pub trait Memory {
    fn read(&self, at: u64, into: &mut [u8]) -> bool;
}

pub struct Recorded<'a> {
    cx: Cx<'a>,
    made: Vec<OnceLock<Option<Made>>>,
}

pub struct Made {
    pub module: Module,
    pub record: Box<Record>,
}

impl<'a> Recorded<'a> {
    pub(crate) fn new(cx: Cx<'a>) -> Recorded<'a> {
        let made = (0..cx.inst_count()).map(|_| OnceLock::new()).collect();
        Recorded { cx, made }
    }

    pub fn of(&self, f: FuncId) -> Option<&Made> {
        self.made[f.0 as usize].get_or_init(|| dream_base::crash::catch(|| self.make(f)).ok().flatten()).as_ref()
    }

    fn make(&self, f: FuncId) -> Option<Made> {
        let key = self.cx.inst_of(f).key;
        if matches!(key.part, Part::State | Part::Extern(..) | Part::Import(..) | Part::Handed | Part::Block(_) | Part::Early) {
            return None;
        }
        let mut compiled = crate::entry::compile(&self.cx, &mut Default::default(), key);
        let mut record = compiled.record.take()?;
        record.wraps = !matches!(key.part, Part::Fn | Part::Lent | Part::Chained | Part::Closure(_) | Part::OwnedCode(_) | Part::Held { .. });
        Some(Made { module: crate::alone(&self.cx, f, compiled)?, record })
    }
}

impl Recorded<'_> {
    pub fn show(&self, home: &Home, slot_at: u64, memory: &dyn Memory, room: usize) -> Option<String> {
        let mut at = slot_at.wrapping_add(home.off as i64 as u64);
        let s = Shower { cx: &self.cx, memory, room };
        if let Some(off) = home.through {
            at = s.word(slot_at)?.wrapping_add(off as i64 as u64);
        }
        let mut out = String::new();
        s.value(home.lay, at, 0, &mut out)?;
        Some(out)
    }
}

struct Shower<'a> {
    cx: &'a Cx<'a>,
    memory: &'a dyn Memory,
    room: usize,
}

fn extended(bits: u64, bytes: u32) -> i64 {
    let unused = 64 - bytes.min(8) * 8;
    ((bits << unused) as i64) >> unused
}

impl Shower<'_> {
    fn number(&self, at: u64, bytes: u32) -> Option<u64> {
        let mut b = [0; 8];
        self.memory.read(at, &mut b[..bytes as usize]).then(|| u64::from_le_bytes(b))
    }
    fn word(&self, at: u64) -> Option<u64> {
        self.number(at, self.cx.word() as u32)
    }
    fn name(&self, d: DefId) -> &'static str {
        self.cx.p.defs[d].name.as_str()
    }

    fn text(&self, at: u64, len: u64, out: &mut String) -> Option<()> {
        if len > LARGEST {
            return None;
        }
        let mut bytes = vec![0; (len as usize).min(MOST_TEXT)];
        if !bytes.is_empty() && !self.memory.read(at, &mut bytes) {
            return None;
        }
        let whole = match std::str::from_utf8(&bytes) {
            Ok(t) => t,
            Err(e) if e.error_len().is_none() && bytes.len() < len as usize => std::str::from_utf8(&bytes[..e.valid_up_to()]).unwrap(),
            Err(_) => return None,
        };
        *out += &format!("{whole:?}");
        if whole.len() < len as usize {
            *out += &format!(".. ({len} bytes)");
        }
        Some(())
    }
    fn items(&self, elem: Ty, at: u64, len: u64, depth: u32, out: &mut String) -> Option<()> {
        if len > LARGEST {
            return None;
        }
        let lay = self.cx.layout(elem);
        out.push('[');
        self.some_of(len, if depth == 0 { MOST_ITEMS } else { MOST_NESTED }, out, |i, out| self.value(lay, at + i * lay.size, depth + 1, out))?;
        out.push(']');
        Some(())
    }
    fn some_of(&self, len: u64, most: usize, out: &mut String, mut each: impl FnMut(u64, &mut String) -> Option<()>) -> Option<()> {
        for i in 0..len {
            if i > 0 {
                *out += ", ";
            }
            if i as usize == most || i > 0 && out.len() > self.room {
                *out += &format!(".. {} more", len - i);
                break;
            }
            each(i, out)?;
        }
        Some(())
    }
    fn fields(&self, lays: &[crate::layout::FieldLay], names: Option<&[dream_thir::Field]>, at: u64, depth: u32, out: &mut String) -> Option<()> {
        let real: Vec<usize> = (0..lays.len()).filter(|i| !self.cx.is_ghost(lays[*i].lay.ty)).collect();
        self.some_of(real.len() as u64, usize::MAX, out, |i, out| {
            let i = real[i as usize];
            if let Some(n) = names {
                *out += &format!("{}: ", n[i].name);
            }
            let f = &lays[i];
            self.value(f.lay, at + f.off as u64, depth + 1, out)
        })
    }
    fn part(&self, lay: Lay, at: u64, name: &str) -> Option<(Lay, u64)> {
        let TyKind::Adt(d, _) = lay.ty.kind() else { return None };
        let k = self.cx.p.adts[&d].variants[0].fields.iter().position(|f| f.name.as_str() == name)?;
        let f = &lay.fields()[k];
        Some((f.lay, at + f.off as u64))
    }
    fn part_word(&self, lay: Lay, at: u64, name: &str) -> Option<u64> {
        self.word(self.part(lay, at, name)?.1)
    }

    fn value(&self, lay: Lay, at: u64, depth: u32, out: &mut String) -> Option<()> {
        if depth > DEEPEST {
            *out += "..";
            return Some(());
        }
        match lay.ty.kind() {
            TyKind::Bool => *out += ["false", "true"].get(self.number(at, 1)? as usize)?,
            TyKind::Char => *out += &format!("{:?}", char::from_u32(self.number(at, 4)? as u32)?),
            TyKind::Int(i) => {
                let bits = self.number(at, lay.size as u32)?;
                *out += &if i.signed() { extended(bits, lay.size as u32).to_string() } else { bits.to_string() };
            }
            TyKind::Float(FloatTy::F16) => *out += &dream_base::half::text(self.number(at, 2)? as u16),
            TyKind::Float(FloatTy::F32) => *out += &format!("{:?}", f32::from_bits(self.number(at, 4)? as u32)),
            TyKind::Float(FloatTy::F64) => *out += &format!("{:?}", f64::from_bits(self.number(at, 8)?)),
            TyKind::Str => self.text(self.word(at)?, self.word(at + self.cx.word() as u64)?, out)?,
            TyKind::Slice(t) => self.items(t, self.word(at)?, self.word(at + self.cx.word() as u64)?, depth, out)?,
            TyKind::View(t) => {
                let inner = self.cx.layout(t);
                let at = if inner.ssa { at } else { self.word(at)? };
                self.value(inner, at, depth, out)?;
            }
            TyKind::MutRef(t) if t.lies_apart() => self.value(self.cx.layout(t), at, depth, out)?,
            TyKind::MutRef(t) => self.value(self.cx.layout(t), self.word(at)?, depth, out)?,
            TyKind::Ptr(_) => *out += &format!("0x{:x}", self.word(at)?),
            TyKind::Tuple(_) => {
                out.push('(');
                if let Kind::Struct(fields) = &lay.kind {
                    self.fields(fields, None, at, depth, out)?;
                }
                out.push(')');
            }
            TyKind::Array(..) => {
                let Kind::Array { elem, count } = &lay.kind else { return None };
                self.items(elem.ty, at, *count, depth, out)?;
            }
            TyKind::ErrorSet(errors) => {
                let k = self.variant(lay, at)?;
                let f = lay.variant(k as u32).fields.first()?;
                debug_assert_eq!(f.lay.ty, errors[k]);
                self.value(f.lay, at + f.off as u64, depth, out)?;
            }
            TyKind::Adt(d, args) => return self.adt(d, args, lay, at, depth, out),
            TyKind::Fn(_) | TyKind::Closure(..) => *out += "fn",
            _ => *out += "..",
        }
        Some(())
    }

    fn variant(&self, lay: Lay, at: u64) -> Option<usize> {
        let Kind::Enum { tag, variants } = &lay.kind else { return None };
        match *tag {
            Tag::None { only } => (only != u32::MAX).then_some(only as usize),
            Tag::Direct { ty } => {
                let t = extended(self.number(at, ty.bytes())?, ty.bytes());
                variants.iter().position(|v| !v.absent && v.tag == t)
            }
            Tag::Niche { ty, off, dataful, .. } => {
                let t = extended(self.number(at + off as u64, ty.bytes())?, ty.bytes());
                Some(variants.iter().enumerate().position(|(i, v)| i as u32 != dataful && !v.absent && v.tag == t).unwrap_or(dataful as usize))
            }
        }
    }

    fn adt(&self, d: DefId, args: &[Ty], lay: Lay, at: u64, depth: u32, out: &mut String) -> Option<()> {
        let lang = &self.cx.lang;
        let adt = &self.cx.p.adts[&d];
        if d == lang.string {
            let (bytes, at) = self.part(lay, at, "bytes")?;
            return self.text(self.part_word(bytes, at, "ptr")?, self.part_word(bytes, at, "len")?, out);
        }
        if d == lang.vec {
            return self.items(args[0], self.part_word(lay, at, "ptr")?, self.part_word(lay, at, "len")?, depth, out);
        }
        if d == lang.map {
            return self.map(args, lay, at, depth, out);
        }
        let in_std = self.cx.p.is_std(d);
        if !adt.is_enum && in_std && !matches!(self.name(d), "Range" | "RangeInclusive" | "RangeFrom" | "RangeTo" | "Duration") {
            *out += self.name(d);
            if let [only] = lay.fields() {
                out.push(' ');
                return self.value(only.lay, at + only.off as u64, depth, out);
            }
            if let Some(len) = self.part_word(lay, at, "len") {
                *out += &format!(" of {len}");
            }
            return Some(());
        }
        let k = if adt.is_enum { self.variant(lay, at)? } else { 0 };
        let v = &adt.variants[k];
        let fields = if adt.is_enum { &lay.variant(k as u32).fields[..] } else { lay.fields() };
        *out += if adt.is_enum { v.name.as_str() } else { self.name(d) };
        if fields.iter().all(|f| self.cx.is_ghost(f.lay.ty)) {
            return Some(());
        }
        *out += if v.tuple { "(" } else { " { " };
        self.fields(fields, (!v.tuple).then_some(&v.fields), at, depth, out)?;
        *out += if v.tuple { ")" } else { " }" };
        Some(())
    }

    fn map(&self, args: &[Ty], lay: Lay, at: u64, depth: u32, out: &mut String) -> Option<()> {
        let [tags, mask, len] = [self.part_word(lay, at, "tags")?, self.part_word(lay, at, "mask")?, self.part_word(lay, at, "len")?];
        let slots = self.part(lay, at, "slots")?;
        if mask > LARGEST || len > mask + GROUP {
            return None;
        }
        let TyKind::Ptr(slot) = slots.0.ty.kind() else { return None };
        let (slot, first) = (self.cx.layout(slot), self.word(slots.1)?);
        let mut found = vec![];
        for seat in 0..mask + GROUP {
            if found.len() == 64.min(len as usize) {
                break;
            }
            if self.number(tags + seat, 1)? == 0 {
                continue;
            }
            let here = first + seat * slot.size;
            let (key, value) = (self.part(slot, here, "key")?, self.part(slot, here, "value")?);
            let mut text = String::new();
            self.value(key.0, key.1, depth + 1, &mut text)?;
            if !value.0.zero() {
                text += ": ";
                self.value(value.0, value.1, depth + 1, &mut text)?;
            }
            found.push(text);
        }
        found.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b)));
        let _ = args;
        out.push('{');
        self.some_of(len, MOST_ITEMS, out, |i, out| {
            *out += found.get(i as usize)?;
            Some(())
        })?;
        out.push('}');
        Some(())
    }
}
