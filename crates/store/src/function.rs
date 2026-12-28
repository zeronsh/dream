use crate::{Kind, key};
use dream_base::{FxHashMap, Hash128, Span};
use dream_ir::describe::{Describe, Numbering, Words};
use dream_ir::{FuncAttrs, FuncId, Function, Module, Sym, TrapCode};
use dream_x64::obj::{Code, End, Endings, Height, Jump, Reloc, RelocKind, RelocTarget};
use std::hash::{Hash, Hasher};

pub struct FunctionKey {
    pub key: Hash128,
    spans: Numbering<Span>,
    symbols: Numbering<Sym>,
}

impl FunctionKey {
    pub fn new(module: &Module, f: &Function, configuration: u64, given: &[u8], callee_facts: impl Fn(FuncId) -> u64) -> FunctionKey {
        let FuncAttrs { inline, insists: _, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near: _, grows: _, align_log2, block: _, laws: _ } = f.attrs;
        let mut d = Describe::of(f);
        d.told(module, |sym, out: &mut Words| match sym {
            Sym::Func(f) => {
                let d = &module.decls[f];
                out.0.str(&d.name);
                d.sig.hash(out);
                d.given.hash(out);
                out.write_u64(callee_facts(f));
            }
            Sym::Global(g) => {
                let g = &module.globals[g];
                out.write_u64((g.align_log2 as u64) << 1 | g.writable as u64);
                out.0.u64(g.zeroed).bytes(&g.data);
            }
        });
        d.out.write_u64(configuration);
        d.out.write(given);
        f.sig.hash(&mut d.out);
        d.out.write_u64((inline as u64) << 8 | pure_ as u64 | (cold as u64) << 1 | (task_entry as u64) << 2 | (export as u64) << 3 | (own_stack as u64) << 4 | (narrow as u64) << 5 | (newer as u64) << 6 | (scalar as u64) << 7 | (small as u64) << 10 | (align_log2 as u64) << 16);
        FunctionKey { key: key(Kind::Code, d.finish()), spans: d.spans, symbols: d.symbols }
    }
}

fn put(out: &mut Vec<u8>, v: u32) {
    out.extend(v.to_le_bytes());
}

fn put_relocs(out: &mut Vec<u8>, relocs: &[Reloc], symbols: &FxHashMap<Sym, u32>) -> Option<()> {
    put(out, relocs.len() as u32);
    for r in relocs {
        let (target, value) = match r.target {
            RelocTarget::Sym(s) => (0, *symbols.get(&s)?),
            RelocTarget::Rodata(o) => (1, o),
            RelocTarget::Code(o) => (2, o),
            RelocTarget::ThreadSlot => (3, 0),
            RelocTarget::TrapOfLibrary => (3, 1),
        };
        put(out, r.offset);
        put(out, (r.kind as u32) << 2 | target);
        put(out, value);
        out.extend(r.addend.to_le_bytes());
    }
    Some(())
}

pub fn encode_code(code: &Code, key: &FunctionKey) -> Option<Vec<u8>> {
    let Code { bytes, rodata, rodata_align, rodata_relocs, align_log2, relocs, traps, lines, frame_size, prologue, unwind, unframed, heights, whole, callees, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, slots: _, endings } = code;
    let spans = &key.spans.index;
    let symbols = &key.symbols.index;
    let mut out = Vec::with_capacity(bytes.len() + rodata.len() + relocs.len() * 20 + traps.len() * 12 + lines.len() * 8 + 64);
    for v in [bytes.len() as u32, rodata.len() as u32, *rodata_align, *align_log2 as u32, *frame_size, *prologue, *has_indirect_calls as u32 | (*asks_system as u32) << 1 | (*makes_no_texts as u32) << 2 | (*looks_outside as u32) << 3, *clobbers as u32, (*clobbers >> 32) as u32, *unwind] {
        put(&mut out, v);
    }
    out.extend(bytes);
    out.extend(rodata);
    put_relocs(&mut out, relocs, symbols)?;
    put_relocs(&mut out, rodata_relocs, symbols)?;
    put(&mut out, traps.len() as u32);
    for (offset, reason, span) in traps {
        put(&mut out, *offset);
        put(&mut out, *reason as u32);
        put(&mut out, *spans.get(span)?);
    }
    put(&mut out, lines.len() as u32);
    for (offset, span) in lines {
        put(&mut out, *offset);
        put(&mut out, *spans.get(span)?);
    }
    for ranges in [unframed, whole] {
        put(&mut out, ranges.len() as u32);
        for (start, end) in ranges {
            put(&mut out, *start);
            put(&mut out, *end);
        }
    }
    put(&mut out, heights.len() as u32);
    for (at, height) in heights {
        put(&mut out, *at);
        put(&mut out, height.0);
    }
    put(&mut out, callees.len() as u32);
    for f in callees {
        put(&mut out, *symbols.get(&Sym::Func(*f))?);
    }
    put(&mut out, endings.is_some() as u32);
    if let Some(Endings { jumps, ends }) = endings.as_deref() {
        put(&mut out, jumps.len() as u32);
        for j in jumps {
            put(&mut out, j.field);
            put(&mut out, j.target << 1 | j.is_wide as u32);
        }
        put(&mut out, ends.len() as u32);
        for e in ends {
            put(&mut out, e.at);
            put(&mut out, e.steps.len() as u32);
            out.extend(&e.steps);
        }
    }
    Some(out)
}

struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn list<T>(&mut self, item_size: usize, mut item: impl FnMut(&mut Self) -> Option<T>) -> Option<Vec<T>> {
        let n = self.u32()? as usize;
        if n.checked_mul(item_size)? > self.0.len() {
            return None;
        }
        (0..n).map(|_| item(self)).collect()
    }
    fn endings(&mut self) -> Option<Endings> {
        let jumps = self.list(8, |r| {
            let (field, target) = (r.u32()?, r.u32()?);
            Some(Jump { field, target: target >> 1, is_wide: target & 1 != 0 })
        })?;
        let ends = self.list(8, |r| {
            let (at, n) = (r.u32()?, r.u32()? as usize);
            Some(End { at, steps: r.take(n)?.to_vec() })
        })?;
        Some(Endings { jumps, ends })
    }
    fn relocs(&mut self, symbols: &[Sym]) -> Option<Vec<Reloc>> {
        self.list(20, |r| {
            let offset = r.u32()?;
            let tag = r.u32()?;
            let value = r.u32()?;
            let kind = *RelocKind::ALL.get((tag >> 2) as usize)?;
            let target = match tag & 3 {
                0 => RelocTarget::Sym(*symbols.get(value as usize)?),
                1 => RelocTarget::Rodata(value),
                2 => RelocTarget::Code(value),
                _ if value == 0 => RelocTarget::ThreadSlot,
                _ => RelocTarget::TrapOfLibrary,
            };
            Some(Reloc { offset, kind, target, addend: i64::from_le_bytes(r.take(8)?.try_into().ok()?) })
        })
    }
}

pub fn decode_code(data: &[u8], key: &FunctionKey) -> Option<Code> {
    let (spans, symbols) = (&key.spans.items, &key.symbols.items);
    let mut r = Reader(data);
    let sizes = [r.u32()?, r.u32()?].map(|n| n as usize);
    let (rodata_align, align_log2, frame_size, prologue, calls, clobbers) = (r.u32()?, r.u32()? as u8, r.u32()?, r.u32()?, r.u32()?, r.u32()? as u64 | (r.u32()? as u64) << 32);
    let (has_indirect_calls, asks_system, makes_no_texts, looks_outside) = (calls & 1 != 0, calls & 2 != 0, calls & 4 != 0, calls & 8 != 0);
    let unwind = r.u32()?;
    let bytes = r.take(sizes[0])?.to_vec();
    let rodata = r.take(sizes[1])?.to_vec();
    let relocs = r.relocs(symbols)?;
    let rodata_relocs = r.relocs(symbols)?;
    let traps = r.list(12, |r| Some((r.u32()?, *TrapCode::ALL.get(r.u32()? as usize)?, *spans.get(r.u32()? as usize)?)))?;
    let lines = r.list(8, |r| Some((r.u32()?, *spans.get(r.u32()? as usize)?)))?;
    let unframed = r.list(8, |r| Some((r.u32()?, r.u32()?)))?;
    let whole = r.list(8, |r| Some((r.u32()?, r.u32()?)))?;
    let heights = r.list(8, |r| Some((r.u32()?, Height(r.u32()?))))?;
    let callees = r.list(4, |r| match symbols.get(r.u32()? as usize)? {
        Sym::Func(f) => Some(*f),
        Sym::Global(_) => None,
    })?;
    let endings = if r.u32()? == 0 { None } else { Some(Box::new(r.endings()?)) };
    Some(Code { bytes, rodata, rodata_align, rodata_relocs, align_log2, relocs, traps, lines, frame_size, prologue, unwind, unframed, heights, whole, callees, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, slots: vec![], endings })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_ir::GlobalId;
    use dream_ir::parse::parse_module;

    const SOURCE: &str = "
global $msg align 1 x6869
func @callee(v0: i64) -> i64 {
b0:
  ret v0
}
func @main(v0: i64) -> i64 {
b0:
  v1 = global $msg+1
  v2 = load.i8 v1 + 0 align 1
  v3 = call @callee(v0)
  v4 = cmp.eq v3, v0
  check.bounds v4
  ret v3
}
entry @main
";

    fn main_key(m: &Module) -> FunctionKey {
        FunctionKey::new(m, m.bodies[m.find("main").unwrap()].as_ref().unwrap(), 0, &[], |_| 0)
    }

    #[test]
    fn keys_ignore_numbering_and_positions_but_not_content() {
        let mut m = parse_module(SOURCE).unwrap();
        let same = main_key(&m).key;
        let shifted = parse_module(&SOURCE.replacen("global", "global $other align 8 x00\nfunc @first() {\nb0:\n ret\n}\nglobal", 1)).unwrap();
        assert_eq!(main_key(&shifted).key, same);
        assert_eq!(main_key(&parse_module(&SOURCE.replace("$msg", "$data7")).unwrap()).key, same);
        for (from, to) in [("$msg+1", "$msg+0"), ("x6869", "x686a"), ("callee", "kallee"), ("check.bounds", "check.panic"), ("cmp.eq", "cmp.ne"), ("ret v3", "ret v0"), ("func @callee(v0: i64)", "func @callee(v0: i64 ctx)")] {
            assert_ne!(main_key(&parse_module(&SOURCE.replace(from, to)).unwrap()).key, same, "{from}");
        }
        let at_a_multiple = main_key(&parse_module(&SOURCE.replace("func @main(v0: i64) -> i64 {", "func @main(v0: i64) -> i64 align 64 {")).unwrap()).key;
        assert_ne!(at_a_multiple, same);
        let id = m.find("main").unwrap();
        let f = m.bodies[id].as_mut().unwrap();
        f.spans.iter_mut().enumerate().for_each(|(i, s)| *s = Span::new(10 + i as u32, 20 + i as u32));
        let spread = main_key(&m).key;
        assert_ne!(spread, same);
        m.bodies[id].as_mut().unwrap().spans.iter_mut().for_each(|s| *s = Span::new(s.lo + 100, s.hi + 100));
        assert_eq!(main_key(&m).key, spread);
        let with_facts = FunctionKey::new(&m, m.bodies[id].as_ref().unwrap(), 0, &[], |_| 1);
        assert_ne!(with_facts.key, spread);
    }

    #[test]
    fn code_moves_to_new_numbers_and_positions() {
        let build = |prefix: &str, at: u32| {
            let mut m = parse_module(&format!("{prefix}{SOURCE}")).unwrap();
            let id = m.find("main").unwrap();
            m.bodies[id].as_mut().unwrap().spans.iter_mut().enumerate().for_each(|(i, s)| *s = Span::new(at + i as u32, at + 1 + i as u32));
            m
        };
        let code = |m: &Module, at: u32| Code {
            bytes: vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
            rodata: vec![7; 9],
            rodata_align: 8,
            rodata_relocs: vec![Reloc { offset: 0, kind: RelocKind::Abs64, target: RelocTarget::Code(3), addend: 0 }],
            align_log2: 5,
            relocs: vec![
                Reloc { offset: 0, kind: RelocKind::Pc32, target: RelocTarget::Sym(Sym::Func(m.find("callee").unwrap())), addend: -4 },
                Reloc { offset: 4, kind: RelocKind::Abs32, target: RelocTarget::Rodata(8), addend: i64::MIN },
                Reloc { offset: 8, kind: RelocKind::Abs32, target: RelocTarget::Sym(Sym::Global(GlobalId(m.globals.iter().position(|g| g.name == "msg").unwrap() as u32))), addend: 1 },
            ],
            traps: vec![(3, TrapCode::Bounds, Span::new(at + 4, at + 5))],
            lines: vec![(0, Span::new(at, at + 1)), (2, Span::new(at + 2, at + 3))],
            frame_size: 24,
            prologue: 3,
            unwind: 0x0400_0003,
            unframed: vec![(0, 3), (9, 12)],
            heights: vec![(0, Height::below(16)), (3, Height::BODY), (9, Height::CALLER)],
            whole: vec![(4, 8)],
            endings: Some(Box::new(Endings { jumps: vec![Jump { field: 5, target: 9, is_wide: false }, Jump { field: 7, target: 0, is_wide: true }], ends: vec![End { at: 12, steps: vec![1, 2, 7] }] })),
            callees: vec![m.find("callee").unwrap()],
            has_indirect_calls: true,
            asks_system: true,
            looks_outside: true,
            makes_no_texts: true,
            clobbers: 0x1_0000_1234,
            slots: vec![],
        };
        let old = build("", 10);
        let encoded = encode_code(&code(&old, 10), &main_key(&old)).unwrap();
        let new = build("global $x align 1 x00\nfunc @a() {\nb0:\n ret\n}\n", 500);
        assert_eq!(main_key(&new).key, main_key(&old).key);
        let decoded = decode_code(&encoded, &main_key(&new)).unwrap();
        assert_eq!(format!("{decoded:?}"), format!("{:?}", code(&new, 500)));
        let mut foreign = code(&old, 10);
        foreign.traps[0].2 = Span::new(1, 2);
        assert!(encode_code(&foreign, &main_key(&old)).is_none());
    }
}
