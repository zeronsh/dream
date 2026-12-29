use crate::{Kind, key};
use dream_base::compact::{Careful, Compact, Writer};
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
        let FuncAttrs { inline, insists: _, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near: _, is_told_apart: _, grows: _, align_log2, block: _, laws: _ } = f.attrs;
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

fn put_relocs(w: &mut Writer, relocs: &[Reloc], symbols: &FxHashMap<Sym, u32>) -> Option<()> {
    w.len(relocs.len());
    let mut at = 0;
    for r in relocs {
        let (target, value) = match r.target {
            RelocTarget::Sym(s) => (0, *symbols.get(&s)?),
            RelocTarget::Rodata(o) => (1, o),
            RelocTarget::Code(o) => (2, o),
            RelocTarget::ThreadSlot => (3, 0),
            RelocTarget::TrapOfLibrary => (3, 1),
        };
        w.after(&mut at, r.offset);
        w.small((r.kind as u32) << 2 | target);
        w.small(value);
        r.addend.put(w);
    }
    Some(())
}

pub fn encode_code(code: &Code, key: &FunctionKey) -> Option<Vec<u8>> {
    let Code { bytes, rodata, rodata_align, rodata_relocs, align_log2, relocs, traps, lines, frame_size, prologue, unwind, unframed, heights, whole, callees, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, knows_slots, slots, endings } = code;
    let spans = &key.spans.index;
    let symbols = &key.symbols.index;
    let mut w = Writer { out: Vec::with_capacity(bytes.len() + rodata.len() + relocs.len() * 6 + traps.len() * 4 + lines.len() * 3 + 64), ..Writer::default() };
    w.bytes(bytes);
    w.bytes(rodata);
    for v in [*rodata_align, *align_log2 as u32, *frame_size, *prologue, *has_indirect_calls as u32 | (*asks_system as u32) << 1 | (*makes_no_texts as u32) << 2 | (*looks_outside as u32) << 3 | (*knows_slots as u32) << 4, *unwind] {
        w.small(v);
    }
    w.large(*clobbers);
    put_relocs(&mut w, relocs, symbols)?;
    put_relocs(&mut w, rodata_relocs, symbols)?;
    w.len(traps.len());
    let (mut at, mut place) = (0, 0);
    for (offset, reason, span) in traps {
        w.after(&mut at, *offset);
        w.small(*reason as u32);
        w.after(&mut place, *spans.get(span)?);
    }
    w.len(lines.len());
    (at, place) = (0, 0);
    for (offset, span) in lines {
        w.after(&mut at, *offset);
        w.after(&mut place, *spans.get(span)?);
    }
    for ranges in [unframed, whole] {
        w.len(ranges.len());
        at = 0;
        for (start, end) in ranges {
            w.after(&mut at, *start);
            w.after(&mut at, *end);
        }
    }
    w.len(heights.len());
    at = 0;
    for (offset, height) in heights {
        w.after(&mut at, *offset);
        w.small(height.0);
    }
    w.len(callees.len());
    for f in callees {
        w.small(*symbols.get(&Sym::Func(*f))?);
    }
    w.len(slots.len());
    for (at, size) in slots.iter().map(|s| s.unwrap_or((0, u32::MAX))) {
        w.small(size.wrapping_add(1));
        w.small(at.wrapping_neg() as u32);
    }
    w.small(endings.is_some() as u32);
    if let Some(Endings { jumps, ends }) = endings.as_deref() {
        w.len(jumps.len());
        at = 0;
        for j in jumps {
            w.after(&mut at, j.field);
            w.small(j.target << 1 | j.is_wide as u32);
        }
        w.len(ends.len());
        at = 0;
        for e in ends {
            w.after(&mut at, e.at);
            w.bytes(&e.steps);
        }
    }
    Some(w.out)
}

fn endings(r: &mut Careful) -> Option<Endings> {
    let mut at = 0;
    let jumps = r.list(|r| {
        let (field, target) = (r.after(&mut at)?, r.small()?);
        Some(Jump { field, target: target >> 1, is_wide: target & 1 != 0 })
    })?;
    at = 0;
    let ends = r.list(|r| Some(End { at: r.after(&mut at)?, steps: r.bytes()?.to_vec() }))?;
    Some(Endings { jumps, ends })
}

fn relocs(r: &mut Careful, symbols: &[Sym]) -> Option<Vec<Reloc>> {
    let mut at = 0;
    r.list(|r| {
        let (offset, tag, value) = (r.after(&mut at)?, r.small()?, r.small()?);
        let kind = *RelocKind::ALL.get((tag >> 2) as usize)?;
        let target = match tag & 3 {
            0 => RelocTarget::Sym(*symbols.get(value as usize)?),
            1 => RelocTarget::Rodata(value),
            2 => RelocTarget::Code(value),
            _ if value == 0 => RelocTarget::ThreadSlot,
            _ => RelocTarget::TrapOfLibrary,
        };
        Some(Reloc { offset, kind, target, addend: r.wide()? })
    })
}

pub fn decode_code(data: &[u8], key: &FunctionKey) -> Option<Code> {
    let (spans, symbols) = (&key.spans.items, &key.symbols.items);
    let mut r = Careful(data);
    let (bytes, rodata) = (r.bytes()?.to_vec(), r.bytes()?.to_vec());
    let (rodata_align, align_log2, frame_size, prologue, calls, unwind) = (r.small()?, r.small()? as u8, r.small()?, r.small()?, r.small()?, r.small()?);
    let (has_indirect_calls, asks_system, makes_no_texts, looks_outside) = (calls & 1 != 0, calls & 2 != 0, calls & 4 != 0, calls & 8 != 0);
    let knows_slots = calls & 16 != 0;
    let clobbers = r.large()?;
    let relocs_of_code = relocs(&mut r, symbols)?;
    let rodata_relocs = relocs(&mut r, symbols)?;
    let (mut at, mut place) = (0, 0);
    let traps = r.list(|r| Some((r.after(&mut at)?, *TrapCode::ALL.get(r.small()? as usize)?, *spans.get(r.after(&mut place)? as usize)?)))?;
    (at, place) = (0, 0);
    let lines = r.list(|r| Some((r.after(&mut at)?, *spans.get(r.after(&mut place)? as usize)?)))?;
    let mut ranges = || {
        let mut at = 0;
        r.list(|r| Some((r.after(&mut at)?, r.after(&mut at)?)))
    };
    let (unframed, whole) = (ranges()?, ranges()?);
    at = 0;
    let heights = r.list(|r| Some((r.after(&mut at)?, Height(r.small()?))))?;
    let callees = r.list(|r| match symbols.get(r.small()? as usize)? {
        Sym::Func(f) => Some(*f),
        Sym::Global(_) => None,
    })?;
    let slots = r.list(|r| Some((r.small()?.checked_sub(1), (r.small()? as i32).wrapping_neg())).map(|(size, at)| size.map(|size| (at, size))))?;
    let endings = if r.small()? == 0 { None } else { Some(Box::new(endings(&mut r)?)) };
    Some(Code { bytes, rodata, rodata_align, rodata_relocs, align_log2, relocs: relocs_of_code, traps, lines, frame_size, prologue, unwind, unframed, heights, whole, callees, has_indirect_calls, asks_system, looks_outside, makes_no_texts, clobbers, knows_slots, slots, endings })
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
            knows_slots: true,
            slots: vec![Some((-40, 16)), None, Some((8, 0))],
        };
        let old = build("", 10);
        let encoded = encode_code(&code(&old, 10), &main_key(&old)).unwrap();
        let new = build("global $x align 1 x00\nfunc @a() {\nb0:\n ret\n}\n", 500);
        assert_eq!(main_key(&new).key, main_key(&old).key);
        let decoded = decode_code(&encoded, &main_key(&new)).unwrap();
        assert_eq!(format!("{decoded:?}"), format!("{:?}", code(&new, 500)));
        assert!((0..encoded.len()).all(|len| decode_code(&encoded[..len], &main_key(&new)).is_none()));
        let mut foreign = code(&old, 10);
        foreign.traps[0].2 = Span::new(1, 2);
        assert!(encode_code(&foreign, &main_key(&old)).is_none());
    }
}
