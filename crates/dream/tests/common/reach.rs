use std::collections::{BTreeMap, BTreeSet, HashMap};

const LOADS_WORD_16: u32 = 0xf940_4000;
const COPIES: u32 = 0xaa00_03e0;
const STORES_WORD: u32 = 0xf900_0000;
const LOADS_WORD: u32 = 0xf940_0000;
const STORES_ANY: u32 = 0x3900_0000;
const STORES_PAIR: u32 = 0xa900_0000;
const LOADS_PAIR: u32 = 0xa940_0000;
const STORES_ANY_PAIR: u32 = 0xa800_0000;
const STORES_VECTORS: u32 = 0x2c00_0000;
const THREAD: u32 = 27;
const STACK: u32 = 31;
const FUNCTION: u8 = 2;
const SYMBOLS: u64 = 2;
const RUNS: u64 = 4;
const BEFORE_A_SWITCH: u64 = 12;

struct Image<'a> {
    bytes: &'a [u8],
    code: Vec<(u64, u64, usize)>,
    functions: BTreeMap<u64, (u64, String)>,
}

fn word(bytes: &[u8], at: usize, n: usize) -> u64 {
    bytes[at..at + n].iter().rev().fold(0, |v, b| v << 8 | *b as u64)
}

fn signed(value: u32, bits: u32) -> i64 {
    ((value << (32 - bits)) as i32 >> (32 - bits)) as i64
}

fn image(bytes: &[u8]) -> Image<'_> {
    let (table, size, count) = (word(bytes, 40, 8) as usize, word(bytes, 58, 2) as usize, word(bytes, 60, 2) as usize);
    let section = |k: usize| {
        let at = table + k * size;
        (word(bytes, at + 4, 4), word(bytes, at + 8, 8), word(bytes, at + 16, 8), word(bytes, at + 24, 8) as usize, word(bytes, at + 32, 8) as usize, word(bytes, at + 40, 4) as usize)
    };
    let mut found = Image { bytes, code: vec![], functions: BTreeMap::new() };
    for (kind, flags, address, offset, length, link) in (0..count).map(section) {
        if flags & RUNS != 0 {
            found.code.push((address, address + length as u64, offset));
        }
        if kind != SYMBOLS {
            continue;
        }
        let names = section(link).3;
        for at in (offset..offset + length).step_by(24).filter(|at| bytes[at + 4] & 15 == FUNCTION) {
            let name = bytes[names + word(bytes, at, 4) as usize..].split(|b| *b == 0).next().unwrap();
            let start = word(bytes, at + 8, 8);
            found.functions.insert(start, (start + word(bytes, at + 16, 8), String::from_utf8_lossy(name).into_owned()));
        }
    }
    found
}

impl Image<'_> {
    fn at(&self, address: u64) -> Option<u32> {
        let (from, _, offset) = self.code.iter().find(|c| (c.0..c.1).contains(&address))?;
        Some(word(self.bytes, offset + (address - from) as usize, 4) as u32)
    }
    fn cases_of_a_switch(&self, at: u64, start: u64, end: u64) -> Vec<u64> {
        let near = (1..=BEFORE_A_SWITCH).map(|k| at - 4 * k).take_while(|a| *a >= start);
        let table = { near }.find_map(|a| self.at(a).filter(|w| w & 0x9f00_0000 == 0x1000_0000).map(|w| a.wrapping_add_signed(signed((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21))));
        let Some(table) = table else { return vec![] };
        let entries = (table..).step_by(4).map_while(|a| self.at(a).map(|w| table.wrapping_add_signed(w as i32 as i64)));
        entries.take_while(|to| (start..end).contains(to) && to % 4 == 0).collect()
    }
}

fn copies_of_the_thread(image: &Image, start: u64, end: u64) -> u32 {
    let code: Vec<u32> = (start..end).step_by(4).filter_map(|a| image.at(a)).collect();
    let copies: Vec<(u32, u32)> = code.iter().filter(|w| **w & 0xffe0_ffe0 == COPIES).map(|w| (w >> 16 & 31, w & 31)).collect();
    let words = |what: u32| code.iter().filter(move |w| **w & 0xffc0_03e0 == what | STACK << 5).map(|w| (w >> 10 & 0xfff, w & 31));
    let pairs = |what: u32| code.iter().filter(move |w| **w & 0xffe0_03e0 == what | STACK << 5).flat_map(|w| [(w >> 15 & 0x3f, w & 31), ((w >> 15 & 0x3f) + 1, w >> 10 & 31)]);
    let kept: Vec<(u32, u32)> = words(STORES_WORD).chain(pairs(STORES_PAIR)).collect();
    let read: Vec<(u32, u32)> = words(LOADS_WORD).chain(pairs(LOADS_PAIR)).collect();
    let while_it_moves = code.iter().filter(|w| **w & 0xfe40_03e0 == STORES_ANY_PAIR | STACK << 5 && **w & 0xffe0_0000 != STORES_PAIR).flat_map(|w| [w >> 15 & 0x7f, (w >> 15 & 0x7f) + 1]);
    let vectors = code.iter().filter(|w| **w & 0x3e40_03e0 == STORES_VECTORS | STACK << 5).flat_map(|w| {
        let from = (w >> 15 & 0x7f) << (w >> 30);
        from / 2..(from + (2 << (w >> 30))).div_ceil(2)
    });
    let of_other_sizes = code.iter().filter(|w| **w & 0x3b40_03e0 == STORES_ANY | STACK << 5 && **w & 0xffc0_0000 != STORES_WORD).flat_map(|w| {
        let size = if w >> 26 & 1 == 1 && w >> 23 & 1 == 1 { 4 } else { w >> 30 };
        let from = (w >> 10 & 0xfff) << size;
        [from / 8, (from + (1 << size) - 1) / 8]
    });
    let others: BTreeSet<u32> = while_it_moves.chain(vectors).chain(of_other_sizes).collect();
    let mut held = 1 << THREAD;
    loop {
        let holds = |r: u32| held >> r & 1 == 1;
        let lies_at = |place: u32| !others.contains(&place) && kept.iter().any(|k| k.0 == place) && kept.iter().all(|k| k.0 != place || holds(k.1));
        let from_registers = copies.iter().filter(|(from, _)| holds(*from)).map(|(_, to)| *to);
        let more = from_registers.chain(read.iter().filter(|(place, _)| lies_at(*place)).map(|(_, to)| *to)).fold(held, |held, to| held | 1 << to);
        if more == held {
            return held;
        }
        held = more;
    }
}

fn asks(w: u32, thread: u32) -> bool {
    w & 0xffff_fc00 == LOADS_WORD_16 && thread >> (w >> 5 & 31) & 1 == 1
}

pub fn asks_the_processor(bytes: &[u8]) -> bool {
    let image = image(bytes);
    image.functions.iter().any(|(start, (end, _))| {
        let thread = copies_of_the_thread(&image, *start, *end);
        (*start..*end).step_by(4).filter_map(|a| image.at(a)).any(|w| asks(w, thread))
    })
}

struct Walked {
    unasked: Option<(u64, &'static str)>,
    calls_unasked: Vec<u64>,
    calls: Vec<u64>,
}

fn walk(image: &Image, start: u64, end: u64, optional: &dyn Fn(u32) -> Option<&'static str>) -> Walked {
    let mut walked = Walked { unasked: None, calls_unasked: vec![], calls: vec![] };
    let thread = copies_of_the_thread(image, start, end);
    let (mut seen, mut pending) = (BTreeSet::new(), vec![(start, false)]);
    while let Some((mut at, mut asked)) = pending.pop() {
        while seen.insert((at, asked)) && (start..end).contains(&at) {
            let Some(w) = image.at(at) else { break };
            asked |= asks(w, thread);
            if let (false, None, Some(what)) = (asked, walked.unasked, optional(w)) {
                walked.unasked = Some((at, what));
            }
            let far = at.wrapping_add_signed(signed(w & 0x3ff_ffff, 26) * 4);
            let near = at.wrapping_add_signed(signed(w >> 5 & 0x7ffff, 19) * 4);
            if w >> 26 == 0b100101 || w >> 26 == 0b000101 && !(start..end).contains(&far) {
                walked.calls.push(far);
                if !asked {
                    walked.calls_unasked.push(far);
                }
                if w >> 26 == 0b000101 {
                    break;
                }
            } else if w >> 26 == 0b000101 {
                pending.push((far, asked));
                break;
            } else if w & 0xff00_0010 == 0x5400_0000 || w & 0x7e00_0000 == 0x3400_0000 {
                pending.push((near, asked));
            } else if w & 0x7e00_0000 == 0x3600_0000 {
                pending.push((at.wrapping_add_signed(signed(w >> 5 & 0x3fff, 14) * 4), asked));
            } else if w & 0xffff_fc1f == 0xd61f_0000 {
                pending.extend(image.cases_of_a_switch(at, start, end).into_iter().map(|to| (to, asked)));
                break;
            } else if w & 0xffff_fc1f == 0xd65f_0000 || w & 0xffe0_001f == 0xd420_0000 || w == 0 {
                break;
            }
            at += 4;
        }
    }
    walked
}

pub fn unasked(bytes: &[u8], optional: &dyn Fn(u32) -> Option<&'static str>) -> Vec<String> {
    let image = image(bytes);
    let walked: BTreeMap<u64, Walked> = image.functions.iter().map(|(start, (end, _))| (*start, walk(&image, *start, *end, optional))).collect();
    let called: BTreeSet<u64> = walked.values().flat_map(|w| &w.calls).copied().collect();
    let mut needs: HashMap<u64, String> = HashMap::new();
    for (f, w) in &walked {
        if let Some((at, what)) = w.unasked {
            needs.insert(*f, format!("{what} at {at:#x} in `{}`", image.functions[f].1));
        }
    }
    loop {
        let more: Vec<(u64, String)> = walked.iter().filter(|(f, _)| !needs.contains_key(f)).filter_map(|(f, w)| w.calls_unasked.iter().find_map(|g| needs.get(g)).map(|why| (*f, format!("{why}, called by `{}`", image.functions[f].1)))).collect();
        if more.is_empty() {
            break;
        }
        needs.extend(more);
    }
    let mut found: Vec<String> = needs.into_iter().filter(|(f, _)| !called.contains(f)).map(|(_, why)| format!("nobody asks the processor before {why}")).collect();
    found.sort();
    found
}
