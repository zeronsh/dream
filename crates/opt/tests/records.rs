use dream_interp::{Machine, Outcome, Val, narrow::narrowed, rng::Rng};
use dream_ir::{Module, parse::parse_module, verify};
use dream_opt::{Opts, fields::JOIN_FIELDS, optimize, optimize_with};
use std::fmt::Write;

const RECORDS: usize = 3;
const PAGE: usize = 4096;

#[derive(Clone, Copy)]
struct Field {
    ty: &'static str,
    at: usize,
    tag: Option<usize>,
}

fn bytes(ty: &str) -> usize {
    match ty {
        "i8" => 1,
        "i16" => 2,
        "i32" | "f32" => 4,
        _ => 8,
    }
}

fn layout(r: &mut Rng) -> (Vec<Field>, usize) {
    let mut fields: Vec<Field> = vec![];
    let mut at = 0usize;
    while fields.len() < 2 + r.below(9) {
        let ty = ["i8", "i16", "i32", "i32", "i64", "f32", "f32", "f64"][r.below(8)];
        let size = bytes(ty);
        at = at.next_multiple_of(size);
        if r.below(5) == 0 {
            fields.push(Field { ty, at: at + size, tag: Some(at) });
            at += 2 * size;
            continue;
        }
        for _ in 0..1 + r.below(if ty.starts_with('f') { 7 } else { 3 }) {
            fields.push(Field { ty, at, tag: None });
            at += size;
        }
    }
    if r.below(3) == 0 {
        at = at.next_multiple_of(4);
        fields.push(Field { ty: "i32", at: at + 4, tag: Some(at) });
        at += 8;
    }
    (fields, at.next_multiple_of(8) + r.below(2) * 8)
}

struct Text {
    text: String,
    next: usize,
    written: Option<usize>,
}
impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn maybe_write(&mut self, r: &mut Rng) {
        if let Some(v) = self.written.filter(|_| r.below(4) == 0) {
            writeln!(self.text, " store v{v}, v3 + 0 align 8").unwrap();
        }
    }
    fn test(&mut self, r: &mut Rng, ty: &str, at: usize, sides: [usize; 2], same: &str, other: &str) {
        let sides = if r.below(5) == 0 { [sides[1], sides[0]] } else { sides };
        let [x, y] = sides.map(|p| self.put(format!("load.{ty} v{p} + {at} align {}", bytes(ty))));
        self.maybe_write(r);
        let float = ty.starts_with('f');
        let turned = r.below(5) == 0;
        let cc = [["cmp.eq", "cmp.ne"], ["fcmp.oeq", "fcmp.une"]][float as usize][turned as usize];
        let c = self.put(format!("{cc} v{x}, v{y}"));
        let (yes, no) = if turned { (other, same) } else { (same, other) };
        writeln!(self.text, " br v{c}, {yes}, {no}").unwrap();
    }
}

struct Compared {
    text: String,
    is_whole: bool,
    first: Field,
}

fn compared(r: &mut Rng, fields: &[Field], size: usize) -> Compared {
    let mut order: Vec<Field> = fields.to_vec();
    if r.below(2) == 0 {
        for k in (1..order.len()).rev() {
            order.swap(k, r.below(k + 1));
        }
    }
    let mut t = Text { text: "func @f(v0: ptr readonly nonnull, v1: ptr nonnull, v2: i64, v3: ptr nonnull) -> i64 noinline export {\nb0:\n".into(), next: 4, written: None };
    let (zero, one) = (t.put("iconst.i64 0".into()), t.put("iconst.i64 1".into()));
    let i = t.next;
    t.next += 1;
    writeln!(t.text, " jump b1(v{zero})\nb1(v{i}: i64):").unwrap();
    let c = t.put(format!("cmp.ult v{i}, v2"));
    writeln!(t.text, " br v{c}, b2, b900\nb2:").unwrap();
    let sides = [0, 1].map(|k| t.put(format!("addr v{k} + v{i} * {size} + 0")));
    let is_whole = r.below(4) > 0;
    t.written = Some(zero).filter(|_| r.below(4) == 0);
    if is_whole {
        for p in sides {
            writeln!(t.text, " valid v{p}, v{one} * {size}").unwrap();
        }
    }
    let mut b = 2;
    for f in &order {
        t.maybe_write(r);
        let other = if r.below(30) == 0 { "b902" } else { "b901" };
        if let Some(tag) = f.tag {
            let same = format!("b{}", b + 1);
            t.test(r, "i8", tag, sides, &same, other);
            writeln!(t.text, "{same}:").unwrap();
            let x = t.put(format!("load.i8 v{} + {tag} align 1", sides[r.below(2)]));
            let some = t.put("iconst.i8 1".into());
            let turned = r.below(3) == 0;
            let c = t.put(format!("cmp.{} v{x}, v{some}", if turned { "ne" } else { "eq" }));
            let (arm, past) = (b + 2, b + 3);
            if turned { writeln!(t.text, " br v{c}, b{past}, b{arm}\nb{arm}:") } else { writeln!(t.text, " br v{c}, b{arm}, b{past}\nb{arm}:") }.unwrap();
            t.test(r, f.ty, f.at, sides, &format!("b{past}"), other);
            b += 3;
        } else {
            t.test(r, f.ty, f.at, sides, &format!("b{}", b + 1), other);
            b += 1;
        }
        writeln!(t.text, "b{b}:").unwrap();
    }
    let next = t.put(format!("add v{i}, v{one}"));
    let two = t.next;
    let text = t.text + &format!(" jump b1(v{next})\nb900:\n ret v{one}\nb901:\n ret v{zero}\nb902:\n v{two} = iconst.i64 2\n ret v{two}\n}}\n");
    Compared { text, is_whole, first: order[0] }
}

fn written_field_by_field(fields: &[Field], size: usize) -> String {
    let mut t = Text { text: String::new(), next: 4, written: None };
    let all = RECORDS * size;
    writeln!(t.text, "func @start(v0: ptr readonly nonnull, v1: ptr readonly nonnull, v2: i64, v3: ptr nonnull) -> i64 export {{\n slot s0 {all} align 8\n slot s1 {all} align 8\nb0:").unwrap();
    let to = [0, 1].map(|k| t.put(format!("slotaddr s{k}+0")));
    let some = t.put("iconst.i8 1".into());
    let mut b = 0;
    for (from, to) in to.into_iter().enumerate() {
        for base in (0..RECORDS).map(|k| k * size) {
            for f in fields {
                if let Some(tag) = f.tag {
                    let x = t.put(format!("load.i8 v{from} + {} align 1", base + tag));
                    let c = t.put(format!("cmp.eq v{x}, v{some}"));
                    writeln!(t.text, " store v{x}, v{to} + {} align 1\n br v{c}, b{}, b{}\nb{}:", base + tag, b + 1, b + 2, b + 1).unwrap();
                }
                let x = t.put(format!("load.{} v{from} + {} align 1", f.ty, base + f.at));
                writeln!(t.text, " store v{x}, v{to} + {} align {}", base + f.at, bytes(f.ty)).unwrap();
                if f.tag.is_some() {
                    b += 2;
                    writeln!(t.text, " jump b{b}\nb{b}:").unwrap();
                }
            }
        }
    }
    let v = t.put(format!("call @f(v{}, v{}, v2, v3)", to[0], to[1]));
    t.text + &format!(" ret v{v}\n}}\n")
}

fn value(r: &mut Rng, ty: &str) -> Vec<u8> {
    let float = [0.0, -0.0, 1.5, f64::NAN, f64::INFINITY, 0.0][r.below(6)];
    match ty {
        "f32" => (float as f32).to_le_bytes().to_vec(),
        "f64" => float.to_le_bytes().to_vec(),
        _ => (r.below(3) as u64).wrapping_mul(0x0101_0100_8000_0001).to_le_bytes()[..bytes(ty)].to_vec(),
    }
}

fn contents(r: &mut Rng, fields: &[Field], size: usize) -> [Vec<u8>; 2] {
    let mut both = [0, 1].map(|_| (0..RECORDS * size).map(|_| r.next() as u8).collect::<Vec<u8>>());
    let often = [8, 40, 400][r.below(3)];
    let mut put = |r: &mut Rng, at: usize, ty: &str, tag: bool| {
        let one = |r: &mut Rng| if tag { vec![r.below(2) as u8] } else { value(r, ty) };
        let mut a = one(r);
        if often == 400 && ty.starts_with('f') && !tag {
            a = vec![0; bytes(ty)];
        }
        let mut b = if r.below(often) == 0 { one(r) } else { a.clone() };
        if often == 400 && ty.starts_with('f') && !tag && r.below(3) == 0 {
            b[bytes(ty) - 1] ^= 0x80;
        }
        both[0][at..at + a.len()].copy_from_slice(&a);
        both[1][at..at + b.len()].copy_from_slice(&b);
    };
    for base in (0..RECORDS).map(|k| k * size) {
        for f in fields {
            if let Some(tag) = f.tag {
                put(r, base + tag, "i8", true);
            }
            if f.tag.is_none() || r.below(2) == 0 {
                put(r, base + f.at, f.ty, false);
            }
        }
    }
    both
}

fn equal_when_every_field_is(is_narrow: bool) {
    let setting = |name: &str, default: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 2000));
    let cpu = if is_narrow { dream_cpu::CpuName::WASM.get() } else { Opts::default().cpu };
    let opts = Opts { verify: true, cpu, ..Opts::default() };
    let (mut joined, mut lanes, mut hidden, mut equal, mut unequal, mut cut, mut hits) = (0, 0, 0, 0, 0, 0, 0);
    for seed in first..first + count {
        let mut r = Rng::new(seed);
        let (fields, size) = layout(&mut r);
        let Compared { text, is_whole, first } = compared(&mut r, &fields, size);
        let text = text + &written_field_by_field(&fields, size);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let m = if is_narrow { narrowed(m) } else { m };
        let (mut one, mut all) = (m.clone(), m.clone());
        optimize_with(&mut one, &opts, &[JOIN_FIELDS]);
        optimize(&mut all, &opts);
        let shown = one.to_string();
        joined += (shown != m.to_string()) as u64;
        lanes += shown.contains("movemask") as u64;
        hidden += shown.contains(" ahead") as u64;
        for turn in 0..12 {
            let data = contents(&mut r, &fields, size);
            let entry = m.find(["f", "start"][turn % 2]).unwrap();
            let turns = r.below(RECORDS + 1);
            let end = Some(turns).filter(|t| !is_whole && turn % 2 == 0 && *t > 0).and_then(|t| {
                let last = data.each_ref().map(|d| &d[(t - 1) * size..t * size]);
                let is_none = |tag: usize| last.iter().all(|d| d[tag] == 0);
                let behind_none = fields.last().and_then(|f| f.tag).filter(|t| is_none(*t)).map(|t| t + 1);
                let len = if first.tag.is_some() { 1 } else { bytes(first.ty) };
                let at = first.tag.unwrap_or(first.at);
                let [x, y] = last.map(|d| &d[at..at + len]);
                let differ = match (first.tag, first.ty) {
                    (None, "f32") => f32::from_le_bytes(x.try_into().unwrap()) != f32::from_le_bytes(y.try_into().unwrap()),
                    (None, "f64") => f64::from_le_bytes(x.try_into().unwrap()) != f64::from_le_bytes(y.try_into().unwrap()),
                    _ => x != y,
                };
                let behind_first = Some(at + len).filter(|_| differ);
                behind_first.or(behind_none).map(|n| (t - 1) * size + n)
            });
            cut += end.is_some() as u64;
            let hit = Some(if r.below(2) == 0 { 8 * r.below(turns.max(1) * size / 8) } else { r.below(turns.max(1)) * size + first.at / 8 * 8 }).filter(|_| turn % 4 == 0 && turns > 0 && end.is_none());
            hits += (hit.is_some() && text.contains(" store v4, v3")) as u64;
            let run = |m: &Module| {
                let mut k = Machine::new(m);
                let p = [0, 1].map(|b| {
                    let len = end.unwrap_or(if turn % 2 == 0 { turns * size } else { RECORDS * size });
                    let before = if end.is_some() { 0 } else { PAGE - len };
                    let mut p = k.buffer(&[&vec![0; before][..], &data[b][..len]].concat(), PAGE as u32).unwrap();
                    p.w[0] += before as u64;
                    p
                });
                let mut other = k.buffer(&[1; 8], 8).unwrap();
                if let Some(at) = hit {
                    other = p[1];
                    other.w[0] += at as u64;
                }
                match k.call(entry, &[p[0], p[1], Val::i64(turns as i64), other]) {
                    Outcome::Returned(v) => (v[0].w[0], k.read(other, 8).unwrap().0),
                    o => panic!("seed {seed}, turn {turn}: {o:?}\n{text}\n{m}"),
                }
            };
            let before = run(&m);
            for after in [&one, &all] {
                assert!(before == run(after), "seed {seed}, turn {turn}\n{text}\n{after}");
            }
            if turns > 0 {
                equal += (before.0 == 1) as u64;
                unequal += (before.0 != 1) as u64;
            }
        }
    }
    println!("{joined} of {count} programs compare in wide pieces, {lanes} floats in lanes, {hidden} a value behind a tag without a branch; {equal} runs were equal, {unequal} were not, {cut} had less memory than the record, {hits} wrote into one");
    if count >= 500 {
        assert!(joined * 2 > count && lanes * 10 > count && hidden * 5 > count, "{joined} joined, {lanes} in lanes, {hidden} behind a tag, of {count}");
        assert!(equal > count && unequal > count && cut * 20 > count && hits * 20 > count, "{equal} runs were equal, {unequal} were not, {cut} had less memory than the record, {hits} wrote into one");
    }
}

#[test]
fn records_compared_in_wide_pieces_are_equal_when_every_field_is() {
    equal_when_every_field_is(false);
}

#[test]
fn records_behind_short_pointers_are_equal_when_every_field_is() {
    equal_when_every_field_is(true);
}
