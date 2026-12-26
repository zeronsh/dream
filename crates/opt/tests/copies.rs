use dream_interp::{Host, HostMem, Limits, Machine, Outcome, Res, Val, narrow::narrowed, rng::Rng};
use dream_ir::{FuncId, Function, Inst, Module, Slot, parse::parse_module, verify};
use dream_opt::{Opts, optimize, optimize_with, pass_named};
use std::fmt::Write;

const SOURCE: usize = 96;
const PAGE: usize = 4096;
const SEEN: usize = 48;
const TURNS: usize = 3;
const HIDDEN: usize = 7;
const SLOTS: usize = 5;

const HELPERS: &str = "declare @release(ptr)
func @look(v0: ptr readonly nonnull) -> i64 noinline {
b0:
 v1 = load.i64 v0 + 0 align 1
 v2 = load.i64 v0 + 24 align 1
 v3 = xor v1, v2
 ret v3
}
func @write_to(v0: ptr, v1: i64, v2: i64) noinline {
b0:
 v3 = addr v0 + v2 * 1 + 0
 store v1, v3 + 0 align 1
 ret
}
func @write_hidden(v0: ptr, v1: i64, v2: i64) noinline {
b0:
 v3 = load.ptr v0 + 0 align 8
 v4 = addr v3 + v2 * 1 + 0
 store v1, v4 + 0 align 1
 ret
}
func @give_back(v0: ptr) noinline {
b0:
 v1 = load.ptr v0 + 0 align 8
 call @release(v1)
 ret
}
func @start(v0: ptr, v1: ptr, v2: i64, v3: ptr, v4: ptr, v5: ptr, v6: ptr) export {
b0:
 store v5, v4 + 0 align 8
 store v6, v4 + 8 align 8
 call @f(v0, v1, v2, v3, v4)
 ret
}
";

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Danger {
    OtherPointer,
    CallThatWrites,
    HiddenWrite,
    Release,
    EndOfPage,
    SourceInSlot,
    OneWayOnly,
}
use Danger::*;
const DANGERS: [Danger; 7] = [OtherPointer, CallThatWrites, HiddenWrite, Release, EndOfPage, SourceInSlot, OneWayOnly];

struct Releases;
impl Host for Releases {
    fn call(&mut self, mem: &mut dyn HostMem, _: FuncId, name: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        assert_eq!(name, "release");
        mem.free(args[0].w[0])?;
        Ok(Ok(vec![]))
    }
}

struct Text {
    text: String,
    next: usize,
    slots: Vec<usize>,
    written: [bool; 2],
    same: bool,
    seen: usize,
    turn: Option<usize>,
    released: bool,
    ways: usize,
    start: String,
    met: [bool; DANGERS.len()],
}

impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn say(&mut self, op: String) {
        writeln!(self.text, " {op}").unwrap();
    }
    fn number(&mut self, n: usize) -> usize {
        self.put(format!("iconst.i64 {n}"))
    }
    fn moved(&mut self, base: usize, off: usize) -> usize {
        self.put(format!("addr v{base} + {off}"))
    }
    fn slot(&mut self, of: usize, off: usize) -> usize {
        self.put(format!("slotaddr s{of}+{off}"))
    }
    fn index(&mut self, r: &mut Rng, most: usize) -> usize {
        let by = self.number(r.below(12));
        let shifted = self.put(format!("lshr v2, v{by}"));
        let mask = self.number(most);
        self.put(format!("and v{shifted}, v{mask}"))
    }
    fn show(&mut self, v: usize) {
        if self.seen < SEEN {
            let at = match self.turn {
                Some(t) => self.put(format!("addr v3 + v{t} * {} + {}", SEEN * 8, self.seen * 8)),
                None => self.moved(3, (TURNS * SEEN + self.seen) * 8),
            };
            self.say(format!("store v{v}, v{at} + 0 align 8"));
            self.seen += 1;
        }
    }
    fn source(&self, r: &mut Rng) -> usize {
        if !self.released && r.below(3) == 0 { HIDDEN } else { r.below(2) }
    }
    fn part(&self, r: &mut Rng, of: usize) -> (usize, usize) {
        let size = self.slots[of];
        match r.below(6) {
            0 | 1 => (0, size),
            2 => (0, size / 16 * 8),
            3 => (size / 16 * 8, size - size / 16 * 8),
            4 => {
                let len = 8 * (1 + r.below(size / 8));
                (8 * r.below((size - len) / 8 + 1), len)
            }
            _ => {
                let len = 1 + r.below(size);
                (r.below(size - len + 1), len)
            }
        }
    }
    fn copy(&mut self, of: usize, lo: usize, from: usize, len: usize) {
        let d = self.slot(of, lo);
        let n = self.number(len);
        let how = if self.next % 5 < 2 { "memmove" } else { "memcopy" };
        self.say(format!("{how} v{d}, v{from}, v{n} align 1"));
    }
    fn chosen(&mut self, r: &mut Rng) -> usize {
        let bit = self.number(r.below(20));
        let by = self.turn.filter(|_| r.below(3) > 0).map_or(bit, |t| self.put(format!("add v{bit}, v{t}")));
        let shifted = self.put(format!("lshr v2, v{by}"));
        let one = self.number(1);
        let low = self.put(format!("and v{shifted}, v{one}"));
        self.put(format!("cmp.eq v{low}, v{one}"))
    }
    fn one_way_only(&mut self, r: &mut Rng) {
        let (size, k) = (8 * (4 + r.below(9)), self.ways);
        self.ways += 2;
        let from = self.filled_slot(r);
        let (of, told) = (self.slots.len(), self.slots.len() + 1);
        self.slots.extend([size, 8]);
        let hit = |t: &mut Text, r: &mut Rng| {
            let s = t.slot(from, 0);
            t.say(format!("store v2, v{s} + {} align 1", r.below(size - 7)));
        };
        let body = std::mem::take(&mut self.text);
        let zero = self.number(0);
        let flag = self.slot(told, 0);
        self.say(format!("store v{zero}, v{flag} + 0 align 8"));
        let start = std::mem::replace(&mut self.text, body);
        self.start += &start;
        let c = self.chosen(r);
        writeln!(self.text, " br v{c}, b{k}, b{}\nb{k}:", k + 1).unwrap();
        if r.below(2) == 0 {
            hit(self, r);
        }
        let s = self.slot(from, 0);
        self.copy(of, 0, s, size);
        let (all, flag) = (self.put("iconst.i64 -1".into()), self.slot(told, 0));
        self.say(format!("store v{all}, v{flag} + 0 align 8"));
        if r.below(5) == 0 {
            hit(self, r);
        }
        writeln!(self.text, " jump b{}\nb{}:", k + 1, k + 1).unwrap();
        if r.below(5) == 0 {
            hit(self, r);
        }
        for _ in 0..1 + r.below(3) {
            let (s, flag) = (self.slot(of, 0), self.slot(told, 0));
            let v = self.put(format!("load.i64 v{s} + {} align 1", r.below(size - 7)));
            let is = self.put(format!("load.i64 v{flag} + 0 align 8"));
            let v = self.put(format!("and v{v}, v{is}"));
            self.show(v);
        }
        self.met[OneWayOnly as usize] = true;
    }
    fn any_copy(&mut self, r: &mut Rng) {
        let of = r.below(2);
        let (lo, len) = self.part(r, of);
        let from = if r.below(4) == 0 && self.slots[1 - of] >= len {
            let off = r.below(self.slots[1 - of] - len + 1);
            self.slot(1 - of, off)
        } else {
            let from = self.source(r);
            let room = SOURCE - len;
            if r.below(3) == 0 && room >= 8 {
                let i = self.index(r, if room >= 24 { 3 } else { 1 });
                self.put(format!("addr v{from} + v{i} * 8 + 0"))
            } else {
                let off = r.below(room + 1);
                self.moved(from, off)
            }
        };
        self.copy(of, lo, from, len);
    }
    fn read(&mut self, r: &mut Rng, of: usize, lo: usize, len: usize) {
        if len >= 16 && r.below(3) == 0 {
            let most = if len >= 32 && r.below(2) == 0 { 3 } else { 1 };
            let i = self.index(r, most);
            let off = lo + r.below(len - 8 * most - 7);
            let s = self.slot(of, 0);
            let p = self.put(format!("addr v{s} + v{i} * 8 + {off}"));
            let v = self.put(format!("load.i64 v{p} + 0 align 1"));
            return self.show(v);
        }
        let bytes = 1 << r.below(len.min(8).ilog2() as usize + 1);
        let off = lo + r.below(len - bytes + 1);
        let ahead = if r.below(4) == 0 { " ahead" } else { "" };
        let s = self.slot(of, 0);
        let v = self.put(format!("load.i{} v{s} + {off} align 1{ahead}", bytes * 8));
        let v = if bytes < 8 { self.put(format!("zext.i64 v{v}")) } else { v };
        self.show(v);
    }
    fn filled_slot(&mut self, r: &mut Rng) -> usize {
        let of = self.slots.len();
        self.slots.push(SOURCE);
        self.copy(of, 0, r.below(2), SOURCE);
        of
    }
    fn danger(&mut self, r: &mut Rng, kind: Danger) {
        if kind == OneWayOnly {
            return self.one_way_only(r);
        }
        let size = 8 * (4 + r.below(9));
        let half = size / 16 * 8;
        let (lo, len) = [(0, size), (0, half), (half, size - half)][r.below(3)];
        let writable: Vec<usize> = (0..2).filter(|k| self.written[*k]).collect();
        let from = match kind {
            OtherPointer if self.same && r.below(2) == 0 => r.below(2),
            CallThatWrites if !writable.is_empty() && (self.released || r.below(3) > 0) => writable[r.below(writable.len())],
            EndOfPage => r.below(2),
            SourceInSlot => {
                let a = self.filled_slot(r);
                self.slot(a, 0)
            }
            _ if self.released => return,
            _ => HIDDEN,
        };
        let off = if kind == EndOfPage { SOURCE - len } else { r.below(SOURCE - len + 1) };
        let of = self.slots.len();
        self.slots.push(size);
        let s = self.moved(from, off);
        if r.below(4) == 0 {
            let to = self.slot(of, 0);
            self.say(format!("store v2, v{to} + {} align 1", r.below(size - 7)));
        }
        self.copy(of, lo, s, len);
        let other = (half - lo.min(half), size - len);
        if other.1 > 0 {
            let s = self.moved(r.below(2), r.below(SOURCE - other.1 + 1));
            self.copy(of, other.0, s, other.1);
        }
        if r.below(3) == 0 {
            self.read(r, of, lo, len);
        }
        let mut again = None;
        let hit = if r.below(3) > 0 { off + r.below(len - 7) } else { r.below(SOURCE - 7) };
        match kind {
            OneWayOnly => unreachable!(),
            OtherPointer => {
                let other = if from == HIDDEN { self.put("load.ptr v4 + 0 align 8".into()) } else { 1 - from };
                self.say(format!("store v2, v{other} + {hit} align 1"));
            }
            CallThatWrites | HiddenWrite => {
                let at = self.number(hit);
                let (f, p) = if kind == HiddenWrite { ("write_hidden", 4) } else { ("write_to", from) };
                self.say(format!("call @{f}(v{p}, v2, v{at})"));
            }
            SourceInSlot => {
                let later = self.filled_slot(r);
                if r.below(2) == 0 {
                    let to = self.slot(later, 0);
                    self.say(format!("store v2, v{to} + {hit} align 1"));
                }
                self.read(r, later, 0, SOURCE);
                again = Some(later).filter(|_| r.below(2) == 0);
            }
            Release => {
                self.say(if r.below(2) == 0 { "call @give_back(v4)".into() } else { format!("call @release(v{HIDDEN})") });
                self.released = true;
            }
            EndOfPage => {
                if lo + len == size {
                    let s = self.slot(of, 0);
                    let v = self.put(format!("load.i64 v{s} + {} align 1 ahead plain", size - 4));
                    let low = self.number(0xffff_ffff);
                    let v = self.put(format!("and v{v}, v{low}"));
                    self.show(v);
                }
            }
        }
        for _ in 0..1 + r.below(3) {
            self.read(r, of, lo, len);
        }
        if other.1 > 0 {
            self.read(r, of, other.0, other.1);
        }
        if let Some(later) = again {
            self.read(r, later, 0, SOURCE);
        }
        self.met[kind as usize] = true;
    }
    fn step(&mut self, r: &mut Rng) {
        let of = r.below(2);
        let size = self.slots[of];
        match r.below(23) {
            0..=4 => self.any_copy(r),
            5..=10 => self.read(r, of, 0, size),
            11 | 12 => {
                let len = 1 + r.below(size / 2);
                let a = self.slot(of, 0);
                let b = if r.below(2) == 0 { self.slot(of, size / 2) } else { self.moved(r.below(2), 0) };
                let n = self.number(len);
                let v = self.put(format!("memeq v{a}, v{b}, v{n}"));
                let v = self.put(format!("zext.i64 v{v}"));
                self.show(v);
            }
            13 => self.say(format!("store v2, v{} + {} align 1", SLOTS + of, r.below(size - 7))),
            14 => {
                let to = r.below(2);
                if self.written[to] {
                    self.say(format!("store v2, v{to} + {} align 1", r.below(SOURCE - 7)));
                }
            }
            15 => {
                let v = self.put(format!("call @look(v{})", SLOTS + of));
                self.show(v);
            }
            16 => {
                let len = 1 + r.below(size);
                let [a, b] = [0, 1].map(|_| r.below(size - len + 1)).map(|off| self.slot(of, off));
                let n = self.number(len);
                self.say(format!("memmove v{a}, v{b}, v{n} align 1"));
            }
            k => self.danger(r, [OtherPointer, CallThatWrites, HiddenWrite, EndOfPage, SourceInSlot, OneWayOnly][k - 17]),
        }
    }
}

fn function(r: &mut Rng, same: bool) -> Text {
    let slots = vec![8 * (4 + r.below(9)), 8 * (4 + r.below(5))];
    let written = [0, 1].map(|_| same || r.below(3) == 0);
    let kind = |k: usize| if written[k] { "" } else { "readonly " };
    let mut t = Text { text: String::new(), next: HIDDEN + 1, slots, written, same, seen: 0, turn: None, released: false, ways: 100, start: String::new(), met: [false; DANGERS.len()] };
    t.text += "b0:\n v5 = slotaddr s0+0\n v6 = slotaddr s1+0\n v7 = load.ptr v4 + 0 align 8\n";
    for (s, size) in t.slots.clone().into_iter().enumerate() {
        if r.below(3) == 0 {
            let (n, zero) = (t.number(size), t.put("iconst.i8 0".into()));
            t.say(format!("memset v{}, v{zero}, v{n} align 8", SLOTS + s));
        } else {
            let from = t.moved(r.below(2), r.below(SOURCE - size + 1));
            t.copy(s, 0, from, size);
        }
    }
    let ways = 1 + r.below(4);
    let zero = t.number(0);
    let one = t.number(1);
    let turns = t.number(1 + r.below(TURNS));
    let turn = t.next;
    let first = t.text.len();
    writeln!(t.text, " jump b1(v{zero})\nb1(v{turn}: i64):").unwrap();
    t.next += 1;
    t.turn = Some(turn);
    for b in 1..=ways {
        for _ in 0..1 + r.below(4) {
            t.step(r);
        }
        let bit = t.number(r.below(20));
        let up = t.put(format!("add v{bit}, v{turn}"));
        let shifted = t.put(format!("lshr v2, v{up}"));
        let low = t.put(format!("and v{shifted}, v{one}"));
        let c = t.put(format!("cmp.eq v{low}, v{one}"));
        let far = b + 1 + r.below(ways + 1 - b);
        writeln!(t.text, " br v{c}, b{far}, b{}\nb{}:", b + 1, b + 1).unwrap();
    }
    let next = t.put(format!("add v{turn}, v{one}"));
    let c = t.put(format!("cmp.ult v{next}, v{turns}"));
    writeln!(t.text, " br v{c}, b1(v{next}), b{}\nb{}:", ways + 2, ways + 2).unwrap();
    t.turn = None;
    t.seen = 0;
    for _ in 0..r.below(3) {
        t.step(r);
    }
    if r.below(2) == 0 {
        t.danger(r, Release);
    }
    for _ in 0..r.below(3) {
        t.step(r);
    }
    let mut head = format!("{HELPERS}func @f(v0: ptr {}nonnull, v1: ptr {}nonnull, v2: i64, v3: ptr noalias nonnull, v4: ptr nonnull) noinline {{\n", kind(0), kind(1));
    for (s, size) in t.slots.iter().enumerate() {
        writeln!(head, " slot s{s} {size} align 8").unwrap();
    }
    t.text.insert_str(first, &t.start);
    t.text = head + &t.text + " ret\n}\n";
    t
}

fn reads_beyond_a_shared_place(before: &Module, after: &Module) -> bool {
    let (Some(a), Some(b)) = (before.bodies.iter().flatten().last(), after.bodies.iter().flatten().last()) else { return false };
    let insts = |f: &Function| f.blocks.iter().flat_map(|b| &b.insts).map(|i| f.insts[*i].op).collect::<Vec<_>>();
    let (from, to) = (insts(a), insts(b));
    assert_eq!(from.len(), to.len());
    let place = |f: &Function, op: &Inst| match *op {
        Inst::SlotAddr(s, _) => Some(s),
        Inst::Load(_, p, _, m) if m.reads_beyond_in_page() => match f.def_inst(p) {
            Some(Inst::SlotAddr(s, _)) => Some(s),
            _ => None,
        },
        _ => None,
    };
    let homes: Vec<(Slot, Slot)> = from.iter().zip(&to).filter_map(|(x, y)| Some((place(a, x)?, place(b, y)?))).collect();
    let is_shared = |s: Slot| homes.iter().any(|h| h.1 == s && homes.iter().any(|o| o.1 == s && o.0 != h.0));
    to.iter().filter(|op| matches!(op, Inst::Load(..))).filter_map(|op| place(b, op)).any(is_shared)
}

fn read_in_place_only_while_it_stands(is_narrow: bool) {
    let setting = |name: &str, default: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(default);
    let (first, count) = (setting("DREAM_FUZZ_FROM", 0), setting("DREAM_FUZZ", 1500));
    let cpu = if is_narrow { dream_cpu::CpuName::WASM.get() } else { Opts::default().cpu };
    let opts = Opts { verify: true, cpu, ..Opts::default() };
    let copies = |m: &Module| ["memcopy", "memmove"].map(|n| m.to_string().matches(n).count()).iter().sum::<usize>();
    let slots = |m: &Module| m.bodies.iter().flatten().map(|f| f.slots.len()).sum::<usize>();
    let (mut in_place, mut in_one_home, mut beyond, mut met) = (0, 0, 0, [(0, 0); DANGERS.len()]);
    for seed in first..first + count {
        let mut r = Rng::new(seed);
        let same = r.below(3) == 0;
        let Text { text, met: dangers, released, .. } = function(&mut r, same);
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let m = if is_narrow { narrowed(m) } else { m };
        verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let start = m.find("start").unwrap();
        let with = |names: &[&str]| {
            let mut after = m.clone();
            optimize_with(&mut after, &opts, &names.iter().map(|n| pass_named(n).unwrap()).collect::<Vec<_>>());
            after
        };
        let mut all = m.clone();
        optimize(&mut all, &opts);
        let views = with(&["read-in-place"]);
        let fewer = copies(&views) < copies(&m);
        in_place += fewer as u64;
        let mut homes = views.clone();
        optimize_with(&mut homes, &opts, &[pass_named("share-homes").unwrap()]);
        beyond += (is_narrow && reads_beyond_a_shared_place(&views, &homes)) as u64;
        in_one_home += (fewer && slots(&homes) < slots(&views)) as u64;
        for (k, d) in met.iter_mut().zip(dangers) {
            k.0 += d as u64;
            k.1 += (d && fewer) as u64;
        }
        let after = [views, homes, with(&["promote", "read-in-place", "memory", "read-in-place"]), all];
        for _ in 0..4 {
            let data = [0, 1, 2].map(|_| (0..SOURCE).map(|_| r.below(3) as u8).collect::<Vec<u8>>());
            let at_the_end = r.below(2) == 0;
            let given = r.next() as i64;
            let out = vec![0u8; (TURNS + 1) * SEEN * 8];
            let run = |m: &Module| {
                let mut k = Machine::with(m, Limits::default(), Box::new(Releases)).ok().unwrap();
                let mut place = |bytes: &[u8]| {
                    let before = if at_the_end { PAGE - SOURCE } else { 0 };
                    let mut p = k.buffer(&[&vec![0; before], bytes].concat(), if at_the_end { PAGE as u32 } else { 32 }).unwrap();
                    p.w[0] += before as u64;
                    p
                };
                let a = place(&data[0]);
                let b = if same { a } else { place(&data[1]) };
                let hidden = k.buffer(&data[2], 32).unwrap();
                let seen = k.buffer(&out, 32).unwrap();
                let table = k.buffer(&[0; 16], 32).unwrap();
                match k.call(start, &[a, b, Val::i64(given), seen, table, hidden, a]) {
                    Outcome::Returned(_) => {
                        let left = [(a, SOURCE), (b, SOURCE), (seen, out.len()), (hidden, if released { 0 } else { SOURCE })];
                        left.map(|(p, n)| k.read(p, n as u64).ok().unwrap().0)
                    }
                    o => panic!("seed {seed}, given {given}: {o:?}\n{text}\n{m}"),
                }
            };
            let expected = run(&m);
            for after in &after {
                assert!(expected == run(after), "seed {seed}, given {given}\n{text}\n{after}");
            }
        }
    }
    println!("{in_place} of {count} programs have fewer copies, {in_one_home} of them share places of the frame, {beyond} read beyond a shared place; {:?}", DANGERS.iter().zip(met).collect::<Vec<_>>());
    if count >= 500 {
        assert!(in_place * 3 > count, "only {in_place} of {count} programs read a copy in place");
        assert!(!is_narrow || in_one_home * 5 > count && beyond * 20 > count, "only {in_one_home} of {count} programs read a copy in place and share places of the frame, {beyond} read beyond a shared place");
        for (kind, (programs, fewer)) in DANGERS.iter().zip(met) {
            assert!(programs * 5 > count && fewer * 10 > count, "{kind:?}: {programs} programs, {fewer} of them read a copy in place");
        }
    }
}

#[test]
fn what_was_copied_to_the_stack_is_read_where_it_stood_only_while_it_stands() {
    read_in_place_only_while_it_stands(false);
}

#[test]
fn a_copy_is_read_where_it_stood_only_while_nothing_else_lives_there() {
    read_in_place_only_while_it_stands(true);
}
