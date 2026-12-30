use dream_interp::{Machine, Outcome, rng::Rng};
use dream_ir::{parse::parse_module, verify};
use dream_opt::{Opts, optimize};
use std::fmt::Write;

const SLOT: i64 = 192;
const TURNS: usize = 4;
const MIDDLE: Room = Room { below: 64, above: 64 };

#[derive(Clone, Copy)]
struct Room {
    below: i64,
    above: i64,
}
impl Room {
    fn moved(self, by: i64) -> Room {
        Room { below: self.below + by, above: self.above - by }
    }
    fn holds(self, o: Room) -> bool {
        self.below >= o.below && self.above >= o.above
    }
    fn both(self, o: Room) -> Room {
        Room { below: self.below.min(o.below), above: self.above.min(o.above) }
    }
}

#[derive(Clone)]
struct Callee {
    name: String,
    rooms: [Room; 2],
}

struct Text {
    text: String,
    next: usize,
    words: Vec<usize>,
    pointers: Vec<(usize, Room)>,
    callees: Vec<Callee>,
    keeps: bool,
}

impl Text {
    fn put(&mut self, op: String) -> usize {
        self.next += 1;
        writeln!(self.text, " v{} = {op}", self.next - 1).unwrap();
        self.next - 1
    }
    fn word(&self, r: &mut Rng) -> usize {
        self.words[r.below(self.words.len())]
    }
    fn at(&self, r: &mut Rng, size: i64) -> Option<(usize, i64)> {
        let fits: Vec<_> = self.pointers.iter().filter(|(_, room)| room.below + room.above >= size).collect();
        let (p, room) = fits.get(r.below(fits.len().max(1)))?;
        Some((*p, r.below(((room.below + room.above - size) / 4 + 1) as usize) as i64 * 4 - room.below))
    }
    fn within(&mut self, r: &mut Rng, wanted: Room) -> Option<usize> {
        let fits: Vec<_> = self.pointers.iter().filter(|(_, room)| room.below + room.above >= wanted.below + wanted.above).copied().collect();
        let (p, room) = *fits.get(r.below(fits.len().max(1)))?;
        let steps = (room.below + room.above - wanted.below - wanted.above) / 4;
        let by = wanted.below - room.below + r.below(steps as usize + 1) as i64 * 4;
        assert!(room.moved(by).holds(wanted));
        Some(if by == 0 { p } else { self.put(format!("addr v{p} + {by}")) })
    }
    fn call(&mut self, r: &mut Rng, c: &Callee, count: usize) {
        let (Some(p), Some(q)) = (self.within(r, c.rooms[0]), self.within(r, c.rooms[1])) else { return };
        let v = self.put(format!("call @{}(v{p}, v{q}, v{count}, v3)", c.name));
        self.words.push(v);
    }
    fn step(&mut self, r: &mut Rng) {
        match r.below(20) {
            0..=3 => {
                let Some((p, off)) = self.at(r, 8) else { return };
                let v = self.put(format!("load.i64 v{p} + {off} align 4"));
                self.words.push(v);
            }
            4 => {
                let Some((p, off)) = self.at(r, 4) else { return };
                let half = self.put(format!("load.i32 v{p} + {off} align 4"));
                let v = self.put(format!("zext.i64 v{half}"));
                self.words.push(v);
            }
            5 => {
                let (Some((p, off)), v) = (self.at(r, 4), self.word(r)) else { return };
                let half = self.put(format!("trunc.i32 v{v}"));
                writeln!(self.text, " store v{half}, v{p} + {off} align 4").unwrap();
            }
            6..=9 => {
                let (Some((p, off)), v) = (self.at(r, 8), self.word(r)) else { return };
                writeln!(self.text, " store v{v}, v{p} + {off} align 4").unwrap();
            }
            10 | 11 => {
                let size = 4 * (1 + r.below(6) as i64);
                let (Some((p, a)), Some((q, b))) = (self.at(r, size), self.at(r, size)) else { return };
                let (p, q) = (self.put(format!("addr v{p} + {a}")), self.put(format!("addr v{q} + {b}")));
                let n = self.put(format!("iconst.i64 {size}"));
                writeln!(self.text, " memmove v{p}, v{q}, v{n} align 4").unwrap();
            }
            12 => {
                let ((p, room), (q, other)) = (self.pointers[r.below(self.pointers.len())], self.pointers[r.below(self.pointers.len())]);
                let bit = self.put("iconst.i64 1".into());
                let (v, zero) = (self.word(r), self.put("iconst.i64 0".into()));
                let and = self.put(format!("and v{v}, v{bit}"));
                let cmp = self.put(format!("cmp.eq v{and}, v{zero}"));
                let v = self.put(format!("select v{cmp}, v{p}, v{q}"));
                self.pointers.push((v, room.both(other)));
            }
            13 => {
                let Some((p, off)) = self.at(r, 32) else { return };
                let (v, mask) = (self.word(r), self.put("iconst.i64 3".into()));
                let index = self.put(format!("and v{v}, v{mask}"));
                let p = self.put(format!("addr v{p} + v{index} * 8 + {off}"));
                if r.below(2) == 0 {
                    writeln!(self.text, " store v{v}, v{p} + 0 align 4").unwrap();
                } else {
                    let v = self.put(format!("load.i64 v{p} + 0 align 4"));
                    self.words.push(v);
                }
            }
            14 if self.keeps => {
                if let Some(p) = self.within(r, MIDDLE) {
                    writeln!(self.text, " store v{p}, v3 + {} align 8", r.below(2) * 8).unwrap();
                }
            }
            15 if self.keeps => {
                let p = self.put(format!("load.ptr v3 + {} align 8", r.below(2) * 8));
                self.pointers.push((p, MIDDLE));
            }
            16..=18 if !self.callees.is_empty() => {
                let (c, count) = (self.callees[r.below(self.callees.len())].clone(), self.word(r));
                self.call(r, &c, count);
            }
            _ => {
                let v = self.word(r);
                let k = self.put(format!("iconst.i64 {}", r.below(1 << 20)));
                let v = self.put(format!("xor v{v}, v{k}"));
                self.words.push(v);
            }
        }
    }
    fn steps(&mut self, r: &mut Rng, most: usize) {
        for _ in 0..r.below(most) {
            self.step(r);
        }
    }
    fn is_none_of(&mut self, v: usize, bits: usize) -> usize {
        let bits = self.put(format!("iconst.i64 {bits}"));
        let (and, zero) = (self.put(format!("and v{v}, v{bits}")), self.put("iconst.i64 0".into()));
        self.put(format!("cmp.eq v{and}, v{zero}"))
    }
    fn goes_on(&mut self, r: &mut Rng) -> usize {
        let (turn, one) = (self.put(format!("load.i64 v{TURNS} + 0 align 8")), self.put("iconst.i64 1".into()));
        let (next, end) = (self.put(format!("add v{turn}, v{one}")), self.put(format!("iconst.i64 {}", 1 + r.below(5))));
        writeln!(self.text, " store v{next}, v{TURNS} + 0 align 8").unwrap();
        self.put(format!("cmp.ult v{turn}, v{end}"))
    }
    fn blocks(&mut self, r: &mut Rng, own: Option<&Callee>) {
        self.steps(r, 6);
        let end = 1 + r.below(4);
        let (words, pointers) = (self.words.len(), self.pointers.len());
        for b in 0..end {
            let v = self.word(r);
            let (to, cmp) = if b > 0 && r.below(3) == 0 { (b, self.goes_on(r)) } else { (b + 1 + r.below(end - b), self.is_none_of(v, 1 << r.below(4))) };
            writeln!(self.text, " br v{cmp}, b{to}, b{}\nb{}:", b + 1, b + 1).unwrap();
            self.words.truncate(words);
            self.pointers.truncate(pointers);
            self.steps(r, 6);
        }
        if let Some(own) = own {
            let cmp = self.is_none_of(2, 6);
            writeln!(self.text, " br v{cmp}, b{}, b{}\nb{}:", end + 2, end + 1, end + 1).unwrap();
            let (six, one) = (self.put("iconst.i64 6".into()), self.put("iconst.i64 1".into()));
            let and = self.put(format!("and v2, v{six}"));
            let less = self.put(format!("lshr v{and}, v{one}"));
            if r.below(3) == 0 {
                let v = self.put(format!("call @{}(v0, v1, v{less}, v3)", own.name));
                self.words.push(v);
            } else {
                self.call(r, own, less);
            }
            self.steps(r, 6);
            let v = self.word(r);
            writeln!(self.text, " ret v{v}\nb{}:\n ret v2", end + 2).unwrap();
        } else {
            let v = self.word(r);
            writeln!(self.text, " ret v{v}").unwrap();
        }
    }
}

fn function(r: &mut Rng, name: String, callees: Vec<Callee>, keeps: bool) -> (String, Callee) {
    let mut side = || 8 * r.below(7) as i64;
    let rooms = [Room { below: side(), above: 8 + side() }, Room { below: side(), above: 8 + side() }];
    let own = Callee { name, rooms };
    let text = format!("func @{}(v0: ptr, v1: ptr, v2: i64, v3: ptr) -> i64 noinline {{\n slot s0 8 align 8\nb0:\n v4 = slotaddr s0+0\n v5 = iconst.i64 0\n store v5, v4 + 0 align 8\n", own.name);
    let mut t = Text { text, next: 6, words: vec![2], pointers: vec![(0, rooms[0]), (1, rooms[1])], callees, keeps };
    let again = r.below(3) == 0;
    t.blocks(r, again.then_some(&own));
    (t.text + "}\n", own)
}

fn program(r: &mut Rng) -> String {
    let (mut text, mut callees, keeps) = (String::new(), vec![], r.below(2) == 0);
    for k in 0..1 + r.below(4) {
        let (of, own) = function(r, format!("f{k}"), callees.clone(), keeps);
        text += &of;
        callees.push(own);
    }
    text += &format!("func @main(v2: i64) -> i64 export {{\n slot s0 {SLOT} align 8\n slot s1 16 align 8\n slot s2 8 align 8\nb0:\n v0 = slotaddr s0+0\n v1 = slotaddr s0+{}\n v3 = slotaddr s1+0\n{} v4 = slotaddr s2+0\n v5 = iconst.i64 0\n store v5, v4 + 0 align 8\n", SLOT / 2, if keeps { " store v1, v3 + 0 align 8\n store v1, v3 + 8 align 8\n" } else { "" });
    let pointers = vec![(0, Room { below: 0, above: SLOT }), (1, Room { below: SLOT / 2, above: SLOT / 2 })];
    let mut t = Text { text, next: 6, words: vec![2], pointers, callees, keeps };
    for at in (0..SLOT).step_by(8) {
        let k = t.put(format!("iconst.i64 {}", (at + 3).wrapping_mul(0x0123_4567_89ab_cdef)));
        let v = t.put(format!("xor v2, v{k}"));
        writeln!(t.text, " store v{v}, v0 + {at} align 8").unwrap();
    }
    t.blocks(r, None);
    t.text + "}\n"
}

fn answer(m: &dream_ir::Module, given: i64) -> Outcome {
    Machine::new(m).call(m.find("main").unwrap(), &[dream_interp::Val::i64(given)])
}

#[test]
fn a_call_touches_no_more_of_what_it_is_given_than_its_function_reaches() {
    let number = |name: &str, or: u64| std::env::var(name).ok().and_then(|s| s.parse().ok()).unwrap_or(or);
    let (first, count) = (number("DREAM_FIRST", 0), number("DREAM_FUZZ", 1500));
    for seed in first..first + count {
        let text = program(&mut Rng::new(seed));
        let m = parse_module(&text).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        verify::module(&m).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{text}"));
        let mut after = m.clone();
        optimize(&mut after, &Opts { verify: true, ..Opts::default() });
        for given in 0..32 {
            let word = |o: Outcome| match o {
                Outcome::Returned(v) => v[0].w[0],
                o => panic!("seed {seed}, given {given}: {o:?}\n{text}\n{after}"),
            };
            assert_eq!(word(answer(&m, given)), word(answer(&after, given)), "seed {seed}, given {given}\n{text}\n{after}");
        }
    }
}

#[test]
fn what_a_call_does_not_reach_is_stored_where_it_is_read() {
    let mut text = String::from("func @far(v0: ptr, v1: i64) -> i64 noinline {\nb0:\n");
    for k in 0..10 {
        writeln!(text, " v{} = load.i64 v0 + {} align 8\n v{} = add v{}, v{}\n store v{}, v0 + {} align 8", 2 + 2 * k, 8 * k, 3 + 2 * k, 1 + 2 * k, 2 + 2 * k, 3 + 2 * k, 8 * k).unwrap();
    }
    text += " ret v21\n}\nfunc @rare(v0: ptr) -> i64 noinline cold {\nb0:\n v1 = load.i64 v0 + 80 align 8\n v2 = load.i64 v0 + 8 align 8\n v3 = mul v1, v2\n store v3, v0 + 80 align 8\n ret v3\n}\n";
    text += "func @main(v0: i64) -> i64 export {\n slot s0 96 align 8\nb0:\n v1 = slotaddr s0+0\n";
    (0..12).for_each(|k| writeln!(text, " store v0, v1 + {} align 8", 8 * k).unwrap());
    text += " v2 = call @far(v1, v0)\n v3 = iconst.i64 77\n v4 = cmp.eq v2, v3\n br v4, b1, b2\nb1:\n v5 = call @rare(v1)\n ret v5\nb2:\n ret v2\n}\n";
    let mut m = parse_module(&text).unwrap();
    optimize(&mut m, &Opts { verify: true, ..Opts::default() });
    let after = m.to_string();
    let main = after.split("func @main").nth(1).unwrap();
    let (before, behind) = main.split_once("call @far").unwrap();
    assert_eq!((before.matches("store").count(), behind.matches("store").count()), (10, 1), "{after}");
}
