use crate::fuzz::{self, Case, Config};
use crate::rng::Rng;
use crate::rare::Text;
use crate::{rings, turns};
use dream_ir::*;

const MOST_DOUBLES: usize = 4;

fn each_named(f: &mut Function, mut change: impl FnMut(&mut FuncId)) {
    for i in f.insts.iter_mut() {
        if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = &mut i.op {
            change(g);
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = &mut b.term {
            change(g);
        }
    }
}

fn differ_in_one_number(f: &mut Function, r: &mut Rng) {
    let numbers: Vec<InstId> = f.insts.ids().filter(|i| matches!(f.insts[*i].op, Inst::Iconst(ty, _) if ty.is_int() && ty != Type::B1)).collect();
    if numbers.is_empty() {
        return;
    }
    let i = numbers[r.below(numbers.len())];
    if let Inst::Iconst(ty, k) = f.insts[i].op {
        let away = 64 - ty.scalar_bits();
        f.insts[i].op = Inst::Iconst(ty, (k ^ 1 << r.below(ty.scalar_bits() as usize)) << away >> away);
    }
}

fn double_all(m: &mut Module, entry: FuncId, r: &mut Rng) {
    let all: Vec<FuncId> = m.decls.ids().filter(|f| *f != entry && m.bodies[*f].is_some()).collect();
    let first = m.decls.len();
    let twin = |g: FuncId| all.iter().position(|f| *f == g).map(|k| FuncId((first + k) as u32));
    for f in &all {
        let mut decl = m.decls[*f].clone();
        decl.name = format!("{}.{}", decl.name, m.decls.len());
        let mut body = m.bodies[*f].clone().expect("it has a body");
        if r.chance(8) {
            differ_in_one_number(&mut body, r);
        }
        each_named(&mut body, |g| *g = twin(*g).unwrap_or(*g));
        m.decls.push(decl);
        m.bodies.push(Some(body));
    }
    each_named(m.bodies[entry].as_mut().expect("the entry has a body"), |g| if r.chance(50) { *g = twin(*g).unwrap_or(*g) });
}

pub fn double(m: &mut Module, entry: FuncId, r: &mut Rng) {
    if r.chance(30) {
        return double_all(m, entry, r);
    }
    for _ in 0..r.range(1, MOST_DOUBLES + 1) {
        let all: Vec<FuncId> = m.decls.ids().filter(|f| *f != entry && m.bodies[*f].is_some()).collect();
        if all.is_empty() {
            return;
        }
        let of = all[r.below(all.len())];
        let mut decl = m.decls[of].clone();
        decl.name = format!("{}.{}", decl.name, m.decls.len());
        let mut body = m.bodies[of].clone().expect("it has a body");
        if r.chance(25) {
            differ_in_one_number(&mut body, r);
        }
        let new = m.decls.push(decl);
        each_named(&mut body, |g| if *g == of { *g = new });
        m.bodies.push(Some(body));
        let others: Vec<FuncId> = m.decls.ids().filter(|f| *f != new && m.bodies[*f].is_some()).collect();
        for f in others {
            each_named(m.bodies[f].as_mut().expect("it has a body"), |g| if *g == of && r.chance(50) { *g = new });
        }
    }
}

const ROOM: usize = 64;

struct Given {
    room: usize,
    fails: bool,
    returns: bool,
}

fn numbers_of(t: &mut Text, seen: &[String]) -> String {
    if t.r.chance(75) {
        return seen[t.r.below(seen.len())].clone();
    }
    let k = t.r.pick(&[0, 1, 3, 255, -1]);
    t.number("i64", k)
}

fn touch(t: &mut Text, from: &str, room: usize, writes: bool, seen: &mut Vec<String>) {
    let size = t.r.pick(&[8, 8, 8, 4, 1]).min(room);
    let off = if t.r.chance(85) { t.r.below(room / size) * size } else { t.r.below(room - size + 1) };
    let ty = format!("i{}", size * 8);
    if writes && t.r.chance(10) {
        let (len, k) = (t.number("i64", (room - off) as i64), t.number("i8", 7));
        let at = t.set(&format!("addr {from} + {off}"));
        return t.say(&format!("memset {at}, {k}, {len} align 1"));
    }
    let align = 1 << off.trailing_zeros().min(size.trailing_zeros());
    if writes && t.r.chance(55) {
        let v = numbers_of(t, seen);
        let v = if size == 8 { v } else { t.set(&format!("trunc.{ty} {v}")) };
        return t.say(&format!("store {v}, {from} + {off} align {align}"));
    }
    let v = t.set(&format!("load.{ty} {from} + {off} align {align}"));
    seen.push(if size == 8 { v } else { t.set(&format!("zext.i64 {v}")) });
}

fn on_one_way(t: &mut Text, own: &Given, seen: &mut Vec<String>) {
    let (a, b) = (numbers_of(t, seen), numbers_of(t, seen));
    let cond = t.set(&format!("cmp.ult {a}, {b}"));
    let (way, on) = (t.block(), t.block());
    t.say(&format!("br {cond}, b{way}, b{on}({b})"));
    t.begin(way, "", "");
    let mut here = seen.clone();
    for _ in 0..t.r.range(1, 3) {
        touch(t, "v0", own.room, true, &mut here);
    }
    let v = numbers_of(t, &here);
    t.say(&format!("jump b{on}({v})"));
    let met = t.name();
    t.begin(on, &format!("{met}: i64"), "");
    seen.push(met);
}

fn work(t: &mut Text, own: &Given, seen: &mut Vec<String>) {
    for _ in 0..t.r.range(1, 5) {
        match t.r.below(7) {
            0..=2 => touch(t, "v0", own.room, true, seen),
            6 => on_one_way(t, own, seen),
            3 => touch(t, "v1", 16, false, seen),
            4 if t.r.chance(30) => {
                let (a, b) = (numbers_of(t, seen), numbers_of(t, seen));
                let v = t.set(&format!("ck.uadd {a}, {b}"));
                seen.push(v);
            }
            _ => {
                let op = t.r.pick(&["add", "xor", "mul", "sub", "umin"]);
                let (a, b) = (numbers_of(t, seen), numbers_of(t, seen));
                let v = t.set(&format!("{op} {a}, {b}"));
                seen.push(v);
            }
        }
    }
}

fn call(t: &mut Text, k: usize, to: &Given, places: [&str; 2], seen: &mut Vec<String>) {
    let a = if t.r.chance(40) { t.number("i64", 5) } else { numbers_of(t, seen) };
    let b = numbers_of(t, seen);
    let args = format!("@f{k}({}, {}, {a}, {b})", places[0], places[1]);
    if !to.fails {
        if to.returns {
            let v = t.set(&format!("call {args}"));
            if t.r.chance(70) {
                seen.push(v);
            }
        } else {
            t.say(&format!("call {args}"));
        }
        return;
    }
    let (ok, err, on) = (t.block(), t.block(), t.block());
    t.say(&format!("invoke {args} ok b{ok} err b{err}"));
    let result = t.name();
    t.begin(ok, &if to.returns { format!("{result}: i64") } else { String::new() }, "");
    let kept = if to.returns && t.r.chance(70) { result } else { t.number("i64", 11) };
    t.say(&format!("jump b{on}({kept})"));
    let failed = t.name();
    let how = if t.r.chance(50) { " cold" } else { "" };
    t.begin(err, &format!("{failed}: i64"), how);
    let mut here = seen.clone();
    here.push(failed.clone());
    if t.r.chance(40) {
        touch(t, places[0], to.room, true, &mut here);
    }
    t.say(&format!("jump b{on}({failed})"));
    let met = t.name();
    t.begin(on, &format!("{met}: i64"), "");
    seen.push(met);
}

fn handed(seed: u64) -> Case {
    let mut t = Text::new(Rng::new(seed ^ 0x6861_6e64));
    let mut functions = String::new();
    let mut all: Vec<Given> = vec![];
    for k in 0..t.r.range(1, 4) {
        let own = Given { room: t.r.pick(&[8, 16, 16, 24, 40, 64]), fails: t.r.chance(45), returns: t.r.chance(75) };
        t.next_function(4);
        let mut seen = vec!["v2".to_string(), "v3".to_string()];
        work(&mut t, &own, &mut seen);
        let fitting: Vec<usize> = (0..k).filter(|c| all[*c].room <= own.room).collect();
        if !fitting.is_empty() && t.r.chance(50) {
            let c = fitting[t.r.below(fitting.len())];
            call(&mut t, c, &all[c], ["v0", "v1"], &mut seen);
        }
        let (then, els) = (t.block(), t.block());
        let (a, b) = (numbers_of(&mut t, &seen), numbers_of(&mut t, &seen));
        let cond = t.set(&format!("cmp.ult {a}, {b}"));
        t.say(&format!("br {cond}, b{then}, b{els}"));
        for (b, may_fail) in [(then, own.fails), (els, false)] {
            t.begin(b, "", "");
            let mut seen = seen.clone();
            work(&mut t, &own, &mut seen);
            let v = numbers_of(&mut t, &seen);
            t.say(&if may_fail { format!("fail {v}") } else if own.returns { format!("ret {v}") } else { "ret".into() });
        }
        let first = t.r.pick(&["noalias nonnull", "noalias nonnull", "nonnull"]);
        let second = t.r.pick(&["noalias readonly nonnull", "nonnull"]);
        let body = t.next_function(1);
        let results = if own.returns { " -> i64" } else { "" };
        let results = if own.fails { format!("{results} fails i64") } else { results.into() };
        functions += &format!("func @f{k}(v0: ptr {first} deref {} align 8, v1: ptr {second} deref 16 align 8, v2: i64, v3: i64){results} noinline {{\nb0:\n{body}}}\n\n", own.room);
        all.push(own);
    }
    t.next_function(1);
    let slot = t.set("slotaddr s0 + 0");
    let len = t.number("i64", ROOM as i64);
    t.say(&format!("memcopy {slot}, v0, {len} align 8"));
    let mut seen = vec![t.set("load.i64 v0 + 128")];
    for _ in 0..t.r.range(1, 6) {
        let c = t.r.below(all.len());
        let off = 256 + 8 * t.r.below(8);
        let first = if t.r.chance(60) { t.set("slotaddr s0 + 0") } else { t.at(off) };
        let off = 128 + 8 * t.r.below(8);
        let second = t.at(off);
        call(&mut t, c, &all[c], [&first, &second], &mut seen);
    }
    let out = t.at(512);
    t.say(&format!("memcopy {out}, {slot}, {len} align 8"));
    let sum = numbers_of(&mut t, &seen);
    t.say(&format!("ret {sum}"));
    t.case(&functions, " slot s0 64 align 8\n")
}

pub fn generate(seed: u64) -> Case {
    let mut c = match seed % 4 {
        0 => rings::generate(seed),
        1 => fuzz::generate(seed, &Config::varied(seed)),
        2 => turns::generate(seed),
        _ => handed(seed),
    };
    let mut r = Rng::new(seed ^ 0x646f_7562_6c65);
    if seed % 4 != 3 || r.chance(50) {
        double(&mut c.module, c.entry, &mut r);
    }
    c
}
