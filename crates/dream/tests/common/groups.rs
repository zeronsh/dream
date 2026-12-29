use std::fmt::Write;

pub struct Dice(pub u64);

impl Dice {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let x = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58476d1ce4e5b9);
        let x = (x ^ x >> 27).wrapping_mul(0x94d049bb133111eb);
        x ^ x >> 31
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }
    pub fn of<'a, T>(&mut self, all: &'a [T]) -> &'a T {
        &all[self.below(all.len())]
    }
}

struct Room {
    name: String,
    len: usize,
    changes: bool,
}

#[derive(Clone)]
struct Wide {
    name: String,
    len: usize,
    words: usize,
    is_lanes: bool,
    changes: bool,
}

#[derive(Default)]
struct Known {
    numbers: Vec<String>,
    kept: Vec<String>,
    lanes: Vec<(String, bool)>,
    rooms: Vec<Room>,
    wide: Vec<Wide>,
}

struct Maker<'d> {
    dice: &'d mut Dice,
    n: usize,
    text: String,
    depth: usize,
    names: usize,
    known: Vec<Known>,
    room_left: usize,
    loops: usize,
    sees: bool,
}

const JOINS: [&str; 11] = ["a +% b", "a ^ b", "a.max(b)", "a.min(b)", "a", "b", "a & b", "a | b", "b +% a", "(a as i32).max(b as i32) as u32", "(a as i32).min(b as i32) as u32"];
const FIRSTS: [&str; 11] = ["0", "0", "0", "u32.MAX", "7", "7", "u32.MAX", "0", "9", "0x80000000", "0x7fffffff"];

pub fn seen(dice: &mut Dice, x: &str, y: &str) -> String {
    match dice.below(8) {
        0 | 1 => format!("textAT(small, {x} % 9, {y} % 6)"),
        2 => format!("textAT(tall, {x} % 4, {y} % 10)"),
        3 => format!("nearAT(small, {x} % 9, {y} % 7)"),
        4 => format!("aroundAT(small, {x} % 6, {y} % 4, {})", dice.below(4)),
        5 => format!("sizeAT({})", dice.of(&["small", "tall"])),
        6 => format!("wholeAT(numbers, {x} % 7, {y} % 5, {y} % 4)"),
        _ => format!("wholesAT(numbers, {x} % 5, {y} % 3)"),
    }
}

impl Maker<'_> {
    fn name(&mut self, kind: &str) -> String {
        self.names += 1;
        format!("{kind}{}", self.names)
    }
    fn line(&mut self, text: &str) {
        _ = writeln!(self.text, "{}{text}", "    ".repeat(self.depth));
    }
    fn number(&mut self) -> String {
        match self.dice.below(4) {
            0 => format!("{}u32", self.dice.below(4)),
            1 => format!("{}u32", self.dice.below(300)),
            _ => format!("{}u32", self.dice.next() as u32),
        }
    }
    fn all(&self, of: impl Fn(&Known) -> Vec<String>) -> Vec<String> {
        self.known.iter().flat_map(of).collect()
    }
    fn place(&mut self, len: usize, depth: usize, in_lane: bool, not: &str) -> String {
        if in_lane && len >= self.n && self.dice.one_in(3) {
            return if len >= 2 * self.n && self.dice.one_in(2) { format!("k.index * 2 + {}", self.dice.below(2)) } else { "k.index".into() };
        }
        if self.dice.one_in(4) {
            return format!("{}", self.dice.below(len));
        }
        format!("{} % {len}", self.value(depth, in_lane, not))
    }
    fn value(&mut self, depth: usize, in_lane: bool, not: &str) -> String {
        if depth == 0 || self.dice.one_in(4) {
            let numbers = self.all(|k| k.numbers.iter().chain(&k.kept).cloned().collect());
            let lanes = self.all(|k| k.lanes.iter().map(|l| l.0.clone()).collect());
            loop {
                match self.dice.below(7) {
                    0 => return self.number(),
                    1 => return "group.index".into(),
                    2 | 3 if in_lane => return if self.dice.one_in(3) { "k.run" } else { "k.index" }.into(),
                    4 | 5 if in_lane && !lanes.is_empty() => return format!("{}.at(k)", self.dice.of(&lanes)),
                    6 | 3 if !numbers.is_empty() => return self.dice.of(&numbers).clone(),
                    _ => {}
                }
            }
        }
        if self.sees && self.dice.one_in(6) {
            let (x, y) = (self.value(depth - 1, in_lane, not), self.value(depth - 1, in_lane, not));
            return seen(self.dice, &format!("({x})"), &format!("({y})"));
        }
        let rooms: Vec<(String, usize)> = self.known.iter().flat_map(|k| k.rooms.iter().map(|r| (r.name.clone(), r.len))).filter(|r| r.0 != not).collect();
        let depth = depth - 1;
        let wide: Vec<Wide> = self.known.iter().flat_map(|k| k.wide.clone()).filter(|w| w.name != not).collect();
        if in_lane && !wide.is_empty() && self.dice.one_in(4) {
            let w = self.dice.of(&wide).clone();
            let part = if self.dice.one_in(4) { format!("({} % {}) as usize", self.value(depth.min(1), in_lane, not), w.words) } else { self.dice.below(w.words).to_string() };
            return if w.is_lanes { format!("{}.at(k)[{part}]", w.name) } else { format!("{}.at({})[{part}]", w.name, self.place(w.len, depth, in_lane, not)) };
        }
        match self.dice.below(9) {
            0 | 1 if !rooms.is_empty() => {
                let (name, len) = self.dice.of(&rooms).clone();
                format!("{name}.at({})", self.place(len, depth, in_lane, not))
            }
            2 => format!("values[{}]", self.place(256, depth, in_lane, not)),
            3 => {
                let (c, a, b) = (self.condition(depth, in_lane, not), self.value(depth, in_lane, not), self.value(depth, in_lane, not));
                format!("either({c}, {a}, {b})")
            }
            4 => format!("({} >> {})", self.value(depth, in_lane, not), self.dice.below(32)),
            5 => format!("({} / {})", self.value(depth, in_lane, not), 1 + self.dice.below(9)),
            _ => {
                let op = *self.dice.of(&["+%", "-%", "*%", "^", "&", "|"]);
                format!("({} {op} {})", self.value(depth, in_lane, not), self.value(depth, in_lane, not))
            }
        }
    }
    fn condition(&mut self, depth: usize, in_lane: bool, not: &str) -> String {
        let (a, b) = (self.value(depth, in_lane, not), self.value(depth.min(1), in_lane, not));
        match self.dice.below(4) {
            0 => format!("{a} & {} != 0", 1 << self.dice.below(5)),
            1 => format!("{a} % 3 == {}", self.dice.below(3)),
            _ => format!("{a} {} {b}", self.dice.of(&["<", ">=", "!="])),
        }
    }
    fn takes(&mut self, len: usize) -> bool {
        let fits = self.room_left >= len;
        if fits {
            self.room_left -= len;
        }
        fits
    }
    fn joined(&mut self) -> (&'static str, &'static str) {
        let k = self.dice.below(JOINS.len());
        (JOINS[k], FIRSTS[k])
    }
    fn lanes(&mut self) -> String {
        let all = self.all(|k| k.lanes.iter().map(|l| l.0.clone()).collect());
        if !all.is_empty() && self.dice.one_in(3) { self.dice.of(&all).clone() } else { format!("group.each(|k| {})", self.value(3, true, "")) }
    }
    fn found(&self) -> Option<String> {
        let k = self.known.last().unwrap();
        let lanes = k.lanes.iter().map(|l| format!("{}.at(k)", l.0));
        let rooms = k.rooms.iter().map(|r| format!("{}.at((k.index +% {}) % {})", r.name, r.len / 2, r.len));
        let wide = k.wide.iter().map(|w| {
            let own = if w.is_lanes { format!("{}.at(k)", w.name) } else { format!("{}.at((k.index +% {}) % {})", w.name, w.len / 2, w.len) };
            (0..w.words).map(|k| format!("{own}[{k}] *% {}", 2 * k + 1)).collect::<Vec<_>>().join(" ^ ")
        });
        let all: Vec<String> = k.numbers.iter().chain(&k.kept).cloned().chain(lanes).chain(rooms).chain(wide).collect();
        (!all.is_empty()).then(|| all.join(" ^ "))
    }
    fn block(&mut self, statements: usize) {
        self.known.push(Known::default());
        self.depth += 1;
        for _ in 0..statements {
            self.statement();
        }
        if let Some(all) = self.found() {
            self.line(&format!("seen = group.each(|k| seen.at(k) *% 31 +% ({all}))"));
        }
        self.depth -= 1;
        self.known.pop();
    }
    fn words(&mut self, count: usize, not: &str) -> String {
        let all: Vec<String> = (0..count).map(|_| self.value(2, true, not)).collect();
        format!("[{}]", all.join(", "))
    }
    fn keep(&mut self) -> &mut Known {
        self.known.last_mut().unwrap()
    }
    fn sums(&mut self) {
        let (when, slot, more, over) = (self.condition(1, true, ""), self.value(1, true, ""), self.value(2, true, ""), self.value(2, true, ""));
        let (own, other) = (self.dice.of(&["add", "sub"]).to_string(), *self.dice.of(&[("xor", 2), ("or", 4), ("and", 6), ("lower_to", 8), ("raise_to", 10)]));
        self.line("group.run(|k| {");
        self.line(&format!("    if {when} {{ return }}"));
        self.line(&format!("    sums.at((({slot}) % 2) as usize).{own}({more}, Relaxed)"));
        self.line(&format!("    sums.at((({slot}) % 2 + {}) as usize).{}({over}, Relaxed)", other.1, other.0));
        self.line("})");
    }
    fn ends(&mut self) {
        let (when, last) = (self.condition(2, false, ""), self.value(3, true, ""));
        self.line(&format!("if {when} {{"));
        self.line(&format!("    group.run(|k| out.put(k.run, seen.at(k) ^ {last}))"));
        self.line("    return");
        self.line("}");
    }
    fn part(&mut self) {
        let (name, each, by) = (self.name("l"), 1 + self.dice.below(5), self.number());
        match self.dice.below(4) {
            0 | 1 => {
                self.line(&format!("let {name} = group.each(|k| {{"));
                self.line(&format!("    var sum = {by}"));
                self.line(&format!("    for x in k.part_of(some, {each}) {{ sum = sum *% 31 +% x }}"));
                self.line("    sum");
                self.line("})");
            }
            2 => {
                let other = self.value(1, true, "");
                let (end, at) = if self.dice.one_in(2) { ("some.len as u32".to_string(), "k.run".to_string()) } else { (format!("some.len as u32 / {each}"), format!("k.run * {each} + {}", each - 1)) };
                self.line(&format!("let {name} = group.each(|k| if k.run < {end} {{ some[{at}] ^ {by} }} else {{ {other} }})"));
            }
            _ => {
                let own = self.name("o");
                self.line(&format!("let {own} = group.part_of(some, {})", self.n * each));
                self.line(&format!("let {name} = group.each(|k| if k.index * {each} < {own}.len as u32 {{ {own}[k.index * {each}] }} else {{ {by} }})"));
            }
        }
        self.keep().lanes.push((name, false));
    }
    fn statement(&mut self) {
        let n = self.n;
        if self.sees && self.dice.one_in(6) {
            return if self.dice.one_in(2) { self.ends() } else { self.sums() };
        }
        if !self.sees && self.dice.one_in(5) {
            return self.part();
        }
        match self.dice.below(29) {
            0 | 1 => {
                let changes = self.dice.one_in(2);
                let (name, value) = (self.name("l"), self.value(3, true, ""));
                self.line(&format!("{} {name} = group.each(|k| {value})", if changes { "var" } else { "let" }));
                self.keep().lanes.push((name, changes));
            }
            2 => {
                let all = self.all(|k| k.lanes.iter().filter(|l| l.1).map(|l| l.0.clone()).collect());
                if !all.is_empty() {
                    let (name, value) = (self.dice.of(&all).clone(), self.value(3, true, ""));
                    self.line(&format!("{name} = group.each(|k| {value})"));
                }
            }
            3 | 4 if self.takes(n) => {
                let (name, value) = (self.name("r"), self.value(3, true, ""));
                self.line(&format!("var {name} = group.share(|k| {value})"));
                self.keep().rooms.push(Room { name, len: n, changes: true });
            }
            5 | 6 | 7 => {
                let all = self.all(|k| k.rooms.iter().filter(|r| r.changes).map(|r| r.name.clone()).collect());
                if !all.is_empty() {
                    let name = self.dice.of(&all).clone();
                    let value = self.value(3, true, &name);
                    let how = *self.dice.of(&["x = x +% ", "x = x ^ ", "x = "]);
                    if self.dice.one_in(3) {
                        let when = self.condition(1, true, &name);
                        self.line(&format!("group.change(mut {name}, |k, mut x| if {when} {{ {how}{value} }})"));
                    } else {
                        self.line(&format!("group.change(mut {name}, |k, mut x| {how}{value})"));
                    }
                }
            }
            8 if self.takes(n) => {
                let (name, lanes, (join, _)) = (self.name("u"), self.lanes(), self.joined());
                self.line(&format!("var {name} = group.fold({lanes}, |a, b| {join})"));
                self.keep().numbers.push(name);
            }
            9 if self.takes(n) => {
                let (name, whole, lanes, (join, first)) = (self.name("l"), self.name("u"), self.lanes(), self.joined());
                self.line(&format!("let ({name}, {whole}) = group.scan({lanes}, {first}, |a, b| {join})"));
                let k = self.keep();
                k.lanes.push((name, false));
                k.kept.push(whole);
            }
            10 => {
                let len = 1 + self.dice.below(2 * n + 3);
                if self.takes(len) {
                    let (name, at, by) = (self.name("t"), self.value(2, true, ""), self.value(2, true, ""));
                    let add = format!("tally.add({at} % {len}, {by})");
                    let add = match self.dice.below(3) {
                        0 => format!("if {} {{ {add} }}", self.condition(1, true, "")),
                        1 => format!("for i in 0u32..{} {{ tally.add(({at} +% i) % {len}, {by} ^ i) }}", 1 + self.dice.below(5)),
                        _ => add,
                    };
                    self.line(&format!("let {name} = group.tally<{len}>(|k, tally| {add})"));
                    self.keep().rooms.push(Room { name, len, changes: false });
                }
            }
            11 if self.takes(2 * n) => {
                let (name, at) = (self.name("d"), self.dice.below(2));
                let mut put = format!("out.put(k.index * 2 + {at}, {})", self.value(2, true, ""));
                if self.dice.one_in(2) {
                    put = format!("{{ {put} if {} {{ out.put(k.index * 2 + {}, {}) }} }}", self.condition(1, true, ""), 1 - at, self.value(2, true, "")).replace(") if", ")\n        if");
                }
                let turn = self.dice.below(n);
                match self.dice.below(8) {
                    0 => put = format!("for i in 0u32..2 {{ out.put((k.index +% {turn}) % {n} +% i *% {n}, {}) }}", self.value(2, true, "")),
                    1 => put = format!("for i in 0u32..2 {{ out.put(({} -% k.index) *% 2 +% i, {} +% i) }}", n - 1, self.value(2, true, "")),
                    2 => put = format!("out.put((k.index +% {turn}) % {n} *% 2 +% (k.index & 1), {})", self.value(2, true, "")),
                    3 => put = format!("for i in 0u32..2 {{ if k.index +% i != {turn} {{ out.put(k.index +% i *% {n}, {}) }} }}", self.value(2, true, "")),
                    4 => put = format!("for i in 0u32..{} {{ if k.index == {turn} {{ out.put({}, {} ^ i) }} }}", 1 + self.dice.below(4), self.dice.below(2 * n), self.value(2, true, "")),
                    _ => {}
                }
                self.line(&format!("let {name} = group.deal<u32, {}>(|k, out| {put})", 2 * n));
                self.keep().rooms.push(Room { name, len: 2 * n, changes: false });
            }
            12 => {
                let all = self.all(|k| k.numbers.clone());
                let value = self.value(3, false, "");
                if !all.is_empty() && self.dice.one_in(2) {
                    let name = self.dice.of(&all).clone();
                    self.line(&format!("{name} = {name} +% {value}"));
                } else {
                    let name = self.name("u");
                    self.line(&format!("var {name}: u32 = {value}"));
                    self.keep().numbers.push(name);
                }
            }
            13 if self.loops < 2 => {
                self.loops += 1;
                let (name, times) = (self.name("i"), 1 + self.dice.below(4));
                if self.dice.one_in(2) {
                    self.line(&format!("for {name} in 0u32..{times} {{"));
                    self.known.push(Known { kept: vec![name], ..Known::default() });
                } else {
                    self.line(&format!("var {name} = 0u32"));
                    self.keep().kept.push(name.clone());
                    let more = self.condition(2, false, "");
                    self.line(&format!("while {name} < {times} && {more} {{"));
                    self.known.push(Known::default());
                    self.depth += 1;
                    self.line(&format!("{name} += 1"));
                    self.depth -= 1;
                }
                let statements = 1 + self.dice.below(4);
                self.block(statements);
                self.known.pop();
                self.line("}");
                self.loops -= 1;
            }
            16 | 17 => {
                let words = *self.dice.of(&[2, 2, 4, 3]);
                if self.takes(words * n) {
                    let name = self.name("w");
                    let all = self.words(words, "");
                    if self.dice.one_in(3) {
                        let whole = self.name("w");
                        self.line(&format!("let ({name}, {whole}) = group.scan(group.each(|k| {all}), [0u32; {words}], |a, b| a +% b)"));
                        self.keep().wide.push(Wide { name, len: n, words, is_lanes: true, changes: false });
                        self.line(&format!("let {whole} = group.each(|k| {whole})"));
                        self.keep().wide.push(Wide { name: whole, len: n, words, is_lanes: true, changes: false });
                    } else {
                        self.line(&format!("var {name} = group.share(|k| {all})"));
                        self.keep().wide.push(Wide { name, len: n, words, is_lanes: false, changes: true });
                    }
                }
            }
            18 | 19 => {
                let all: Vec<Wide> = self.known.iter().flat_map(|k| k.wide.clone()).filter(|w| w.changes).collect();
                if !all.is_empty() {
                    let w = self.dice.of(&all).clone();
                    let what = match self.dice.below(3) {
                        0 => format!("x[{}] = {}", self.dice.below(w.words), self.value(3, true, &w.name)),
                        1 => format!("x = {}", self.words(w.words, &w.name)),
                        _ => format!("x = x +% {}", self.words(w.words, &w.name)),
                    };
                    let name = w.name;
                    if self.dice.one_in(3) {
                        let when = self.condition(1, true, &name);
                        self.line(&format!("group.change(mut {name}, |k, mut x| if {when} {{ {what} }})"));
                    } else {
                        self.line(&format!("group.change(mut {name}, |k, mut x| {{ {what} }})"));
                    }
                }
            }
            20 => {
                let (name, vote) = (self.name("u"), self.condition(2, true, ""));
                let how = self.dice.of(&["either(group.any(|k| {}), 1, 0)", "either(group.all(|k| {}), 1, 0)", "group.first(|k| {}) else { 77 }"]).replace("{}", &vote);
                self.line(&format!("var {name}: u32 = {how}"));
                self.keep().numbers.push(name);
            }
            21 if self.takes(n) => {
                let (name, whole, vote) = (self.name("l"), self.name("u"), self.condition(2, true, ""));
                self.line(&format!("let ({name}, {whole}) = group.count(|k| {vote})"));
                let k = self.keep();
                k.lanes.push((name, false));
                k.kept.push(whole);
            }
            22 if self.takes(2 * n) => {
                let (name, value, most) = (self.name("u"), self.value(2, true, ""), 1 + self.dice.below(9000));
                if self.dice.one_in(2) {
                    self.line(&format!("let {name} = group.fold(group.each(|k| {value} % {most}), |a, b| a + b)"));
                } else {
                    let lanes = self.name("l");
                    self.line(&format!("let ({lanes}, {name}) = group.scan(group.each(|k| {value} % {most}), {most}, |a, b| b + a)"));
                    self.keep().lanes.push((lanes, false));
                }
                self.keep().kept.push(name);
            }
            23 | 24 => {
                let words = *self.dice.of(&[2, 4, 3]);
                if self.takes(2 * words * n) {
                    let (name, all) = (self.name("w"), self.words(words, ""));
                    let join = *self.dice.of(&["a +% b", "a ^ b", "a & b", "a | b"]);
                    self.line(&format!("let {name} = group.fold(group.each(|k| {all}), |a, b| {join})"));
                    self.line(&format!("let {name} = group.each(|k| {name})"));
                    self.keep().wide.push(Wide { name, len: n, words, is_lanes: true, changes: false });
                }
            }
            14 | 15 if self.depth < 4 => {
                let when = self.condition(2, false, "");
                self.line(&format!("if {when} {{"));
                let statements = 1 + self.dice.below(3);
                self.block(statements);
                if self.dice.one_in(2) {
                    self.line("} else {");
                    let statements = 1 + self.dice.below(3);
                    self.block(statements);
                }
                self.line("}");
            }
            25 | 26 => {
                let (each, digits) = (1 + self.dice.below(6), 2usize << self.dice.below(8));
                if self.takes(n * each + 4 * digits + 2 * n) {
                    let (name, most) = (self.name("s"), n * each);
                    let many = if self.dice.one_in(3) { format!("{} % {}", self.value(1, false, ""), most + 1) } else { format!("{}", most - self.dice.below(most.min(3))) };
                    let (times, more, by, shift) = (self.dice.below(300), self.number(), self.number(), self.dice.below(33 - digits.trailing_zeros() as usize));
                    self.line(&format!("let {name} = group.sorted<u32, {each}, {digits}>({many}, |j| values[(j *% {times} +% {more}) % 256] ^ {by}, |x| x >> {shift} & {})", digits - 1));
                    let lanes = self.name("l");
                    self.line(&format!("let {lanes} = group.each(|k| (if k.index * {each} < {name}.many {{ {name}.item(k.index * {each}) }} else {{ 3 }}) +% {name}.first(k.index % {digits}) *% 5 +% {name}.count(k.index % {digits}) *% 7001)"));
                    self.keep().lanes.push((lanes, false));
                    if self.dice.one_in(2) {
                        let last = self.name("l");
                        self.line(&format!("let {last} = group.each(|k| if (k.index + 1) * {each} <= {name}.many {{ {name}.item(k.index * {each} + {}) }} else {{ k.run }})", each - 1));
                        self.keep().lanes.push((last, false));
                    }
                }
            }
            27 if self.takes(2 * n) => {
                let (name, each) = (self.name("p"), 1 + self.dice.below(8));
                let many = if self.dice.one_in(3) { format!("{} % {}", self.value(1, false, ""), n * each + 1) } else { format!("{}", n * each) };
                let (times, more, of) = (self.dice.below(300), self.number(), 1 + self.dice.below(5));
                self.line(&format!("let {name} = group.packed<u32, {each}>({many}, |j| values[(j *% {times} +% {more}) % 256], |x| x % {of} == 0).count"));
                self.keep().kept.push(name);
            }
            _ => {}
        }
    }
}

fn length(seed: u64, n: usize) -> usize {
    let mut dice = Dice(seed ^ 0x5eed_0e4d);
    let (each, group) = (1 + dice.below(5), dice.below(4));
    let end = each * n * group;
    let len = match dice.below(8) {
        0 | 1 => end,
        2 => end + 1,
        3 => end.saturating_sub(1),
        4 => end + each * dice.below(n),
        5 => 0,
        _ => dice.below(257),
    };
    len.min(256)
}

pub fn kernel(seed: u64, sees: bool) -> (String, usize) {
    let mut dice = Dice(seed.wrapping_mul(0x1234_5678_9abc_def1));
    let n = *dice.of(&[1, 2, 5, 8, 16, 24, 32, 64, 64]);
    let count = 2 + dice.below(12);
    let mut m = Maker { dice: &mut dice, n, text: String::new(), depth: 1, names: 0, known: vec![Known::default()], room_left: 3000, loops: 0, sees };
    m.line("var seen = group.each(|k| k.run)");
    for _ in 0..count {
        m.statement();
    }
    let (last, all) = (m.value(4, true, ""), m.found().unwrap_or("0u32".into()));
    m.line(&format!("group.run(|k| out.put(k.run, seen.at(k) *% 31 +% ({all}) ^ {last}))"));
    if sees {
        return (format!("KERNEL({n})\nfn made{seed}AT(group: Group<{n}>, values: [u32], small: PICTURE, tall: PICTURE, numbers: NUMBERS, out: Scatter<u32>, sums: Atomics<u32>) {{\n{}}}\n", m.text), n);
    }
    (format!("@shader.kernel({n})\nfn made{seed}(group: Group<{n}>, values: [u32], some: [u32], out: Scatter<u32>) {{\n{}}}\n", m.text), n)
}

const VALUES: &str = "    var values = [0u32; 256]\n    var x = 1u32\n    for v in mut values {\n        x = x *% 1664525 +% 1013904223\n        v = x ^ x >> 13\n    }\n";

pub fn reference(first: u64, count: u64) -> String {
    let mut text = String::from("use std.shader\nuse std.shader.{Group, Scatter}\n\n@inline\nfn either(first: bool, a: u32, b: u32) -> u32 { if first { a } else { b } }\n\n");
    let mut runs = String::new();
    for seed in first..first + count {
        let (kernel, n) = kernel(seed, false);
        text += &kernel;
        text += "\n";
        let (all, len) = (n * 3, length(seed, n));
        _ = write!(runs, "    var own{seed} = [0u32; 256]\n    for i in 0u32..3 {{ made{seed}(Group.of(i, {all}), values, values[..{len}], Scatter.into(mut own{seed})) }}\n    Out.println(\"seed {seed}: {{own{seed}[..{all}]:?}}\")\n");
    }
    text + &format!("fn main()\n    needs Out, Alloc\n{{\n{VALUES}{runs}}}\n")
}

pub fn program(first: u64, count: u64, near: bool, tells: bool) -> String {
    let apart = if near { "" } else { "    shader.keeps_near(0, 0)\n" };
    let mut text = String::from("use std.c.Foreign\nuse std.shader\nuse std.shader.{Group, Scatter}\nuse gpu.vulkan.Gpu\n\n@inline\nfn either(first: bool, a: u32, b: u32) -> u32 { if first { a } else { b } }\n\n");
    let mut runs = String::new();
    for seed in first..first + count {
        let (kernel, n) = kernel(seed, false);
        text += &kernel;
        text += "\n";
        let (all, len) = (n * 3, length(seed, n));
        _ = write!(runs, "    gpu.write(mut there, [0u32; 256])\n    let some{seed} = gpu.buffer(values[..{len}])\n    gpu.run(made{seed}.times({all}, from, some{seed}, mut there))\n    gpu.read(there, mut card)\n    some{seed}.close()\n    var own{seed} = [0u32; 256]\n    for i in 0u32..3 {{ made{seed}(Group.of(i, {all}), values, values[..{len}], Scatter.into(mut own{seed})) }}\n    if card != own{seed} {{ Out.println(\"seed {seed} with {len}: {{card[..{all}]:?}} on the card, {{own{seed}[..{all}]:?}} on the processor\") }}\n");
        if tells {
            _ = write!(runs, "    Out.println(\"seed {seed}: {{card[..{all}]:?}}\")\n");
        }
    }
    text += &format!("fn main()\n    needs Foreign, Out, Alloc\n{{\n    let gpu = Gpu.open() else {{\n        Out.println(\"skipped: this machine has no GPU\")\n        return\n    }}\n    defer gpu.close()\n{apart}{VALUES}    let from = gpu.buffer(values)\n    defer from.close()\n    var there = gpu.buffer(values)\n    defer there.close()\n    var card = [0u32; 256]\n{runs}}}\n");
    if near { text } else { format!("@trusted\n\n{text}") }
}

pub fn page(first: u64, count: u64, near: bool) -> String {
    let mut text = String::from("use std.shader\nuse std.shader.{Group, Scatter}\nuse gpu.web.{Buffer, Gpu, GpuError, compute}\n\n@inline\nfn either(first: bool, a: u32, b: u32) -> u32 { if first { a } else { b } }\n\n");
    let mut runs = String::new();
    for seed in first..first + count {
        let (kernel, n) = kernel(seed, false);
        text += &kernel;
        text += "\n";
        let (all, len) = (n * 3, length(seed, n));
        _ = write!(runs, "    there.write([0u32; 256])\n    compute(|mut pass| pass.run(made{seed}.times({all}, values, values[..{len}], mut there)))\n    there.read(mut card)?\n    var own{seed} = [0u32; 256]\n    for i in 0u32..3 {{ made{seed}(Group.of(i, {all}), values, values[..{len}], Scatter.into(mut own{seed})) }}\n    if card != own{seed} {{ Out.println(\"seed {seed} with {len}: {{card[..{all}]:?}} on the card, {{own{seed}[..{all}]:?}} on the processor\") }}\n");
    }
    let apart = if near { "" } else { "    shader.keeps_near(0, 0)\n" };
    text += &format!("fn main()\n    needs Gpu, Io, Alloc, Out\n    fails GpuError\n{{\n    Gpu.open()?\n{apart}{VALUES}    var there = Buffer.storage(values)\n    defer there.destroy()\n    var card = [0u32; 256]\n{runs}    Out.println(\"done\")\n}}\n");
    if near { text } else { format!("@trusted\n\n{text}") }
}
