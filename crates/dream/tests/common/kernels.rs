use super::groups::{Dice, kernel as of_groups, seen};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq)]
pub enum Place {
    Reference,
    System(&'static str),
    Page,
}

pub struct Maker<'d> {
    pub dice: &'d mut Dice,
    pub text: String,
    depth: usize,
    names: usize,
    changed: Vec<Vec<String>>,
    kept: Vec<Vec<String>>,
    loops: usize,
    helpers: usize,
    seed: u64,
    is_kernel: bool,
    leaves: Vec<String>,
    left: usize,
}

const SHARED: [&str; 8] = ["add", "xor", "or", "and", "lower_to", "raise_to", "sub", "add"];

impl<'d> Maker<'d> {
    pub fn for_a_picture(dice: &'d mut Dice, seed: u64, helpers: usize, changed: &[&str], kept: &[String], leaves: Vec<String>) -> Maker<'d> {
        let changed = changed.iter().map(|n| n.to_string()).collect();
        Maker { dice, text: String::new(), depth: 1, names: 0, changed: vec![changed], kept: vec![kept.to_vec()], loops: 0, helpers, seed, is_kernel: false, leaves, left: 0 }
    }
    pub fn statements(&mut self, count: usize) {
        self.left = count;
        while self.left > 0 {
            self.statement();
        }
    }
    fn name(&mut self, kind: &str) -> String {
        self.names += 1;
        format!("{kind}{}", self.names)
    }
    pub fn line(&mut self, text: &str) {
        _ = writeln!(self.text, "{}{text}", "    ".repeat(self.depth));
    }
    fn number(&mut self) -> String {
        match self.dice.below(5) {
            0 => format!("{}u32", self.dice.below(4)),
            1 | 2 => format!("{}u32", self.dice.below(70)),
            3 => "u32.MAX".into(),
            _ => format!("{}u32", self.dice.next() as u32),
        }
    }
    pub fn value(&mut self, depth: usize) -> String {
        if depth == 0 || self.dice.one_in(5) {
            let all: Vec<String> = self.changed.iter().chain(&self.kept).flatten().cloned().collect();
            return if all.is_empty() || self.dice.one_in(5) { self.number() } else { self.dice.of(&all).clone() };
        }
        let d = depth - 1;
        match self.dice.below(15) {
            0 | 1 => format!("values[({} % 256) as usize]", self.value(d)),
            2 | 3 => {
                let (x, y) = (self.value(d), self.value(d));
                seen(self.dice, &format!("({x})"), &format!("({y})"))
            }
            4 => {
                let (c, a, b) = (self.condition(d), self.value(d), self.value(d));
                format!("(if {c} {{ {a} }} else {{ {b} }})")
            }
            5 => format!("({} {} {})", self.value(d), self.dice.of(&[">>", "<<"]), self.dice.below(32)),
            6 => format!("({} {} {})", self.value(d), self.dice.of(&["/", "%"]), 1 + self.dice.below(9)),
            7 if self.helpers > 0 => {
                let (n, a, b) = (self.dice.below(self.helpers), self.value(d), self.value(d));
                format!("help{}_{n}AT({a}, {b}, values, small, tall, numbers)", self.seed)
            }
            8 => {
                let (a, b) = (self.value(d), self.value(d));
                match self.dice.below(4) {
                    0 => format!("({a}).count_ones()"),
                    1 => format!("({a}).max({b})"),
                    2 => format!("({a} as i32).min({b} as i32) as u32"),
                    _ => format!("(({a} % 5000) as f32 * 0.5 + ({b} % 300) as f32) as u32"),
                }
            }
            _ => {
                let op = *self.dice.of(&["+%", "-%", "*%", "^", "&", "|"]);
                format!("({} {op} {})", self.value(d), self.value(d))
            }
        }
    }
    pub fn condition(&mut self, depth: usize) -> String {
        let (a, b) = (self.value(depth), self.value(depth.min(1)));
        match self.dice.below(6) {
            0 => format!("({a}) & {} != 0", 1 << self.dice.below(5)),
            1 | 2 => format!("({a}) % 3 == {}", self.dice.below(3)),
            3 => {
                let (join, c) = (*self.dice.of(&["&&", "||"]), self.value(depth.min(1)));
                format!("(({a}) % 2 == 0 {join} ({b}) % 4 > ({c}) % 4)")
            }
            _ => format!("({a}) {} ({b})", self.dice.of(&["<", ">=", "!="])),
        }
    }
    fn leave(&mut self) {
        let value = self.value(2);
        if !self.leaves.is_empty() {
            let how = self.dice.of(&self.leaves).replace("VALUE", &value);
            return self.line(&how);
        }
        if !self.is_kernel {
            return self.line(&format!("return {value}"));
        }
        if !self.dice.one_in(4) {
            self.line(&format!("here = here *% 31 +% {value}"));
        }
        self.line("return");
    }
    fn block(&mut self, statements: usize, ends: bool) {
        self.changed.push(vec![]);
        self.kept.push(vec![]);
        self.depth += 1;
        for _ in 0..statements {
            self.statement();
        }
        if ends {
            match self.dice.below(4) {
                0 if self.loops > 0 => self.line("break"),
                1 if self.loops > 0 => self.line("continue"),
                _ => self.leave(),
            }
        } else {
            let all: Vec<String> = self.changed.last().unwrap().iter().chain(self.kept.last().unwrap()).cloned().collect();
            let outer: Vec<String> = self.changed[..self.changed.len() - 1].iter().flatten().cloned().collect();
            if !all.is_empty() && !outer.is_empty() {
                let (to, from) = (self.dice.of(&outer).clone(), self.dice.of(&all).clone());
                self.line(&format!("{to} = {to} *% 7 ^ {from}"));
            }
        }
        self.depth -= 1;
        self.changed.pop();
        self.kept.pop();
    }
    fn branch(&mut self) {
        let when = self.condition(2);
        self.line(&format!("if {when} {{"));
        let (many, ends) = (self.dice.below(3), self.dice.one_in(2));
        self.block(many + usize::from(!ends), ends);
        if self.dice.one_in(2) {
            self.line("} else {");
            let (many, ends) = (self.dice.below(3), self.dice.one_in(4));
            self.block(many + usize::from(!ends), ends);
        }
        self.line("}");
    }
    fn statement(&mut self) {
        if self.left == 0 {
            return;
        }
        self.left -= 1;
        let deep = self.depth > 4;
        match self.dice.below(20) {
            0..=2 => {
                let (name, value) = (self.name("v"), self.value(3));
                self.line(&format!("var {name}: u32 = {value}"));
                self.changed.last_mut().unwrap().push(name);
            }
            3 => {
                let (name, value) = (self.name("k"), self.value(3));
                self.line(&format!("let {name}: u32 = {value}"));
                self.kept.last_mut().unwrap().push(name);
            }
            4..=6 => {
                let all: Vec<String> = self.changed.iter().flatten().cloned().collect();
                if !all.is_empty() {
                    let (name, value) = (self.dice.of(&all).clone(), self.value(3));
                    let how = *self.dice.of(&["", "+% ", "^ ", "*% 31 +% "]);
                    self.line(&if how.is_empty() { format!("{name} = {value}") } else { format!("{name} = {name} {how}{value}") });
                }
            }
            7..=9 if self.is_kernel => {
                let (k, which, value) = (self.dice.below(SHARED.len()), self.value(1), self.value(2));
                self.line(&format!("sums.at((({which}) % 2 + {}) as usize).{}({value}, Relaxed)", k * 2, SHARED[k]));
            }
            10 if self.is_kernel => {
                let (name, value) = (self.name("k"), self.value(2));
                let how = *self.dice.of(&["add", "sub", "xor", "or", "and", "swap", "raise_to", "lower_to"]);
                self.line(&format!("let {name}: u32 = sums.at((16 + at.index) as usize).{how}({value}, Relaxed)"));
                self.kept.last_mut().unwrap().push(name);
            }
            11..=14 if !deep => self.branch(),
            15 | 16 if !deep && self.loops < 2 => {
                self.loops += 1;
                let (name, times) = (self.name("turn") + "_", 1 + self.dice.below(5));
                self.kept.push(vec![name.clone()]);
                let many = 1 + self.dice.below(4);
                if self.dice.one_in(2) {
                    self.line(&format!("for {name} in 0u32..{times} {{"));
                } else {
                    let more = self.condition(1).replace(&name, "2u32");
                    self.line(&format!("var {name} = 0u32"));
                    self.line(&format!("while {name} < {times} && {more} {{"));
                    self.line(&format!("    {name} += 1"));
                }
                self.block(many, false);
                self.line("}");
                self.kept.pop();
                self.loops -= 1;
            }
            17 if !deep => {
                let value = self.value(2);
                self.line(&format!("match ({value}) % 4 {{"));
                self.depth += 1;
                for arm in ["0", "1 | 2", "_"] {
                    self.line(&format!("{arm} => {{"));
                    let (many, ends) = (self.dice.below(2), self.dice.one_in(3));
                    self.block(many + usize::from(!ends), ends);
                    self.line("}");
                }
                self.depth -= 1;
                self.line("}");
            }
            18 => {
                let (name, room) = (self.name("k"), self.name("r"));
                let all: Vec<String> = (0..4).map(|_| self.value(1)).collect();
                self.line(&format!("var {room} = [{}]", all.iter().map(|v| format!("({v}) *% 1u32")).collect::<Vec<_>>().join(", ")));
                let (to, value, from) = (self.value(1), self.value(2), self.value(1));
                self.line(&format!("{room}[(({to}) % 4) as usize] = {value}"));
                self.line(&format!("let {name}: u32 = {room}[(({from}) % 4) as usize]"));
                self.kept.last_mut().unwrap().push(name);
            }
            _ if !deep && self.dice.one_in(2) => {
                let (name, a, when, b) = (self.name("k"), self.value(2), self.condition(1), self.value(1));
                self.line(&format!("let Some({name}) = only({a}, {when}) else {{"));
                self.block(0, true);
                self.line("}");
                self.line(&format!("let {name} = {name} ^ {b}"));
                self.kept.last_mut().unwrap().push(name);
            }
            _ => {}
        }
    }
}

pub const GIVEN: &str = "values: [u32], small: PICTURE, tall: PICTURE, numbers: NUMBERS";

pub fn helpers_of(dice: &mut Dice, seed: u64, text: &mut String) -> usize {
    let helpers = dice.below(3);
    for n in 0..helpers {
        let left = 6 + dice.below(8);
        let mut m = Maker { dice, text: String::new(), depth: 1, names: 0, changed: vec![vec![]], kept: vec![vec!["a".into(), "b".into()]], loops: 0, helpers: n, seed, is_kernel: false, leaves: vec![], left };
        while m.left > 0 {
            m.statement();
        }
        let last = m.value(2);
        *text += &format!("fn help{seed}_{n}AT(a: u32, b: u32, {GIVEN}) -> u32 {{\n{}    {last}\n}}\n", m.text);
    }
    helpers
}

fn of_lanes(seed: u64) -> (String, usize) {
    let mut dice = Dice(seed.wrapping_mul(0x9876_5432_1fed_cba9));
    let group = *dice.of(&[1, 7, 16, 64]);
    let mut text = String::new();
    let helpers = helpers_of(&mut dice, seed, &mut text);
    let left = 10 + dice.below(25);
    let mut m = Maker { dice: &mut dice, text: String::new(), depth: 1, names: 0, changed: vec![vec!["here".into()]], kept: vec![vec!["at.index".into()]], loops: 0, helpers, seed, is_kernel: true, leaves: vec![], left };
    m.line("here = at.index *% 2654435769");
    while m.left > 0 {
        m.statement();
    }
    let last = m.value(3);
    text += &format!("KERNEL({group})\nfn made{seed}AT(at: At, mut here: u32, {GIVEN}, sums: Atomics<u32>) {{\n{}    here = here ^ {last}\n}}\n", m.text);
    (text, 150)
}

const COMMON: &str = "
fn only(a: u32, is_there: bool) -> u32? { if is_there { Some(a) } else { None } }

@inline
fn either(first: bool, a: u32, b: u32) -> u32 { if first { a } else { b } }

fn filled(x: u32, y: u32) -> [u32; 4] { [x *% 2654435769 ^ y, y, x + y * 6, u32.MAX - x] }

fn text_here(p: Listed, x: u32, y: u32) -> u32 {
    if x < p.wide && y < p.high { p.all[(y * p.wide + x) as usize] } else { 0 }
}
fn near_here(p: Listed, x: u32, y: u32) -> u32 { text_here(p, x.min(p.wide - 1), y.min(p.high - 1)) }
fn around_here(p: Listed, x: u32, y: u32, part: u32) -> u32 {
    let of = |x: u32, y: u32| text_here(p, x, y) >> part * 8 & 255
    of(x, y + 1) | of(x + 1, y + 1) << 8 | of(x + 1, y) << 16 | of(x, y) << 24
}
fn size_here(p: Listed) -> u32 { p.wide * 100 + p.high }
fn whole_here(_n: u32, x: u32, y: u32, part: u32) -> u32 { if x < 6 && y < 4 { filled(x, y)[part as usize] } else { 0 } }
fn wholes_here(_n: u32, x: u32, y: u32) -> u32 {
    filled(x, y + 1)[0] ^ filled(x + 1, y + 1)[0] *% 3 ^ filled(x + 1, y)[0] *% 5 ^ filled(x, y)[0] *% 7
}

struct Seen { one: u32 }

struct Listed { wide: u32, high: u32, all: [u32] }

fn colors(wide: u32, high: u32, more: u32) -> Vec<u32>
    needs Alloc
{
    var all: Vec<u32> = []
    for k in 0..wide * high { all.push((k +% more) *% 2246822519 ^ k >> 3) }
    all
}
fn hash(all: [u32]) -> u32 {
    var h = 7u32
    for x in all { h = (h ^ x) *% 16777619 ^ h >> 15 }
    h
}
fn mixed() -> [u32; 256] {
    var values = [0u32; 256]
    var x = 1u32
    for v in mut values {
        x = x *% 1664525 +% 1013904223
        v = x ^ x >> 13
    }
    values
}
";

const ON_CARD: &str = "
fn packed(c: [f32; 4]) -> u32 {
    (c[0] * 255.0 + 0.5) as u32 | ((c[1] * 255.0 + 0.5) as u32) << 8 | ((c[2] * 255.0 + 0.5) as u32) << 16 | ((c[3] * 255.0 + 0.5) as u32) << 24
}
fn text(p: Picture, x: u32, y: u32) -> u32 { packed(p.texel(x, y)) }
fn near(p: Picture, x: u32, y: u32) -> u32 {
    let size = p.size()
    packed(p.sample_nearest([(x as f32 + 0.5) / size[0] as f32, (y as f32 + 0.5) / size[1] as f32]))
}
@inline
fn around(p: Picture, x: u32, y: u32, part: u32) -> u32 {
    let size = p.size()
    packed(p.gather([(x + 1) as f32 / size[0] as f32, (y + 1) as f32 / size[1] as f32], part))
}
fn size(p: Picture) -> u32 {
    let s = p.size()
    s[0] * 100 + s[1]
}
fn whole(n: Numbers, x: u32, y: u32, part: u32) -> u32 { n.texel(x, y)[part as usize] }
fn wholes(n: Numbers, x: u32, y: u32) -> u32 {
    let g = n.gather([(x + 1) as f32 / 6.0, (y + 1) as f32 / 4.0], 0)
    g[0] ^ g[1] *% 3 ^ g[2] *% 5 ^ g[3] *% 7
}

@shader.vertex
fn corner(c: Corner) -> Placed<Seen> {
    let at = [(c.vertex & 1) as f32, (c.vertex >> 1) as f32] * 2.0
    Placed { at: [at.x * 2.0 - 1.0, 1.0 - at.y * 2.0, 0.0, 1.0], seen: Seen { one: 1 } }
}
@shader.fragment
fn fills(_seen: Seen, at: Pixel) -> [u32; 4] { filled(at.x as u32, at.y as u32) }
";

fn there(text: &str) -> String {
    text.replace("AT(", "(").replace("KERNEL", "@shader.kernel").replace("PICTURE", "Picture").replace("NUMBERS", "Numbers")
}
fn all_seen_early(kernel: String, is_group: bool) -> String {
    let begins = "sums: Atomics<u32>) {\n";
    let seen = "if values[0] ^ textAT(small, 0, 0) ^ textAT(tall, 0, 0) ^ wholeAT(numbers, 0, 0, 0) ^ sums.at(0).load() == 0xdeadbeef { sums.at(1).store(1) }";
    let early = if is_group { format!("{begins}    group.run(|_k| {{\n        {seen}\n    }})\n") } else { format!("{begins}    {seen}\n") };
    kernel.replacen(begins, &early, 1)
}
fn here(text: &str) -> String {
    let kept: Vec<&str> = text.lines().filter(|l| !l.starts_with("KERNEL")).collect();
    (kept.join("\n") + "\n").replace("AT(", "_here(").replace("PICTURE", "Listed").replace("NUMBERS", "u32")
}

pub fn program(first: u64, count: u64, place: Place, near: bool) -> String {
    let mut text = String::new();
    let mut runs = String::new();
    for seed in first..first + count {
        let is_group = seed % 3 == 2;
        let (kernel, all, group) = if is_group {
            let (kernel, n) = of_groups(seed, true);
            (kernel, n * 3, n)
        } else {
            let (kernel, all) = of_lanes(seed);
            (kernel, all, 1)
        };
        text += &here(&kernel);
        if place != Place::Reference {
            let is_plain = matches!(place, Place::System("gpu.metal") | Place::Page);
            text += &there(&if is_plain { kernel } else { all_seen_early(kernel, is_group) });
        }
        text += "\n";
        let given = "values, listed_small, listed_tall, 0u32";
        _ = write!(runs, "    {{\n        var own = [0u32; {all}]\n        let counts = Atomics.new(272, 0u32)\n        for k in 0..272usize {{ counts.at(k).put(START[k % 16]) }}\n");
        _ = match is_group {
            true => writeln!(runs, "        for i in 0u32..3 {{ made{seed}_here(Group.of(i, {all}), {given}, Scatter.into(mut own), counts) }}"),
            false => writeln!(runs, "        for i in 0u32..{all} {{ made{seed}_here(At {{ index: i, count: {all} }}, mut own[i], {given}, counts) }}"),
        };
        runs += "        var kept = [0u32; 272]\n        for k in 0..272usize { kept[k] = counts.at(k).load() }\n";
        _ = writeln!(runs, "        Out.println(\"seed {seed}: {{hash(own)}} {{hash(kept)}}\")");
        if place != Place::Reference {
            let is_page = place == Place::Page;
            runs += "        var fresh = [0u32; 272]\n        for k in 0..272usize { fresh[k] = START[k % 16] }\n";
            let (buffer, close) = if is_page { ("Buffer.storage", "destroy") } else { ("gpu.buffer", "close") };
            _ = write!(runs, "        var there = {buffer}([0u32; {all}])\n        defer there.{close}()\n        var sums = {buffer}(fresh)\n        defer sums.{close}()\n");
            let from = if is_page { "values" } else { "from" };
            let run = match is_group {
                true => format!("made{seed}.times({all}, {from}, small, tall, numbers, mut there, mut sums)"),
                false => format!("made{seed}.with(mut there, {from}, small, tall, numbers, mut sums)"),
            };
            _ = write!(runs, "        var card = [0u32; {all}]\n");
            _ = match is_page {
                true => write!(runs, "        compute(|mut pass| pass.run({run}))\n        there.read(mut card)?\n        sums.read(mut fresh)?\n"),
                false => write!(runs, "        gpu.run({run})\n        gpu.read(there, mut card)\n        gpu.read(sums, mut fresh)\n"),
            };
            _ = writeln!(runs, "        for k in 0..{all}usize {{ if card[k] != own[k] {{\n            Out.println(\"seed {seed}: lane {{k}} is {{card[k]}} on the card, {{own[k]}} on the processor, group {group}\")\n            break\n        }} }}");
            _ = writeln!(runs, "        for k in 0..272usize {{ if fresh[k] != kept[k] {{\n            Out.println(\"seed {seed}: sum {{k}} is {{fresh[k]}} on the card, {{kept[k]}} on the processor\")\n            break\n        }} }}");
        }
        runs += "    }\n";
    }
    let start = "const START: [u32; 16] = [0, 0, 5, 9, 0, 1, u32.MAX, 0xfffffff0, u32.MAX, 0x7fffffff, 0, 3, 0, 9, 1, 2]\n";
    let listed = "    let values = mixed()\n    let (all_small, all_tall) = (colors(7, 5, 3), colors(3, 9, 77))\n    let listed_small = Listed { wide: 7, high: 5, all: all_small }\n    let listed_tall = Listed { wide: 3, high: 9, all: all_tall }\n";
    let order = if place == Place::Page { "x" } else { "x & 0xff00ff00 | x >> 16 & 255 | (x & 255) << 16" };
    let bytes = &format!("    var (bytes_small, bytes_tall): (Vec<u8>, Vec<u8>) = ([], [])\n    for x in all_small {{ bytes_small.extend(({order}).to_le_bytes()) }}\n    for x in all_tall {{ bytes_tall.extend(({order}).to_le_bytes()) }}\n");
    let apart = if near { "" } else { "    shader.keeps_near(0, 0)\n" };
    let marked = |t: String| if near { t } else { format!("@trusted\n\n{t}") };
    match place {
        Place::Reference => format!("use std.shader.{{At, Atomics, Group, Scatter}}\n\n{start}{COMMON}{text}fn main()\n    needs Out, Alloc\n{{\n{listed}{runs}    Out.println(\"done\")\n}}\n"),
        Place::System(package) => marked(format!("use std.c.Foreign\nuse std.shader\nuse std.shader.{{At, Atomics, Corner, Group, Numbers, Picture, Pixel, Placed, Scatter}}\nuse {package}.Gpu\n\n{start}{COMMON}{ON_CARD}{text}fn main()\n    needs Foreign, Out, Alloc\n{{\n    let gpu = Gpu.open() else {{\n        Out.println(\"skipped: this machine has no GPU\")\n        return\n    }}\n    defer gpu.close()\n{apart}{listed}{bytes}    let from = gpu.buffer(values)\n    defer from.close()\n    let small = gpu.texture(7, 5)\n    defer small.close()\n    small.write(0, 0, 7, 5, bytes_small)\n    let tall = gpu.texture(3, 9)\n    defer tall.close()\n    tall.write(0, 0, 3, 9, bytes_tall)\n    let numbers = gpu.texture(6, 4, Numbers)\n    defer numbers.close()\n    gpu.draw(numbers, corner.with(), fills.with(), 3)\n{runs}    Out.println(\"done\")\n}}\n")),
        Place::Page => marked(format!("use std.shader\nuse std.shader.{{At, Atomics, Corner, Group, Numbers, Picture, Pixel, Placed, Scatter}}\nuse gpu.web.{{Buffer, Gpu, GpuError, Texture, compute, draw_into}}\n\n{start}{COMMON}{ON_CARD}{text}fn main()\n    needs Gpu, Io, Alloc, Out\n    fails GpuError\n{{\n    Gpu.open()?\n{apart}{listed}{bytes}    let small = Texture.of_pixels(7, 5, bytes_small)\n    defer small.destroy()\n    let tall = Texture.of_pixels(3, 9, bytes_tall)\n    defer tall.destroy()\n    let numbers = Texture.new(6, 4, Numbers)\n    defer numbers.destroy()\n    draw_into(numbers, None, |mut pass| pass.paint(corner.with(), fills.with(), 3))\n{runs}    Out.println(\"done\")\n}}\n")),
    }
}
