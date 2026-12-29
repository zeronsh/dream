use bumpalo::Bump;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::io::Write;
use std::time::Instant;

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn roll(&mut self, sides: u64) -> u64 {
        (self.next() >> 33) % sides
    }
}

#[derive(Clone, Copy)]
enum Op { Movi, Mov, Jeqi, Andi, Jz, Muli, Addi, Jmp, Shri, Jlt, Xor, Add, Halt }

#[derive(Clone, Copy)]
struct Ins(Op, u8, u8, i8);

use Op::*;
const CODE: [Ins; 16] = [
    Ins(Movi, 1, 1, 0), Ins(Mov, 2, 1, 0), Ins(Jeqi, 2, 1, 9), Ins(Andi, 3, 2, 1), Ins(Jz, 3, 0, 3), Ins(Muli, 2, 2, 3),
    Ins(Addi, 2, 2, 1), Ins(Jmp, 0, 0, 1), Ins(Shri, 2, 2, 1), Ins(Addi, 4, 4, 1), Ins(Xor, 5, 5, 2), Ins(Jmp, 0, 0, -10),
    Ins(Addi, 1, 1, 1), Ins(Add, 6, 6, 5), Ins(Jlt, 1, 0, -14), Ins(Halt, 0, 0, 0),
];

#[inline(never)]
fn run_code(code: &[Ins], limit: u64) -> u64 {
    let mut r = [0u64; 256];
    r[0] = limit;
    let mut at = 0usize;
    loop {
        let Ins(op, a, b, c) = code[at];
        at += 1;
        let (a, b, far, low) = (a as usize, b as usize, c as isize, c as u8 as u64);
        match op {
            Movi => r[a] = b as u64,
            Mov => r[a] = r[b],
            Jeqi => if r[a] == b as u64 { at = at.wrapping_add_signed(far) },
            Andi => r[a] = r[b] & low,
            Jz => if r[a] == 0 { at = at.wrapping_add_signed(far) },
            Muli => r[a] = r[b].wrapping_mul(low),
            Addi => r[a] = r[b].wrapping_add(low),
            Jmp => at = at.wrapping_add_signed(far),
            Shri => r[a] = r[b] >> (low & 63),
            Jlt => if r[a] < r[b] { at = at.wrapping_add_signed(far) },
            Xor => r[a] = r[b] ^ r[c as u8 as usize],
            Add => r[a] = r[b].wrapping_add(r[c as u8 as usize]),
            Halt => return r[4] ^ r[6],
        }
    }
}

fn action(kind: u64, a: u64) -> Box<dyn Fn(u64) -> u64> {
    match kind {
        0 => Box::new(move |x| x.wrapping_add(a)),
        1 => Box::new(move |x| x ^ a),
        2 => Box::new(move |x| x.wrapping_mul(a | 1)),
        _ => Box::new(move |x| x.wrapping_sub(a).rotate_left(7)),
    }
}

fn callbacks() -> u64 {
    let mut dice = Dice(9);
    let table: Vec<_> = (0..64).map(|i| action(i % 4, dice.next())).collect();
    (0..20_000_000u64).fold(1, |x: u64, i| table[(x >> 58) as usize](x).wrapping_add(i))
}

enum Shape { Circle(u32), Square(u32), Rect { w: u32, h: u32 }, Triangle { base: u32, height: u32 } }

impl Shape {
    fn area(&self) -> u64 {
        match *self {
            Shape::Circle(r) => 3 * r as u64 * r as u64,
            Shape::Square(a) => a as u64 * a as u64,
            Shape::Rect { w, h } => w as u64 * h as u64,
            Shape::Triangle { base, height } => base as u64 * height as u64 / 2,
        }
    }
}

fn shapes() -> u64 {
    let mut dice = Dice(4);
    let all: Vec<Shape> = (0..1_000_000)
        .map(|_| {
            let (kind, w, h) = (dice.roll(4), dice.roll(100) as u32 + 1, dice.roll(100) as u32 + 1);
            match kind {
                0 => Shape::Circle(w),
                1 => Shape::Square(w),
                2 => Shape::Rect { w, h },
                _ => Shape::Triangle { base: w, height: h },
            }
        })
        .collect();
    let mut total = 0u64;
    for round in 0..20 {
        for s in &all {
            total = total.wrapping_add(s.area() ^ round);
        }
    }
    total
}

struct Node { key: u64, value: u64, left: Option<Box<Node>>, right: Option<Box<Node>> }

fn tree() -> u64 {
    let mut dice = Dice(11);
    let mut root = Some(Box::new(Node { key: 1 << 63, value: 0, left: None, right: None }));
    for i in 0..300_000 {
        let key = dice.next();
        let mut at = &mut root;
        while at.as_ref().is_some_and(|n| n.key != key) {
            let n = at.as_mut().unwrap();
            at = if key < n.key { &mut n.left } else { &mut n.right };
        }
        if at.is_none() {
            *at = Some(Box::new(Node { key, value: i, left: None, right: None }));
        }
    }
    dice.0 = 11;
    let mut sum = 0u64;
    for round in 0..600_000 {
        let key = dice.next() ^ (round & 1);
        let mut at = &root;
        while let Some(n) = at {
            if n.key == key {
                sum = sum.wrapping_add(n.value);
                break;
            }
            at = if key < n.key { &n.left } else { &n.right };
        }
    }
    std::mem::forget(root);
    sum
}

enum Expr<'a> { Number(u64), Pair(u64, &'a Expr<'a>, &'a Expr<'a>) }

fn grow<'a>(bump: &'a Bump, dice: &mut Dice, depth: usize) -> &'a Expr<'a> {
    let bits = dice.next() >> 40;
    if depth == 0 {
        return bump.alloc(Expr::Number(bits));
    }
    let left = grow(bump, dice, depth - 1);
    let right = grow(bump, dice, depth - 1);
    bump.alloc(Expr::Pair(1 + bits % 3, left, right))
}

fn eval(e: &Expr) -> u64 {
    match *e {
        Expr::Number(n) => n,
        Expr::Pair(kind, left, right) => {
            let (a, b) = (eval(left), eval(right));
            match kind {
                1 => a.wrapping_add(b),
                2 => a.wrapping_mul(b),
                _ => a ^ b,
            }
        }
    }
}

fn arena() -> u64 {
    let (mut dice, mut bump, mut sum) = (Dice(5), Bump::with_capacity(1 << 20), 0u64);
    for _ in 0..100 {
        sum = sum.wrapping_add(eval(grow(&bump, &mut dice, 14)));
        bump.reset();
    }
    sum
}

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Cell { left: u32, right: u32, marked: bool, live: bool }

struct Memory { cells: Vec<Cell>, free: Vec<u32>, stack: Vec<u32>, collected: u64 }

impl Memory {
    fn reach(&mut self, at: u32) {
        if at == NONE || self.cells[at as usize].marked { return }
        self.cells[at as usize].marked = true;
        self.stack.push(at);
    }
    #[inline(never)]
    fn collect(&mut self, roots: &[u32]) {
        for &r in roots {
            self.reach(r);
        }
        while let Some(at) = self.stack.pop() {
            let c = self.cells[at as usize];
            self.reach(c.left);
            self.reach(c.right);
        }
        for (i, c) in self.cells.iter_mut().enumerate() {
            if c.marked {
                c.marked = false;
            } else {
                if c.live {
                    self.collected += 1;
                    c.live = false;
                }
                self.free.push(i as u32);
            }
        }
    }
}

fn collector() -> u64 {
    let empty = Cell { left: NONE, right: NONE, marked: false, live: false };
    let mut memory = Memory { cells: vec![empty; 200_000], free: Vec::with_capacity(200_000), stack: Vec::with_capacity(200_000), collected: 0 };
    let mut roots = vec![NONE; 1000];
    let mut dice = Dice(6);
    for _ in 0..5_000_000 {
        let at = memory.free.pop().unwrap_or_else(|| {
            memory.collect(&roots);
            memory.free.pop().unwrap()
        });
        let left = roots[dice.roll(1000) as usize];
        let right = if dice.roll(4) == 0 { roots[dice.roll(1000) as usize] } else { NONE };
        memory.cells[at as usize] = Cell { left: if dice.roll(16) == 0 { NONE } else { left }, right, marked: false, live: true };
        roots[dice.roll(1000) as usize] = at;
        if dice.roll(3) == 0 {
            roots[dice.roll(1000) as usize] = NONE;
        }
    }
    memory.collected
}

#[derive(Default)]
struct World { x: Vec<f32>, y: Vec<f32>, vx: Vec<f32>, vy: Vec<f32>, id: Vec<u32> }

impl World {
    fn spawn(&mut self, dice: &mut Dice, id: u32) {
        self.x.push(dice.roll(1000) as f32);
        self.y.push(dice.roll(1000) as f32);
        self.vx.push((dice.roll(64) as f32 - 32.0) / 16.0);
        self.vy.push((dice.roll(64) as f32 - 32.0) / 16.0);
        self.id.push(id);
    }
}

fn bounce(at: &mut [f32], speed: &mut [f32]) {
    for (at, speed) in at.iter_mut().zip(speed) {
        let p = *at + *speed;
        *speed = if p < 0.0 || p > 1000.0 { -*speed } else { *speed };
        *at = p;
    }
}

fn entities() -> u64 {
    let (mut w, mut dice) = (World::default(), Dice(8));
    (0..100_000).for_each(|i| w.spawn(&mut dice, i));
    let mut next = 100_000;
    for _ in 0..1000 {
        bounce(&mut w.x, &mut w.vx);
        bounce(&mut w.y, &mut w.vy);
        for _ in 0..100 {
            let at = dice.roll(w.id.len() as u64) as usize;
            w.x.swap_remove(at);
            w.y.swap_remove(at);
            w.vx.swap_remove(at);
            w.vy.swap_remove(at);
            w.id.swap_remove(at);
            w.spawn(&mut dice, next);
            next += 1;
        }
    }
    (0..w.id.len()).fold(0u64, |sum, i| sum.wrapping_add(((w.x[i] + 2000.0) as u64).wrapping_mul(w.id[i] as u64)).wrapping_add((w.y[i] + 2000.0) as u64))
}

fn write_sum(out: &mut Vec<u8>, dice: &mut Dice, depth: usize) {
    if depth == 0 || dice.roll(8) == 0 {
        write!(out, "{}", dice.roll(100000)).unwrap();
        return;
    }
    out.push(b'(');
    write_sum(out, dice, depth - 1);
    out.extend([b' ', b"+-*"[dice.roll(3) as usize], b' ']);
    write_sum(out, dice, depth - 1);
    out.push(b')');
}

struct Reader<'a> { text: &'a [u8], at: usize }

impl Reader<'_> {
    fn peek(&self) -> u8 {
        self.text.get(self.at).copied().unwrap_or(0)
    }
    fn blank(&mut self) {
        while self.peek() == b' ' {
            self.at += 1;
        }
    }
    fn sum(&mut self) -> u64 {
        let mut a = self.product();
        loop {
            self.blank();
            match self.peek() {
                b'+' => { self.at += 1; a = a.wrapping_add(self.product()) }
                b'-' => { self.at += 1; a = a.wrapping_sub(self.product()) }
                _ => return a,
            }
        }
    }
    fn product(&mut self) -> u64 {
        let mut a = self.atom();
        loop {
            self.blank();
            if self.peek() != b'*' { return a }
            self.at += 1;
            a = a.wrapping_mul(self.atom());
        }
    }
    fn atom(&mut self) -> u64 {
        self.blank();
        if self.peek() == b'(' {
            self.at += 1;
            let a = self.sum();
            self.blank();
            self.at += 1;
            return a;
        }
        let mut n = 0u64;
        while self.peek().is_ascii_digit() {
            n = n.wrapping_mul(10).wrapping_add((self.peek() - b'0') as u64);
            self.at += 1;
        }
        n
    }
}

fn parser(from: &mut Instant) -> u64 {
    let (mut text, mut dice) = (Vec::new(), Dice(3));
    for _ in 0..40 {
        write_sum(&mut text, &mut dice, 14);
        text.push(b'+');
    }
    text.push(b'0');
    *from = Instant::now();
    (0..10).fold(0u64, |sum, _| sum.wrapping_mul(31).wrapping_add(Reader { text: &text, at: 0 }.sum()))
}

#[derive(Clone, Copy)]
enum Where { Plain, Quoted, Closing }

struct Rows { now: Where, column: usize, number: u64, total: u64, fields: u64, rows: u64 }

impl Rows {
    fn end_field(&mut self) {
        if self.column == 2 {
            self.total = self.total.wrapping_add(self.number);
        }
        self.number = 0;
        self.fields += 1;
        self.column += 1;
    }
    fn feed(&mut self, piece: &[u8]) {
        for &b in piece {
            match (self.now, b) {
                (Where::Quoted, b'"') => self.now = Where::Closing,
                (Where::Quoted, _) => {}
                (_, b'"') => self.now = Where::Quoted,
                (_, b',') => { self.end_field(); self.now = Where::Plain }
                (_, b'\n') => {
                    self.end_field();
                    self.column = 0;
                    self.rows += 1;
                    self.now = Where::Plain;
                }
                _ => if self.column == 2 { self.number = self.number.wrapping_mul(10).wrapping_add(b.wrapping_sub(b'0') as u64) },
            }
        }
    }
}

fn stream(from: &mut Instant) -> u64 {
    let (mut text, mut dice) = (Vec::new(), Dice(2));
    while text.len() < 16_000_000 {
        writeln!(text, "name{},\"a, \"\"quoted\"\" one {}\",{},{}", dice.roll(1000), dice.roll(100000), dice.roll(1000000), dice.roll(10)).unwrap();
    }
    *from = Instant::now();
    let mut rows = Rows { now: Where::Plain, column: 0, number: 0, total: 0, fields: 0, rows: 0 };
    for _ in 0..4 {
        text.chunks(65536).for_each(|piece| rows.feed(piece));
    }
    rows.total.wrapping_add(rows.fields * 1000).wrapping_add(rows.rows)
}

type Bounds = [f32; 4];

#[inline(never)]
fn placed(m: [f32; 6], b: Bounds) -> Bounds {
    let (x, y, w, h) = (m[0] * b[0] + m[2] * b[1] + m[4], m[1] * b[0] + m[3] * b[1] + m[5], b[2] - b[0], b[3] - b[1]);
    let (ax, bx, ay, by) = (m[0] * w, m[2] * h, m[1] * w, m[3] * h);
    [x + ax.min(0.0) + bx.min(0.0), y + ay.min(0.0) + by.min(0.0), x + ax.max(0.0) + bx.max(0.0), y + ay.max(0.0) + by.max(0.0)]
}

#[inline(never)]
fn common(a: Bounds, b: Bounds) -> Option<Bounds> {
    let r = [a[0].max(b[0]), a[1].max(b[1]), a[2].min(b[2]), a[3].min(b[3])];
    (r[0] < r[2] && r[1] < r[3]).then_some(r)
}

fn boxes() -> u64 {
    let mut dice = Dice(21);
    let all: Vec<Bounds> = (0..20_000)
        .map(|_| {
            let (x, y) = (dice.roll(1000) as f32, dice.roll(1000) as f32);
            [x, y, x + (dice.roll(100) + 1) as f32, y + (dice.roll(100) + 1) as f32]
        })
        .collect();
    let mut total = 0u64;
    for round in 0..200u64 {
        let turn = [0.5, 0.25, -0.125, 0.75, (round & 31) as f32, 2.0];
        let window = [100.0, 100.0, 500.0, 500.0 + round as f32];
        let mut area = 0.0;
        for b in &all {
            if let Some(r) = common(placed(turn, *b), window) {
                area += (r[2] - r[0]) as f64 * (r[3] - r[1]) as f64;
            }
        }
        total = total.wrapping_add((area * 64.0) as u64 ^ round);
    }
    total
}

fn events() -> u64 {
    let (mut timers, mut dice) = (BinaryHeap::new(), Dice(12));
    for id in 0..10_000u64 {
        timers.push(Reverse((dice.roll(1000), id)));
    }
    let (mut count, mut sum) = (0u64, 0u64);
    for _ in 0..3_000_000 {
        let mut first = timers.peek_mut().unwrap();
        let Reverse((at, id)) = *first;
        let wait = match id % 3 {
            0 => { count += 1; dice.roll(1000) + 1 }
            1 => { sum = sum.wrapping_add(at); dice.roll(100) + 1 }
            _ => { sum ^= at.wrapping_mul(id); dice.roll(5000) + 1 }
        };
        *first = Reverse((at + wait, id));
    }
    sum.wrapping_add(count)
}

fn main() {
    let what = std::env::args().nth(1).unwrap_or_default();
    let mut from = Instant::now();
    let sum = match what.as_str() {
        "interpreter" => run_code(&CODE, 100_000),
        "callbacks" => callbacks(),
        "shapes" => shapes(),
        "tree" => tree(),
        "arena" => arena(),
        "collector" => collector(),
        "entities" => entities(),
        "parser" => parser(&mut from),
        "stream" => stream(&mut from),
        "boxes" => boxes(),
        _ => events(),
    };
    println!("{what} {:.3} ms", from.elapsed().as_nanos() as f64 / 1e6);
    eprintln!("{sum}");
}
