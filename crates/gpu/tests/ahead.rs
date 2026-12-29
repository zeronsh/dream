use dream_gpu::{choose_among_few, done_early, simplified, simplified_in_groups};
use dream_interp::rng::Rng;
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::*;

const GIVEN: usize = 8;
const INPUTS: u64 = 16;
const FUEL: u64 = 200_000;
const LIMITS: Limits = Limits { fuel: FUEL, memory: 1 << 20, depth: 8, stack: 1 << 16 };

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Statements,
    Nests,
    Groups,
}

const LANE: u32 = 4;
const GROUP: u32 = 5;

fn lanes_of(seed: u64) -> u32 {
    [256, 64, 8, 4, 2, 16, 3, 5][seed as usize % 8]
}

struct Made<'a, 'f> {
    r: &'a mut Rng,
    b: Builder<'f>,
    pool: Vec<Value>,
    given: Vec<Value>,
    data: Value,
    out: Value,
    sum: Slot,
    few: Slot,
    words: u32,
    left: u32,
}

impl Made<'_, '_> {
    fn one_of<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.r.below(all.len())]
    }
    fn chance(&mut self, of: usize) -> bool {
        self.r.below(of) == 0
    }
    fn int(&mut self, k: i64) -> Value {
        self.b.iconst(Type::I32, k)
    }
    fn leaf(&mut self) -> Value {
        match self.r.below(8) {
            0 => {
                let k = self.one_of(&[0, 1, 2, 3, 7, 8, 16, -1, i32::MAX as i64, i32::MIN as i64]);
                self.int(k)
            }
            1 if self.chance(4) => {
                let all = self.given.clone();
                let (x, y) = (self.one_of(&all), self.pool[self.r.below(self.pool.len())]);
                let cond = self.b.cmp(Cc::Ult, y, x);
                let [one, other, more] = [(); 3].map(|_| {
                    let k = self.one_of(&[0, 1, 2, 3, 5, -1, -3, i32::MAX as i64, i32::MIN as i64]);
                    self.int(k)
                });
                let which = self.b.ins(Inst::Select(cond, one, other));
                self.b.bin(BinOp::Add, which, more)
            }
            1 | 2 => {
                let all = self.given.clone();
                self.one_of(&all)
            }
            _ => {
                let near = self.pool.len().saturating_sub(6);
                let all = if self.chance(3) { self.pool.clone() } else { self.pool[near..].to_vec() };
                self.one_of(&all)
            }
        }
    }
    fn small(&mut self) -> Value {
        if self.chance(3) {
            let k = self.r.below(7) as i64;
            return self.int(k);
        }
        let all = self.given[1..].to_vec();
        let v = self.one_of(&all);
        if self.chance(3) {
            return v;
        }
        let k = self.r.below(9) as i64;
        let most = self.int(k);
        self.b.bin(BinOp::UMin, v, most)
    }
    fn expr(&mut self, depth: u32) -> Value {
        use BinOp::*;
        if depth == 0 || self.chance(4) {
            return self.leaf();
        }
        let x = self.expr(depth - 1);
        let v = match self.r.below(18) {
            16 | 17 => self.cell(x),
            0..=5 => {
                let y = self.expr(depth - 1);
                let op = self.one_of(&[CkOp::UAdd, CkOp::UAdd, CkOp::USub, CkOp::UMul, CkOp::SAdd, CkOp::SSub, CkOp::SMul]);
                self.b.ins(Inst::Ck(op, x, y))
            }
            6 | 7 => {
                let y = self.leaf();
                let op = self.one_of(&[Add, Sub, Mul, UMin, UMax, SMin, SMax, Xor, Or]);
                self.b.bin(op, x, y)
            }
            8 | 9 => {
                let y = self.leaf();
                let zero = self.int(0);
                let fits = self.b.cmp(Cc::Ne, y, zero);
                self.b.emit(Inst::Check(fits, TrapCode::DivZero));
                let op = self.one_of(&[UDiv, URem, URem]);
                self.b.bin(op, x, y)
            }
            10 => {
                let k = self.one_of(&[1, 2, 5, 16]);
                let y = self.int(k);
                let op = self.one_of(&[Shl, LShr, AShr, And, SRem, SDiv]);
                self.b.bin(op, x, y)
            }
            11 | 12 => {
                let c = self.cond();
                let (p, q) = (self.leaf(), x);
                self.b.ins(Inst::Select(c, p, q))
            }
            _ => self.read(x),
        };
        self.pool.push(v);
        v
    }
    fn mask(&mut self) -> (Value, Value) {
        let v = self.small();
        let most = self.int(3);
        let bits = self.b.bin(BinOp::And, v, most);
        let one = self.int(1);
        let end = self.b.bin(BinOp::Shl, one, bits);
        let mask = if self.chance(4) { self.small() } else { self.b.bin(BinOp::Sub, end, one) };
        (mask, if self.chance(6) { self.small() } else { bits })
    }
    fn cell(&mut self, x: Value) -> Value {
        let (mask, bits) = self.mask();
        let mut all = self.b.bin(BinOp::And, x, mask);
        for _ in 0..self.r.below(3) {
            let y = self.leaf();
            let part = if self.chance(5) { y } else { self.b.bin(BinOp::And, mask, y) };
            let part = self.b.bin(BinOp::Shl, part, bits);
            all = self.b.bin(BinOp::Or, all, part);
        }
        all
    }
    fn cond(&mut self) -> Value {
        let (x, y) = (self.leaf(), self.leaf());
        let cc = self.one_of(&[Cc::Ult, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Eq, Cc::Ne, Cc::Slt, Cc::Sge]);
        let c = self.b.cmp(cc, x, y);
        if self.chance(4) {
            let d = self.b.cmp(Cc::Ne, y, x);
            let op = self.one_of(&[BinOp::And, BinOp::Or]);
            return self.b.bin(op, c, d);
        }
        c
    }
    fn place(&mut self, base: Value, len: Value, x: Value) -> Value {
        let signed = self.chance(4);
        let wide = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, x);
        let fits = if signed || self.chance(2) {
            let len = self.b.cast(CastOp::Zext, Type::I64, len);
            self.b.cmp(Cc::Ult, wide, len)
        } else {
            self.b.cmp(Cc::Ult, x, len)
        };
        self.b.emit(Inst::Check(fits, TrapCode::Bounds));
        self.b.addr(base, wide, 4, 0)
    }
    fn read(&mut self, x: Value) -> Value {
        let p = self.place(self.data, self.given[0], x);
        self.b.load(Type::I32, p, 0)
    }
    fn among_few(&mut self) -> Value {
        let x = self.leaf();
        let words = self.int(self.words as i64);
        let x = self.b.bin(BinOp::URem, x, words);
        let base = self.b.ins(Inst::SlotAddr(self.few, 0));
        let wide = self.b.cast(CastOp::Zext, Type::I64, x);
        self.b.addr(base, wide, 4, 0)
    }
    fn block(&mut self, depth: u32) {
        let mark = self.pool.len();
        for _ in 0..1 + self.r.below(3) {
            self.statement(depth);
        }
        self.pool.truncate(mark);
    }
    fn loops(&mut self, depth: u32) {
        let start = if self.chance(2) { self.int(0) } else { self.small() };
        let limit = if self.chance(5) { self.leaf() } else { self.small() };
        let step = if self.chance(4) { self.one_of(&[2, 3, -1]) } else { 1 };
        let step = if self.chance(9) { self.small() } else { self.int(step) };
        let cc = self.one_of(&[Cc::Ult, Cc::Ult, Cc::Ult, Cc::Slt, Cc::Ne, Cc::Ule]);
        let (head, body, end) = (self.b.block(), self.b.block(), self.b.block());
        let i = self.b.f.add_param(head, Type::I32);
        self.b.jump(head, &[start]);
        self.b.switch_to(head);
        let stays = self.b.cmp(cc, i, limit);
        self.b.br(stays, body, &[], end, &[]);
        self.b.switch_to(body);
        let mark = self.pool.len();
        self.pool.push(i);
        self.block(depth);
        if self.chance(5) {
            let c = self.cond();
            let on = self.b.block();
            self.b.br(c, end, &[], on, &[]);
            self.b.switch_to(on);
            self.block(depth);
        }
        let next = match self.r.below(4) {
            0 => self.b.ins(Inst::Ck(CkOp::UAdd, i, step)),
            1 => self.b.ins(Inst::Ck(CkOp::SAdd, i, step)),
            _ => self.b.bin(BinOp::Add, i, step),
        };
        self.b.jump(head, &[next]);
        self.pool.truncate(mark);
        self.b.switch_to(end);
    }
    fn row(&mut self) {
        let (mut x, n) = (self.leaf(), self.leaf());
        let shift = self.r.below(4) as i64;
        if shift > 0 {
            let by = self.int(shift);
            x = self.b.bin(BinOp::Shl, x, by);
        }
        let (first, step) = (self.one_of(&[0, 0, 0, 1, -1]), self.one_of(&[1, 1, 1, 0, 2, -1]));
        let (is_same, is_wide, is_turned) = (self.chance(3), self.chance(4), self.chance(4));
        let away = self.leaf();
        let end = self.b.cast(CastOp::Zext, Type::I64, n);
        let end = if self.chance(3) {
            let more = self.b.iconst(Type::I64, u32::MAX as i64);
            self.b.bin(BinOp::Add, end, more)
        } else {
            end
        };
        for k in 0..2 + self.r.below(4) as i64 {
            let far = if self.chance(9) { away } else { self.int(first + k * step) };
            let j = match self.r.below(6) {
                0 => self.b.bin(BinOp::Or, x, far),
                1 => self.b.ins(Inst::Ck(CkOp::UAdd, x, far)),
                _ => self.b.bin(BinOp::Add, x, far),
            };
            let asked = if is_same { x } else { j };
            let turned = is_turned && self.chance(2);
            let cc = if turned { Cc::Uge } else { Cc::Ult };
            let c = if is_wide {
                let j = self.b.cast(CastOp::Zext, Type::I64, asked);
                self.b.cmp(cc, j, end)
            } else {
                self.b.cmp(cc, asked, n)
            };
            let (yes, end) = (self.b.block(), self.b.block());
            let v = self.b.f.add_param(end, Type::I32);
            let other = self.leaf();
            if turned { self.b.br(c, end, &[other], yes, &[]) } else { self.b.br(c, yes, &[], end, &[other]) };
            self.b.switch_to(yes);
            let mark = self.pool.len();
            self.pool.push(j);
            for _ in 0..1 + self.r.below(2) {
                self.statement(0);
            }
            let own = self.leaf();
            self.pool.truncate(mark);
            self.b.jump(end, &[own]);
            self.b.switch_to(end);
            self.pool.push(v);
            if self.chance(4) {
                self.statement(0);
            }
        }
    }
    fn counts(&mut self, limit: Value, is_leaf: bool, body: impl FnOnce(&mut Self, Value)) {
        let (head, inside, end) = (self.b.block(), self.b.block(), self.b.block());
        let i = self.b.f.add_param(head, Type::I32);
        let from = if is_leaf && self.chance(4) { 1 + self.r.below(3) as i64 } else { 0 };
        let from = self.int(from);
        let changes = (is_leaf && self.chance(6)).then(|| self.small());
        self.b.jump(head, &[from]);
        self.b.switch_to(head);
        let limit = match changes {
            Some(by) => {
                let (other, most) = (self.b.bin(BinOp::Xor, i, by), self.int(7));
                let other = self.b.bin(BinOp::And, other, most);
                self.b.bin(BinOp::UMin, limit, other)
            }
            None => limit,
        };
        let stays = self.b.cmp(Cc::Ult, i, limit);
        self.b.br(stays, inside, &[], end, &[]);
        self.b.switch_to(inside);
        let mark = self.pool.len();
        self.pool.push(i);
        body(self, i);
        if is_leaf && self.chance(5) {
            let (c, on) = (self.cond(), self.b.block());
            self.b.br(c, end, &[], on, &[]);
            self.b.switch_to(on);
        }
        let one = self.int(1);
        let next = self.b.bin(BinOp::Add, i, one);
        self.b.jump(head, &[next]);
        self.pool.truncate(mark);
        self.b.switch_to(end);
    }
    fn some(&mut self, most: usize) {
        for _ in 0..self.r.below(most + 1) {
            self.left += 1;
            self.statement(0);
        }
    }
    fn from_data(&mut self, turn: Value, by: i64) -> Value {
        if self.chance(6) {
            return self.small();
        }
        let (by, len) = (self.int(by), self.given[0]);
        let x = if self.chance(4) { self.leaf() } else { self.b.bin(BinOp::Add, turn, by) };
        let one = self.int(1);
        let some = self.b.bin(BinOp::UMax, len, one);
        let x = self.b.bin(BinOp::URem, x, some);
        self.read(x)
    }
    fn nest(&mut self) {
        self.some(2);
        let turns = self.small();
        let is_kept = self.chance(2);
        if is_kept {
            let p = self.b.ins(Inst::SlotAddr(self.few, 0));
            let zero = self.int(0);
            self.b.store(zero, p, 0);
            self.some(1);
        }
        self.counts(turns, false, |s, turn| {
            if is_kept {
                let p = s.b.ins(Inst::SlotAddr(s.few, 0));
                let kept = s.b.load(Type::I32, p, 0);
                let is_right = s.b.cmp(Cc::Eq, kept, turn);
                s.b.emit(Inst::Check(is_right, TrapCode::DivZero));
                let one = s.int(1);
                let next = s.b.bin(BinOp::Add, kept, one);
                s.b.store(next, p, 0);
            }
            s.some(1);
            if s.chance(8) {
                let (x, v) = (s.small(), s.leaf());
                let p = s.place(s.out, s.given[0], x);
                let old = s.b.ins(Inst::AtomicRmw(RmwOp::Add, p, v, Order::Relaxed));
                s.pool.push(old);
            }
            let (first, count) = (s.from_data(turn, 0), s.from_data(turn, 1));
            let most = s.given[7];
            let count = s.b.bin(BinOp::UMin, count, most);
            s.counts(count, true, |s, i| {
                let by = if s.chance(4) { s.small() } else { s.int(1) };
                let far = if s.chance(4) { s.b.ins(Inst::Ck(CkOp::UMul, i, by)) } else { i };
                let j = if s.chance(3) { s.b.bin(BinOp::Add, first, far) } else { s.b.ins(Inst::Ck(CkOp::UAdd, first, far)) };
                let v = s.read(j);
                s.pool.push(v);
                let p = s.b.ins(Inst::SlotAddr(s.sum, 0));
                let old = s.b.load(Type::I32, p, 0);
                let new = s.b.bin(BinOp::Add, old, v);
                s.b.store(new, p, 0);
                if s.chance(4) {
                    s.some(1);
                }
            });
            if s.chance(2) {
                s.some(2);
            }
            if s.chance(5) {
                let c = s.cond();
                let (left, on) = (s.b.block(), s.b.block());
                s.b.br(c, left, &[], on, &[]);
                s.b.switch_to(left);
                s.b.ret(&[]);
                s.b.switch_to(on);
            }
        });
    }
    fn part_of_a_group(&mut self, lanes: u32) {
        let (lane, group) = (self.b.param(LANE as usize), self.b.param(GROUP as usize));
        let first = if self.chance(8) { self.one_of(&[self.given[5], self.given[2], self.given[4]]) } else { group };
        let by = if self.chance(8) { self.one_of(&[lanes / 2, lanes * 2, lanes + 1]) } else { lanes };
        let first = if by.is_power_of_two() && self.chance(2) {
            let by = self.int(by.trailing_zeros() as i64);
            self.b.bin(BinOp::Shl, first, by)
        } else {
            let by = self.int(by as i64);
            self.b.bin(BinOp::Mul, first, by)
        };
        let other = if self.chance(8) { self.leaf() } else { lane };
        let run = if self.chance(2) { self.b.bin(BinOp::Add, first, other) } else { self.b.bin(BinOp::Add, other, first) };
        let end = self.one_of(&[self.given[5], self.given[6]]);
        let shift = self.r.below(3) as i64;
        let end = match self.r.below(8) {
            0 => self.leaf(),
            1 => end,
            _ => {
                let by = self.int(shift);
                self.b.bin(BinOp::LShr, end, by)
            }
        };
        let is_below = self.b.cmp(Cc::Ult, run, end);
        let (yes, no, after) = (self.b.block(), self.b.block(), self.b.block());
        let v = self.b.f.add_param(after, Type::I32);
        self.b.br(is_below, yes, &[], no, &[]);
        for side in [yes, no] {
            self.b.switch_to(side);
            let mark = self.pool.len();
            if side == yes || self.chance(3) {
                let turns = if self.chance(2) { self.int(1 << shift) } else { self.small() };
                self.counts(turns, false, |s, i| {
                    let x = s.read(i);
                    s.pool.push(x);
                    let p = s.b.ins(Inst::SlotAddr(s.sum, 0));
                    let old = s.b.load(Type::I32, p, 0);
                    let new = s.b.bin(BinOp::Add, old, x);
                    s.b.store(new, p, 0);
                });
            }
            let own = if side == yes { self.leaf() } else { self.int(77) };
            self.b.jump(after, &[own]);
            self.pool.truncate(mark);
        }
        self.b.switch_to(after);
        let p = self.b.ins(Inst::SlotAddr(self.sum, 0));
        let old = self.b.load(Type::I32, p, 0);
        let new = self.b.bin(BinOp::Xor, old, v);
        self.b.store(new, p, 0);
        self.pool.push(v);
        if self.chance(3) {
            self.pool.push(run);
        }
    }
    fn statement(&mut self, depth: u32) {
        if self.left == 0 {
            return;
        }
        self.left -= 1;
        match self.r.below(if depth == 0 { 7 } else { 15 }) {
            0..=2 => {
                let x = self.expr(2);
                let p = self.b.ins(Inst::SlotAddr(self.sum, 0));
                let old = self.b.load(Type::I32, p, 0);
                let new = if self.chance(3) { self.b.ins(Inst::Ck(CkOp::UAdd, old, x)) } else { self.b.bin(BinOp::Add, old, x) };
                self.b.store(new, p, 0);
            }
            3 => {
                let (x, v) = (self.expr(2), self.leaf());
                let p = self.place(self.out, self.given[0], x);
                self.b.store(v, p, 0);
            }
            4 => {
                let v = self.expr(3);
                self.pool.push(v);
            }
            5 => {
                let v = self.leaf();
                let p = self.among_few();
                self.b.store(v, p, 0);
            }
            6 => {
                let p = self.among_few();
                let v = self.b.load(Type::I32, p, 0);
                self.pool.push(v);
            }
            7 | 8 => {
                let c = self.cond();
                let (yes, no, end) = (self.b.block(), self.b.block(), self.b.block());
                let v = self.b.f.add_param(end, Type::I32);
                self.b.br(c, yes, &[], no, &[]);
                for side in [yes, no] {
                    self.b.switch_to(side);
                    let mark = self.pool.len();
                    if side == yes || self.chance(2) {
                        self.block(depth - 1);
                    }
                    let own = self.expr(1);
                    self.b.jump(end, &[own]);
                    self.pool.truncate(mark);
                }
                self.b.switch_to(end);
                self.pool.push(v);
            }
            9..=11 => {
                self.left += 6;
                self.row();
            }
            _ => self.loops(depth - 1),
        }
    }
}

fn program(seed: u64, kind: Kind) -> Module {
    let mut m = Module::default();
    let pointer = Param { flags: Param::NOALIAS, ..Param::new(m.pointer()) };
    let words = if kind == Kind::Groups { 3 } else { 1 };
    let params = [vec![pointer; 3], vec![Param::new(Type::I32); words]].concat();
    let sig = Sig { params, ..Sig::default() };
    let id = m.declare("shader", sig.clone(), FuncAttrs::default());
    let mut f = Function { sig, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let (from, data, out, index) = (b.param(0), b.param(1), b.param(2), b.param(3));
    let mut r = Rng::new(seed);
    let words = 2 + r.below(4) as u32;
    let (sum, few) = (b.slot(4, 4), b.slot(words * 4, 4));
    if r.below(2) == 0 {
        let end = b.iconst(Type::I32, 65);
        let is_near = b.cmp(Cc::Ult, index, end);
        b.emit(Inst::Assume(is_near));
    }
    if kind == Kind::Groups {
        let (lane, lanes) = (b.param(LANE as usize), b.iconst(Type::I32, lanes_of(seed) as i64));
        let is_inside = b.cmp(Cc::Ult, lane, lanes);
        b.emit(Inst::Assume(is_inside));
    }
    let given: Vec<Value> = (0..GIVEN).map(|k| b.load(Type::I32, from, k as i32 * 4)).collect();
    let (left, start) = (b.block(), b.block());
    let is_past = b.cmp(Cc::Uge, index, given[4]);
    b.br(is_past, left, &[], start, &[]);
    b.switch_to(left);
    b.ret(&[]);
    b.switch_to(start);
    let p = b.ins(Inst::SlotAddr(sum, 0));
    let zero = b.iconst(Type::I32, 0);
    b.store(zero, p, 0);
    let first = b.ins(Inst::SlotAddr(few, 0));
    (0..words).for_each(|k| b.store(given[k as usize], first, k as i32 * 4));
    let mut x = Made { r: &mut r, b, pool: vec![index, given[2], given[3]], given, data, out, sum, few, words, left: 11 };
    if x.chance(2) {
        let own = x.int(1);
        let by = x.b.bin(BinOp::UMax, x.given[2], own);
        let (row, column) = (x.b.bin(BinOp::UDiv, index, by), x.b.bin(BinOp::URem, index, by));
        x.pool.extend([row, column]);
    }
    if x.chance(3) {
        let (yes, end) = (x.b.block(), x.b.block());
        let zero = x.b.iconst(Type::I32, 0);
        let (by, of) = (x.given[5], x.given[6]);
        let is_some = x.b.cmp(Cc::Ne, by, zero);
        let got = x.b.f.add_param(end, Type::I32);
        x.b.br(is_some, yes, &[], end, &[zero]);
        x.b.switch_to(yes);
        let part = x.b.bin(BinOp::UDiv, of, by);
        x.b.jump(end, &[part]);
        x.b.switch_to(end);
        x.pool.push(got);
    }
    match kind {
        Kind::Nests => (0..1 + x.r.below(2)).for_each(|_| x.nest()),
        Kind::Statements => (0..3).for_each(|_| x.statement(2)),
        Kind::Groups => {
            let own = x.b.param(LANE as usize);
            x.pool.push(own);
            for _ in 0..1 + x.r.below(3) {
                x.part_of_a_group(lanes_of(seed));
                if x.chance(4) {
                    x.statement(0);
                }
            }
        }
    }
    let p = x.b.ins(Inst::SlotAddr(sum, 0));
    let last = x.b.load(Type::I32, p, 0);
    let own = x.b.cast(CastOp::Zext, Type::I64, index);
    let fits = x.b.cmp(Cc::Ult, index, x.given[0]);
    x.b.emit(Inst::Check(fits, TrapCode::Bounds));
    let p = x.b.addr(out, own, 4, 0);
    x.b.store(last, p, 0);
    x.b.ret(&[]);
    m.define(id, f);
    m
}

fn values(r: &mut Rng) -> [u32; GIVEN] {
    let mut all = [0; GIVEN].map(|_: u32| match r.below(12) {
        0 => u32::MAX - r.below(3) as u32,
        1 => i32::MAX as u32 - r.below(2) as u32,
        2 | 3 => r.below(70) as u32,
        _ => r.below(9) as u32,
    });
    let (wide, high) = (1 + r.below(8) as u32, 1 + r.below(8) as u32);
    all[0] = wide * high;
    if r.below(4) > 0 {
        (all[2], all[3]) = (wide, high);
    }
    if r.below(4) > 0 {
        all[4] = wide * high;
    }
    all
}

fn beside_the_end(r: &mut Rng, lanes: u32, given: &mut [u32; GIVEN]) -> [u32; 2] {
    let most = (1u64 << 32).div_ceil(lanes as u64) as u32;
    let group = if r.below(3) == 0 { (most - 1).wrapping_sub(r.below(3) as u32) } else { r.below(5) as u32 };
    let lane = [0, lanes - 1, r.below(lanes as usize) as u32][r.below(3)];
    for k in [5, 6] {
        let away = [0, 1, lanes - 1, lanes, lanes + 1, lane, lane + 1, u32::MAX, 2 * lanes][r.below(9)];
        let end = group.wrapping_mul(lanes).wrapping_add(away);
        let shift = r.below(3) as u32;
        given[k] = (end << shift).wrapping_add(r.below(1 << shift) as u32);
    }
    [lane, group]
}

const EARLY: usize = 4;

fn worked_out(early: &Module, given: &[u32]) -> Vec<u32> {
    let mut all = given.to_vec();
    all.resize(GIVEN + EARLY, 0);
    let mut k = Machine::with(early, LIMITS, Box::new(NoHost)).unwrap();
    let block = k.buffer(&all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>(), 16).unwrap();
    let out = k.call(early.find("early").unwrap(), &[block]);
    assert!(matches!(out, Outcome::Returned(_)), "what is done early ends with {out:?}\n{early}");
    k.read(block, all.len() as u64 * 4).unwrap().0.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect()
}

fn run(m: &Module, given: &[u32], data: &[u32], own: &[u32], fuel: u64) -> (Outcome, Vec<u8>) {
    let bytes = |all: &[u32]| all.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
    let mut k = Machine::with(m, Limits { fuel, ..LIMITS }, Box::new(NoHost)).unwrap();
    let (a, b, c) = (k.buffer(&bytes(given), 16).unwrap(), k.buffer(&bytes(data), 16).unwrap(), k.buffer(&bytes(&vec![7; data.len()]), 16).unwrap());
    let own = own.iter().map(|w| Val::i32(*w as i32));
    let out = k.call(m.find("shader").unwrap(), &[a, b, c].into_iter().chain(own).collect::<Vec<_>>());
    (out, k.read(c, data.len() as u64 * 4).unwrap().0)
}

fn asked_early(m: &Module) -> (Module, Option<Module>) {
    let mut later = m.clone();
    let shader = m.find("shader").unwrap();
    let early = done_early(later.bodies[shader].as_mut().unwrap(), 0, GIVEN as u32 * 4, EARLY, false, false).map(|(f, _)| {
        let mut m = Module::default();
        let id = m.declare("early", f.sig.clone(), FuncAttrs::default());
        m.define(id, f);
        verify::module(&m).unwrap();
        verify::module(&later).unwrap();
        m
    });
    (later, early)
}

fn check(seed: u64, kind: Kind) -> Result<u32, String> {
    let before = program(seed, kind);
    verify::module(&before).unwrap();
    let mut after = before.clone();
    let shader = after.find("shader").unwrap();
    if kind == Kind::Groups { simplified_in_groups(&mut after, shader, GROUP) } else { simplified(&mut after) }
    verify::module(&after).unwrap();
    let mut chosen = before.clone();
    choose_among_few(chosen.bodies[shader].as_mut().unwrap());
    verify::module(&chosen).unwrap();
    let (later, early) = asked_early(&after);
    let mut r = Rng::new(seed ^ 0xa5a5);
    let mut looked = 0;
    for _ in 0..INPUTS {
        let mut given = values(&mut r);
        let place = (kind == Kind::Groups).then(|| beside_the_end(&mut r, lanes_of(seed), &mut given));
        let data: Vec<u32> = (0..given[0]).map(|_| match r.below(16) {
            0 => u32::MAX - r.below(4) as u32,
            1 => r.next() as u32,
            _ => r.below(12) as u32,
        }).collect();
        let index = r.below(1 + given[4].min(64) as usize) as u32;
        let own: Vec<u32> = [index].into_iter().chain(place.into_iter().flatten()).collect();
        let (want, all) = run(&before, &given, &data, &own, FUEL);
        if want.is_inconclusive() || want.is_ub() {
            continue;
        }
        looked += 1;
        for (after, given) in [(&after, given.to_vec()), (&chosen, given.to_vec())].into_iter().chain(early.iter().map(|e| (&later, worked_out(e, &given)))) {
            let (got, made) = run(after, &given, &data, &own, FUEL * 8);
            let same = match (&want, &got) {
                (Outcome::Trapped(x, _), Outcome::Trapped(y, _)) => x == y,
                (Outcome::Returned(_), Outcome::Returned(_)) => true,
                _ => false,
            };
            if !same || matches!(want, Outcome::Returned(_)) && all != made {
                return Err(format!("seed {seed}, given {given:?}, index, lane, group {own:?}, data {data:?}\nwants {want:?} {all:?}\ngets  {got:?} {made:?}\n{before}\n{after}"));
            }
        }
    }
    Ok(looked)
}

fn all_do_the_same(kind: Kind) {
    let setting = |name: &str, default: u64| std::env::var(name).map_or(default, |s| s.parse().unwrap());
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 300));
    let next = std::sync::atomic::AtomicU64::new(first);
    let looked = std::sync::atomic::AtomicU64::new(0);
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    match check(seed, kind) {
                        Ok(n) => _ = looked.fetch_add(n as u64, std::sync::atomic::Ordering::Relaxed),
                        Err(e) => panic!("{e}"),
                    }
                }
            });
        }
    });
    let looked = looked.into_inner();
    println!("{looked} runs of {count} shaders");
    assert!(looked >= count, "too few shaders run to their end: {looked} runs");
}

#[test]
fn shaders_that_ask_ahead_do_the_same() {
    all_do_the_same(Kind::Statements);
}

#[test]
fn shaders_that_ask_before_their_loops_do_the_same() {
    all_do_the_same(Kind::Nests);
}

#[test]
fn shaders_that_ask_once_a_group_do_the_same() {
    all_do_the_same(Kind::Groups);
}

#[test]
fn numbers_that_are_known_from_each_other_need_little_stack() {
    let mut m = dream_ir::parse::parse_module(include_str!("data/numbers_in_a_circle.ir")).unwrap();
    simplified(&mut m);
    verify::module(&m).unwrap();
}

#[test]
fn a_mask_so_wide_that_the_last_cell_goes_round_is_asked_at_each_read() {
    let before = dream_ir::parse::parse_module(include_str!("data/cells_of_masks.ir")).unwrap();
    verify::module(&before).unwrap();
    let mut after = before.clone();
    simplified(&mut after);
    let (later, early) = asked_early(&after);
    let early = early.unwrap();
    let mut without = after.clone();
    let f = without.bodies.iter_mut().flatten().next().unwrap();
    let Term::Br { then, .. } = f.blocks[Function::ENTRY].term else { panic!("{after}") };
    f.blocks[then.block].insts.clear();
    let (mut sure, mut unsure, mut fail) = (0, 0, 0);
    for bits in [0u32, 1, 2, 3, 15, 16, 30, 31, 32, 33, 63, u32::MAX] {
        for mask in [0u32, 1, 3, 7, 0xffff, 0x10000, 0x55555555, 0x7fffffff, 0x80000000, 0xaaaaaaaa, 0xfffffffe, u32::MAX] {
            let by = bits % 32;
            let last = mask as u64 + ((mask as u64) << by) + 1;
            for len in [1u32, 2, 3, 4, 8, 9, 10, 11, 12, 64] {
                let given = [len, mask, bits, 0, 0, 0, 0, 0];
                let told = worked_out(&early, &given);
                *if last < len as u64 { &mut sure } else { &mut unsure } += 1;
                let data: Vec<u32> = (0..len).map(|k| k * k + 5).collect();
                let (end, written) = run(&without, &given, &data, &[0], FUEL);
                let is_asked_once = matches!(end, Outcome::Returned(_)) && written.chunks(4).all(|w| w == [7, 0, 0, 0]);
                assert_eq!(is_asked_once, last < len as u64, "mask {mask:#x} bits {bits} of {len}");
                for index in 0..len.min(5) {
                    let (want, all) = run(&before, &given, &data, &[index], FUEL);
                    let (got, own) = run(&later, &told, &data, &[index], FUEL);
                    let same = match (&want, &got) {
                        (Outcome::Trapped(x, _), Outcome::Trapped(y, _)) => x == y,
                        (Outcome::Returned(_), Outcome::Returned(_)) => all == own,
                        _ => false,
                    };
                    assert!(same, "mask {mask:#x} bits {bits} of {len} at {index}: wants {want:?} gets {got:?}");
                    fail += matches!(want, Outcome::Trapped(..)) as u32;
                }
            }
        }
    }
    assert!(sure > 100 && unsure > 500 && fail > 500, "{sure} {unsure} {fail}");
}

#[test]
fn only_the_number_of_the_group_itself_is_asked_once_for_all_its_lanes() {
    let of = |number: &str, by: u32| {
        let text = format!("func @shader(v0: ptr noalias, v1: ptr noalias, v2: ptr noalias, v3: i32, v4: i32, v5: i32) {{
b0:
  v6 = iconst.i32 64
  v7 = cmp.ult v4, v6
  assume v7
  v8 = load.i32 v0 + 0 align 4
  v9 = load.i32 v0 + 20 align 4
  v10 = iconst.i32 3
  v11 = cmp.ult v10, v8
  check.bounds v11
  v12 = load.i32 v1 + 12 align 4
  store v12, v2 + 0 align 4
  v13 = iconst.i32 {by}
  v14 = mul {number}, v13
  v15 = add v14, v4
  v16 = cmp.ult v15, v9
  br v16, b1, b2
b1:
  store v15, v2 + 4 align 4
  jump b2
b2:
  ret
}}
");
        let m = dream_ir::parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        let (mut once, mut each) = (m.clone(), m);
        let shader = once.find("shader").unwrap();
        simplified_in_groups(&mut once, shader, GROUP);
        simplified(&mut each);
        verify::module(&once).unwrap();
        once.to_string() != each.to_string()
    };
    assert_eq!([of("v5", 64), of("v3", 64), of("v12", 64), of("v5", 32), of("v5", 128)], [true, false, false, false, false]);
}

fn a_loop_of_sides(asked: &str) -> Module {
    let text = format!("func @shader(v0: ptr noalias, v1: ptr noalias, v2: ptr noalias, v3: i32) {{
b0:
  v4 = load.i32 v0 + 0 align 4
  v5 = load.i32 v0 + 4 align 4
  v6 = load.i32 v0 + 8 align 4
  v7 = iconst.i32 0
  v8 = iconst.i32 1
  v9 = add v5, v3
  v10 = cmp.ult v7, v6
  br v10, b1(v7, v7), b5(v7)
b1(v11: i32, v12: i32):
  v13 = ck.uadd v9, v11
  v14 = cmp.ult v13, v4
  check.bounds v14
  v15 = zext.i64 v13
  v16 = addr v1 + v15 * 4 + 0
  v17 = load.i32 v16 + 0 align 4
  v18 = mul v17, v17
  v19 = xor v18, v17
  v20 = mul v19, v18
  v21 = add v20, v17
  v22 = cmp.ult v21, v5
  br v22, b2, b3
b2:
  jump b4(v12)
b3:
  v23 = mul v21, v18
  v24 = xor v23, v19
  v25 = add v24, v12
  jump b4(v25)
b4(v26: i32):
  v27 = add v11, v8
  v28 = cmp.ult v27, {asked}
  br v28, b1(v27, v26), b5(v26)
b5(v29: i32):
  store v29, v2 + 0 align 4
  ret
}}
");
    dream_ir::parse::parse_module(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"))
}

#[test]
fn a_loop_that_is_asked_before_it_begins_is_there_once() {
    let before = a_loop_of_sides("v6");
    verify::module(&before).unwrap();
    let mut after = before.clone();
    simplified(&mut after);
    verify::module(&after).unwrap();
    let f = after.bodies.iter().flatten().next().unwrap();
    let count = |is: &dyn Fn(&Inst) -> bool| f.blocks.iter().flat_map(|b| &b.insts).filter(|i| is(&f.insts[**i].op)).count();
    assert_eq!(count(&|op| matches!(op, Inst::Bin(BinOp::Mul, ..))), 3, "{after}");
    let (mut good, mut bad) = (0, 0);
    let data: Vec<u32> = (0..32).map(|k: u32| k.wrapping_mul(2654435761) >> 7).collect();
    for from in [0, 1, 5, 31, 32, 33, u32::MAX - 3, u32::MAX] {
        for turns in [0, 1, 2, 3, 4, 27, 32, 33, u32::MAX] {
            for index in 0..4 {
                let given = [32, from, turns, 0, 0, 0, 0, 0];
                let ((want, all), (got, own)) = (run(&before, &given, &data, &[index], FUEL), run(&after, &given, &data, &[index], FUEL));
                match (&want, &got) {
                    (Outcome::Trapped(x, _), Outcome::Trapped(y, _)) if x == y => bad += 1,
                    (Outcome::Returned(_), Outcome::Returned(_)) if all == own => good += 1,
                    _ => panic!("{given:?} at {index}: wants {want:?} gets {got:?}\n{after}"),
                }
            }
        }
    }
    assert!(good > 40 && bad > 40, "{good} {bad}");
}

#[test]
fn a_loop_whose_end_hangs_on_what_it_works_out_keeps_its_questions() {
    let mut m = a_loop_of_sides("v26");
    let before = m.clone();
    simplified(&mut m);
    verify::module(&m).unwrap();
    let data: Vec<u32> = (0..32).collect();
    for given in [[32, 0, 3, 0, 0, 0, 0, 0], [32, 30, 9, 0, 0, 0, 0, 0], [32, 4, 1, 0, 0, 0, 0, 0]] {
        let ((want, all), (got, own)) = (run(&before, &given, &data, &[0], FUEL), run(&m, &given, &data, &[0], FUEL));
        match (&want, &got) {
            (Outcome::Trapped(x, _), Outcome::Trapped(y, _)) => assert_eq!(x, y),
            _ => assert!(all == own, "{given:?}: wants {want:?} gets {got:?}"),
        }
    }
}

#[test]
fn a_place_that_is_one_of_two_is_asked_once_for_all_lanes() {
    let text = "func @shader(v0: ptr noalias, v1: ptr noalias, v2: ptr noalias, v3: i32) {
b0:
  v4 = load.i32 v0 + 0 align 4
  v5 = zext.i64 v3
  v6 = addr v1 + v5 * 4 + 0
  v7 = load.i32 v6 + 0 align 4
  v8 = iconst.i32 9
  v9 = cmp.ult v7, v8
  v10 = iconst.i32 1
  v11 = iconst.i32 2
  v12 = select v9, v10, v11
  v13 = add v12, v11
  v14 = cmp.ult v13, v4
  check.bounds v14
  v15 = zext.i64 v13
  v16 = addr v2 + v15 * 4 + 0
  store v7, v16 + 0 align 4
  ret
}
";
    let before = parse::parse_module(text).unwrap();
    let mut after = before.clone();
    simplified(&mut after);
    verify::module(&after).unwrap();
    let f = after.bodies.iter().flatten().next().unwrap();
    let asks_all = matches!(f.blocks[Function::ENTRY].term, Term::Br { .. }) && !f.blocks[Function::ENTRY].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Select(..)));
    assert!(asks_all, "{after}");
    for many in [0, 3, 4, 5, u32::MAX] {
        for own in 0..5 {
            let data = [0, 8, 9, 10, u32::MAX];
            let given = [many, 0, 0, 0, 0, 0, 0, 0];
            match (run(&before, &given, &data, &[own], FUEL), run(&after, &given, &data, &[own], FUEL)) {
                ((Outcome::Trapped(x, _), _), (Outcome::Trapped(y, _), _)) if x == y => {}
                ((Outcome::Returned(_), all), (Outcome::Returned(_), own)) if all == own => {}
                (want, got) => panic!("{many} {own}: wants {want:?} gets {got:?}"),
            }
        }
    }
}
