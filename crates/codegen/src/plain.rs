use dream_ir::build::Builder;
use dream_ir::*;

const STRAIGHT: i64 = 64;
const WORD: i64 = 8;

fn is_of_memory(op: &Inst) -> bool {
    matches!(op, Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..))
}

pub fn in_words(f: &Function) -> Option<Function> {
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| d.insts.iter().any(|i| is_of_memory(&f.insts[*i].op))).map(|b| b.0).collect();
    if work.is_empty() {
        return None;
    }
    let mut f = f.clone();
    for b in work {
        let d = &mut f.blocks[b];
        let (insts, term, span, cold) = (std::mem::take(&mut d.insts), std::mem::replace(&mut d.term, Term::None), d.term_span, d.cold);
        let mut x = Words { b: Builder::at(&mut f, b) };
        for i in insts {
            let op = x.b.f.insts[i].op;
            if is_of_memory(&op) {
                x.b.span = x.b.f.spans[i];
                let new = x.lower(op);
                x.b.f.insts[i].op = new;
                if new == Inst::Nop {
                    continue;
                }
            }
            let cur = x.b.cur;
            x.b.f.blocks[cur].insts.push(i);
        }
        let last = x.b.cur;
        let d = &mut f.blocks[last];
        (d.term, d.term_span, d.cold) = (term, span, cold);
    }
    Some(f)
}

struct Words<'a> {
    b: Builder<'a>,
}

fn parts(n: i64) -> Vec<(i32, Type)> {
    let mut at = 0;
    let mut out = vec![];
    while at < n {
        let ty = [Type::I64, Type::I32, Type::I16, Type::I8].into_iter().find(|t| t.bytes() as i64 <= n - at).unwrap();
        out.push((at as i32, ty));
        at += ty.bytes() as i64;
    }
    out
}

impl Words<'_> {
    fn lower(&mut self, op: Inst) -> Inst {
        let known = |b: &Builder, n: Value| b.f.as_iconst(n).filter(|k| (0..=STRAIGHT).contains(k));
        match op {
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) if known(&self.b, n).is_some() => {
                let loaded: Vec<(i32, Value)> = parts(known(&self.b, n).unwrap()).into_iter().map(|(at, ty)| (at, self.get(ty, s, at))).collect();
                loaded.into_iter().for_each(|(at, v)| self.put(v, d, at));
            }
            Inst::MemCopy(d, s, n, _) => self.up(n, &mut |x, ty, i| x.copy_one(ty, d, s, i)),
            Inst::MemMove(d, s, n, _) => {
                let (up, down, done) = (self.b.block(), self.b.block(), self.b.block());
                let [x, y] = [d, s].map(|p| self.b.cast(CastOp::PtrToInt, Type::I64, p));
                let gap = self.b.bin(BinOp::Sub, x, y);
                let c = self.b.cmp(Cc::Uge, gap, n);
                self.b.br(c, up, &[], down, &[]);
                self.b.switch_to(up);
                self.up(n, &mut |x, ty, i| x.copy_one(ty, d, s, i));
                self.b.jump(done, &[]);
                self.b.switch_to(down);
                self.down(n, &mut |x, ty, i| x.copy_one(ty, d, s, i));
                self.b.jump(done, &[]);
                self.b.switch_to(done);
            }
            Inst::MemSet(d, c, n, _) => {
                let wide = self.b.cast(CastOp::Zext, Type::I64, c);
                let ones = self.b.i64(0x0101_0101_0101_0101);
                let word = self.b.bin(BinOp::Mul, wide, ones);
                if let Some(k) = known(&self.b, n) {
                    for (at, ty) in parts(k) {
                        let v = self.low(ty, word);
                        self.put(v, d, at);
                    }
                    return Inst::Nop;
                }
                self.up(n, &mut |x, ty, i| {
                    let v = x.low(ty, word);
                    let p = x.b.addr(d, i, 1, 0);
                    x.put(v, p, 0);
                });
            }
            Inst::MemEq(p, q, n) => {
                let done = self.b.block();
                let r = self.b.f.add_param(done, Type::B1);
                let no = self.b.iconst(Type::B1, 0);
                self.up(n, &mut |x, ty, i| x.go_on_while_equal(ty, p, q, i, &mut |x, _, _| x.b.jump(done, &[no])));
                let yes = self.b.iconst(Type::B1, 1);
                self.b.jump(done, &[yes]);
                self.b.switch_to(done);
                let none = self.b.iconst(Type::B1, 0);
                return Inst::Bin(BinOp::Or, r, none);
            }
            Inst::MemCmp(p, q, n) => {
                let done = self.b.block();
                let r = self.b.f.add_param(done, Type::I32);
                self.up(n, &mut |x, ty, i| {
                    x.go_on_while_equal(ty, p, q, i, &mut |x, a, c| {
                        let [a, c] = [a, c].map(|v| if ty == Type::I8 { v } else { x.b.un(UnOp::Bswap, v) });
                        let less = x.b.cmp(Cc::Ult, a, c);
                        let [minus, plus] = [-1, 1].map(|k| x.b.iconst(Type::I32, k));
                        let v = x.b.ins(Inst::Select(less, minus, plus));
                        x.b.jump(done, &[v]);
                    })
                });
                let same = self.b.iconst(Type::I32, 0);
                self.b.jump(done, &[same]);
                self.b.switch_to(done);
                return Inst::Cast(CastOp::Bitcast, Type::I32, r);
            }
            _ => unreachable!(),
        }
        Inst::Nop
    }
    fn get(&mut self, ty: Type, p: Value, at: i32) -> Value {
        self.b.ins(Inst::Load(ty, p, at, Mem::align(1)))
    }
    fn put(&mut self, v: Value, p: Value, at: i32) {
        self.b.emit(Inst::Store(v, p, at, Mem::align(1)));
    }
    fn low(&mut self, ty: Type, word: Value) -> Value {
        if ty == Type::I64 { word } else { self.b.cast(CastOp::Trunc, ty, word) }
    }
    fn copy_one(&mut self, ty: Type, d: Value, s: Value, i: Value) {
        let from = self.b.addr(s, i, 1, 0);
        let v = self.get(ty, from, 0);
        let to = self.b.addr(d, i, 1, 0);
        self.put(v, to, 0);
    }
    fn go_on_while_equal(&mut self, ty: Type, p: Value, q: Value, i: Value, differ: &mut dyn FnMut(&mut Self, Value, Value)) {
        let [a, c] = [p, q].map(|p| {
            let at = self.b.addr(p, i, 1, 0);
            self.get(ty, at, 0)
        });
        let (same, other) = (self.b.block(), self.b.block());
        let equal = self.b.cmp(Cc::Eq, a, c);
        self.b.br(equal, same, &[], other, &[]);
        self.b.switch_to(other);
        differ(self, a, c);
        self.b.switch_to(same);
    }
    fn up(&mut self, n: Value, one: &mut dyn FnMut(&mut Self, Type, Value)) {
        let mut from = self.b.i64(0);
        for (ty, step) in [(Type::I64, WORD), (Type::I8, 1)] {
            let (top, body, after) = (self.b.block(), self.b.block(), self.b.block());
            self.b.jump(top, &[from]);
            self.b.switch_to(top);
            let i = self.b.f.add_param(top, Type::I64);
            let left = self.b.bin(BinOp::Sub, n, i);
            let step = self.b.i64(step);
            let c = self.b.cmp(Cc::Uge, left, step);
            self.b.br(c, body, &[], after, &[]);
            self.b.switch_to(body);
            one(self, ty, i);
            let next = self.b.bin(BinOp::Add, i, step);
            self.b.jump(top, &[next]);
            self.b.switch_to(after);
            from = i;
        }
    }
    fn down(&mut self, n: Value, one: &mut dyn FnMut(&mut Self, Type, Value)) {
        let mut from = n;
        for (ty, step) in [(Type::I64, WORD), (Type::I8, 1)] {
            let (top, body, after) = (self.b.block(), self.b.block(), self.b.block());
            self.b.jump(top, &[from]);
            self.b.switch_to(top);
            let left = self.b.f.add_param(top, Type::I64);
            let step = self.b.i64(step);
            let c = self.b.cmp(Cc::Uge, left, step);
            self.b.br(c, body, &[], after, &[]);
            self.b.switch_to(body);
            let i = self.b.bin(BinOp::Sub, left, step);
            one(self, ty, i);
            self.b.jump(top, &[i]);
            self.b.switch_to(after);
            from = left;
        }
    }
}
