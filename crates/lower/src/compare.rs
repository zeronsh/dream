use crate::call::Operand;
use crate::cx::Part;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_ir::{BinOp as B, Cc, Fcc, Hint, Inst, Type, Value};
use dream_thir::*;

const LESS: i64 = 0;
const EQUAL: i64 = 1;
const GREATER: i64 = 2;
const UNORDERED: i64 = 3;

#[derive(Clone, Copy, PartialEq)]
enum Floats {
    Partial,
    Total,
}

fn is_signed(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Int(i) if i.signed())
}
fn bytewise(l: Lay) -> bool {
    match (&l.kind, l.ty.kind()) {
        (_, TyKind::Int(_) | TyKind::Char | TyKind::Bool | TyKind::Ptr(_)) => true,
        (Kind::Array { elem, .. }, _) => bytewise(elem),
        _ => false,
    }
}
type Side = (Place, Lay);

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn compare(&mut self, op: BinOp, pa: Place, la: Lay, pb: Place, lb: Lay) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let (a, b) = (self.through(pa, la), self.through(pb, lb));
        if matches!(a.1.kind, Kind::Scalar) && a.1.n() == 1 {
            let (x, y) = (self.read(a.0, a.1)[0], self.read(b.0, b.1)[0]);
            return self.compare_scalars(op, a.1.ty, x, y);
        }
        if matches!(op, BinOp::Eq | BinOp::Ne) {
            let end = self.b.join(1);
            let (yes, no) = (self.b.join(0), self.b.join(0));
            self.branch_equal(a, b, yes, no);
            for (j, v) in [(yes, op == BinOp::Eq), (no, op == BinOp::Ne)] {
                self.b.seal(j);
                let c = self.b.iconst(Type::B1, v as i64);
                self.b.goto(end, &[c]);
            }
            return self.b.seal(end)[0];
        }
        let c = self.order(a, b, Floats::Partial);
        if self.b.dead() {
            return Value::NONE;
        }
        let (cc, k) = match op {
            BinOp::Lt => (Cc::Eq, LESS),
            BinOp::Le => (Cc::Ule, EQUAL),
            BinOp::Gt => (Cc::Eq, GREATER),
            _ => {
                let one = self.b.iconst(Type::I8, EQUAL);
                let from_equal = self.b.bin(B::Sub, c, one);
                return self.b.cmp(Cc::Ule, from_equal, one);
            }
        };
        let k = self.b.iconst(Type::I8, k);
        self.b.cmp(cc, c, k)
    }
    fn compare_scalars(&mut self, op: BinOp, t: Ty, x: Value, y: Value) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        if !self.b.ty(x).is_float() {
            if crate::half::is_half(t) {
                return self.half_binary(op, x, y);
            }
            return self.b.cmp(crate::expr::int_cc(op, is_signed(t)), x, y);
        }
        let cc = match op {
            BinOp::Eq => Fcc::Eq,
            BinOp::Ne => Fcc::Ne,
            BinOp::Lt => Fcc::Lt,
            BinOp::Le => Fcc::Le,
            BinOp::Gt => Fcc::Gt,
            _ => Fcc::Ge,
        };
        self.b.ins(Inst::Fcmp(cc, x, y))
    }

    pub fn branch_bytes_equal(&mut self, a: (Value, Value), b: (Value, Value), size: u32, yes: JoinId, no: JoinId) {
        if self.b.dead() {
            return;
        }
        let same = self.b.cmp(Cc::Eq, a.1, b.1);
        let long = self.b.join(0);
        self.b.branch(same, long, no, Hint::None);
        self.b.seal(long);
        if self.b.dead() {
            return;
        }
        let n = if self.b.as_const(b.1).is_some() { b.1 } else { a.1 };
        if self.b.as_const(n) == Some(0) {
            return self.b.goto(yes, &[]);
        }
        let n = self.b.times(n, size as u64);
        let c = self.b.ins(Inst::MemEq(a.0, b.0, n));
        self.b.branch(c, yes, no, Hint::None);
    }

    fn branch_equal(&mut self, a: Side, b: Side, yes: JoinId, no: JoinId) {
        let (a, b) = (self.through(a.0, a.1), self.through(b.0, b.1));
        let (a, b) = ((self.settle(a.0, a.1), a.1), (self.settle(b.0, b.1), b.1));
        if self.b.dead() {
            return;
        }
        if let TyKind::Tuple(ts) = a.1.ty.kind() {
            for i in 0..ts.len() as u32 {
                let next = self.b.join(0);
                let (x, y) = (self.field(a.0, a.1, i), self.field(b.0, b.1, i));
                self.branch_equal(x, y, next, no);
                self.b.seal(next);
            }
            return self.b.goto(yes, &[]);
        }
        if matches!(a.1.ty.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::Array(..)) {
            let (pa, na, el) = self.elements(a.0, a.1);
            let (pb, nb, _) = self.elements(b.0, b.1);
            if bytewise(el) {
                return self.branch_bytes_equal((pa, na), (pb, nb), el.stride(), yes, no);
            }
            let same = self.b.cmp(Cc::Eq, na, nb);
            let start = self.b.join(0);
            self.b.branch(same, start, no, Hint::None);
            self.b.seal(start);
            self.each_pair(pa, pb, na, el, |s, x, y, next| s.branch_equal(x, y, next, no));
            return self.b.goto(yes, &[]);
        }
        if matches!(a.1.kind, Kind::Scalar) && a.1.n() == 1 && !matches!(a.1.ty.kind(), TyKind::Adt(..)) {
            let (x, y) = (self.read(a.0, a.1)[0], self.read(b.0, b.1)[0]);
            let c = self.compare_scalars(BinOp::Eq, a.1.ty, x, y);
            return self.b.branch(c, yes, no, Hint::None);
        }
        if a.1.zero() && !matches!(a.1.ty.kind(), TyKind::Adt(..)) {
            return self.b.goto(yes, &[]);
        }
        let bl = self.lay(Ty::BOOL);
        let r = self.call_method(self.cx.lang.eq, "eq", a, vec![(b, Mode::Read)], bl);
        let v = self.read(r, bl)[0];
        self.b.branch(v, yes, no, Hint::None);
    }
    fn each_pair(&mut self, pa: Value, pb: Value, n: Value, el: Lay, f: impl FnOnce(&mut Self, Side, Side, JoinId)) {
        if self.b.dead() {
            return;
        }
        let zero = self.b.size(0);
        let done = self.b.join(0);
        let iv = self.b.new_var(self.b.word(), zero);
        self.b.loop_begin();
        let i = self.b.get(iv);
        let body = self.b.join(0);
        let more = self.b.cmp(Cc::Ult, i, n);
        self.b.branch(more, body, done, Hint::None);
        self.b.seal(body);
        let next = self.b.join(0);
        if !self.b.dead() {
            let (x, y) = (self.elem_addr(pa, i, el), self.elem_addr(pb, i, el));
            f(self, (Place::Mem(x), el), (Place::Mem(y), el), next);
        }
        self.b.seal(next);
        if !self.b.dead() {
            let one = self.b.size(1);
            let k = self.b.bin(B::Add, i, one);
            self.b.set(iv, k);
        }
        self.b.loop_end();
        self.b.seal(done);
    }

    fn order(&mut self, a: Side, b: Side, floats: Floats) -> Value {
        let end = self.b.join(1);
        self.order_into(a, b, end, floats);
        self.b.seal(end)[0]
    }
    fn order_into(&mut self, a: Side, b: Side, end: JoinId, floats: Floats) {
        let (a, b) = (self.through(a.0, a.1), self.through(b.0, b.1));
        let (a, b) = ((self.settle(a.0, a.1), a.1), (self.settle(b.0, b.1), b.1));
        if self.b.dead() {
            return;
        }
        match a.1.ty.kind() {
            TyKind::Tuple(ts) => {
                for i in 0..ts.len() as u32 {
                    let (x, y) = (self.field(a.0, a.1, i), self.field(b.0, b.1, i));
                    let c = self.order(x, y, floats);
                    self.stop_unless_equal(c, end);
                }
                let c = self.b.iconst(Type::I8, EQUAL);
                self.b.goto(end, &[c]);
            }
            TyKind::Slice(_) | TyKind::Str | TyKind::Array(..) => {
                let (pa, na, el) = self.elements(a.0, a.1);
                let (pb, nb, _) = self.elements(b.0, b.1);
                let shorter = self.b.bin(B::UMin, na, nb);
                if el.ty == Ty::U8 {
                    let shorter = self.b.wide(shorter);
                    let c = self.b.ins(Inst::MemCmp(pa, pb, shorter));
                    let zero = self.b.iconst(Type::I32, 0);
                    let c = self.three_way(Ty::I32, c, zero, floats);
                    self.stop_unless_equal(c, end);
                } else {
                    self.each_pair(pa, pb, shorter, el, |s, x, y, next| {
                        let c = s.order(x, y, floats);
                        s.stop_unless_equal(c, end);
                        s.b.goto(next, &[]);
                    });
                }
                let c = self.three_way(Ty::USIZE, na, nb, floats);
                self.b.goto(end, &[c]);
            }
            _ if matches!(a.1.kind, Kind::Scalar) && a.1.n() == 1 => {
                let (x, y) = (self.read(a.0, a.1)[0], self.read(b.0, b.1)[0]);
                let c = self.three_way(a.1.ty, x, y, floats);
                self.b.goto(end, &[c]);
            }
            _ => {
                let ol = self.lay(Ty::adt(self.cx.lang.ordering, &[]));
                let r = self.call_method(self.cx.lang.ord, "cmp", a, vec![(b, Mode::Read)], ol);
                let v = self.read(r, ol);
                self.b.goto(end, &v);
            }
        }
    }
    fn stop_unless_equal(&mut self, c: Value, end: JoinId) {
        if self.b.dead() {
            return;
        }
        let next = self.b.join(0);
        let k = self.b.iconst(Type::I8, EQUAL);
        let same = self.b.cmp(Cc::Eq, c, k);
        self.b.branch_with(same, next, &[], end, &[c], Hint::None);
        self.b.seal(next);
    }
    fn three_way(&mut self, t: Ty, x: Value, y: Value, floats: Floats) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        if crate::half::float_of(t).is_some() {
            return self.three_way_floats(t, x, y, floats);
        }
        let less = self.compare_scalars(BinOp::Lt, t, x, y);
        let equal = self.compare_scalars(BinOp::Eq, t, x, y);
        let [l, e, g] = [LESS, EQUAL, GREATER].map(|k| self.b.iconst(Type::I8, k));
        let rest = self.b.select(equal, e, g);
        self.b.select(less, l, rest)
    }

    fn three_way_floats(&mut self, t: Ty, x: Value, y: Value, floats: Floats) -> Value {
        let below = self.compare_scalars(BinOp::Lt, t, x, y);
        let above = self.compare_scalars(BinOp::Gt, t, x, y);
        let [less, equal, greater, unordered] = [LESS, EQUAL, GREATER, UNORDERED].map(|k| self.b.iconst(Type::I8, k));
        let (left, right) = (self.compare_scalars(BinOp::Eq, t, x, x), self.compare_scalars(BinOp::Eq, t, y, y));
        let rest = match floats {
            Floats::Partial => {
                let both = self.b.bin(B::And, left, right);
                self.b.select(both, equal, unordered)
            }
            Floats::Total => {
                let same = self.b.cmp(Cc::Eq, left, right);
                let apart = self.b.select(left, less, greater);
                self.b.select(same, equal, apart)
            }
        };
        let rest = self.b.select(above, greater, rest);
        self.b.select(below, less, rest)
    }

    fn call_method(&mut self, trait_: DefId, name: &str, this: Side, args: Vec<(Side, Mode)>, l: Lay) -> Place {
        let mut ops = vec![Operand { place: this.0, lay: this.1, mode: Mode::Read }];
        ops.extend(args.into_iter().map(|((place, lay), mode)| Operand { place, lay, mode }));
        let Some((def, targs)) = self.find_method(trait_, name, this.1.ty) else {
            self.unsupported(&format!("`{name}` on `{}`, which has no implementation of it,", self.cx.p.ty_str(this.1.ty)));
            return self.dead_place(l);
        };
        let out = self.frames[self.fr].out;
        self.call_def(def, targs, ops, l, None, out)
    }

    pub fn builtin_method(&mut self, method: DefId, targs: Tys, args: &[Arg], l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        let ops = self.arguments(Callee::Fn { def: method, args: targs }, args);
        self.builtin_with(method, targs, ops, l, dst, on_fail)
    }
    pub fn builtin_with(&mut self, method: DefId, targs: Tys, ops: Vec<Operand>, l: Lay, dst: Option<Addr>, on_fail: usize) -> Place {
        if self.b.dead() {
            return self.dead_place(l);
        }
        let trait_ = self.cx.p.defs[method].parent;
        let name = self.cx.p.defs[method].name;
        let side = |o: &Operand| (o.place, o.lay);
        if trait_ == self.cx.lang.eq {
            let v = self.compare(BinOp::Eq, ops[0].place, ops[0].lay, ops[1].place, ops[1].lay);
            return Place::Val(Vals::of(&[v]));
        }
        if trait_ == self.cx.lang.ord {
            let v = self.order(side(&ops[0]), side(&ops[1]), Floats::Total);
            return Place::Val(Vals::of(&[v]));
        }
        if trait_ == self.cx.lang.hash {
            self.hash_structure(side(&ops[0]), ops[1]);
            return Self::unit();
        }
        if trait_ == self.cx.lang.iter
            && let TyKind::Opaque(def, args) = targs[0].kind()
        {
            let (p, il) = self.through(ops[0].place, ops[0].lay);
            let key = crate::cx::InstKey { def, part: Part::Next, args };
            let p = self.settle(p, il);
            let r = self.call_inst(key, &[Operand { place: p, lay: il, mode: Mode::Mut }], &[], l, dst, on_fail);
            if let Place::Mem(a) = p
                && a.temp
                && self.ends(il)
            {
                self.close_iterator(il.ty, a);
            }
            return r;
        }
        self.unsupported(&format!("`{name}` on `{}`", self.cx.p.ty_str(targs[0])));
        self.dead_place(l)
    }
    fn hash_structure(&mut self, a: Side, hasher: Operand) {
        let (p, l) = self.through(a.0, a.1);
        let p = self.settle(p, l);
        if self.b.dead() {
            return;
        }
        if self.find_method(self.cx.lang.hash, "hash", l.ty).is_some() {
            let unit = self.lay(Ty::UNIT);
            self.call_method(self.cx.lang.hash, "hash", (p, l), vec![((hasher.place, hasher.lay), Mode::Mut)], unit);
            return;
        }
        match l.ty.kind() {
            TyKind::Tuple(ts) => {
                for i in 0..ts.len() as u32 {
                    let f = self.field(p, l, i);
                    self.hash_structure(f, hasher);
                }
            }
            TyKind::Array(..) | TyKind::Slice(_) => {
                let (ptr, n, el) = self.elements(p, l);
                let ul = self.lay(Ty::USIZE);
                if matches!(l.ty.kind(), TyKind::Slice(_)) {
                    self.hash_structure((Place::Val(Vals::of(&[n])), ul), hasher);
                }
                self.each_pair(ptr, ptr, n, el, |s, x, _, next| {
                    s.hash_structure(x, hasher);
                    s.b.goto(next, &[]);
                });
            }
            _ => self.unsupported(&format!("hashing a value of type `{}`", self.cx.p.ty_str(l.ty))),
        }
    }
}
