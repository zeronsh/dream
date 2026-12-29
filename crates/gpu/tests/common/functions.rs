use super::{Engine, on_card, plain, tamed};
use dream_base::Span;
use dream_gpu::{Access, Code, Fails, Input, Interface, Ready, Output, Stage, Target, Tongue, Vulkan, joined, ready};
use dream_interp::rng::Rng;
use dream_interp::{Limits, Machine, NoHost, Outcome};
use dream_ir::*;

const FUEL: u64 = 40_000;
pub const WORDS: usize = 6;
const COLORS: usize = 4;
const CELLS: u32 = 6;
const KINDS: [Type; 7] = [Type::I32, Type::I32, Type::I32, Type::F32, Type::F32, Type::I64, Type::B1];

#[derive(Clone)]
pub struct Program {
    pub module: Module,
    pub entry: FuncId,
    pub is_picture: bool,
    pub given: Vec<Vec<u8>>,
    pub cells: Vec<u8>,
    writes_cells: bool,
}

#[derive(Clone, Copy)]
enum Taken {
    One(Type),
    Fields([Type; 5], usize, bool),
    Cells,
}

#[derive(Clone)]
struct Cells {
    parts: Vec<Type>,
    is_written: bool,
}

impl Cells {
    fn stride(&self) -> u32 {
        self.parts.len() as u32 * 4
    }
    fn size(&self) -> usize {
        (CELLS as usize + 1) * self.stride() as usize
    }
}

#[derive(Clone)]
struct Helper {
    id: FuncId,
    params: Vec<Taken>,
    rets: Vec<Type>,
}

struct Make<'a> {
    r: &'a mut Rng,
    f: Function,
    cur: Block,
    vals: Vec<(Type, Value)>,
    vars: Vec<(Type, Value, i32)>,
    lists: Vec<(Value, u32, bool)>,
    cells: &'a Cells,
    at_cells: Option<(Value, bool)>,
    tables: &'a [(GlobalId, u32)],
    helpers: &'a [Helper],
    lent: Vec<(Value, i32, Type)>,
    left: i32,
    depth: u32,
    is_entry: bool,
    loops: u32,
    spans: &'a mut u32,
}

impl Make<'_> {
    fn b(&mut self) -> Builder<'_> {
        Builder::at(&mut self.f, self.cur)
    }
    fn traps(&mut self, op: Inst) -> Option<Value> {
        *self.spans += 1;
        let at = Span::new(*self.spans, *self.spans + 1);
        let i = self.b().emit(op);
        self.f.spans[i] = at;
        (self.f.insts[i].count > 0).then_some(self.f.insts[i].first)
    }
    fn check(&mut self, cond: Value, code: TrapCode) {
        self.traps(Inst::Check(cond, code));
    }
    fn constant(&mut self, ty: Type) -> Value {
        let (k, x) = (self.r.pick(&[0, 1, 2, 3, 7, 15, 31, 255, 0xffff, -1, i32::MIN as i64, i32::MAX as i64]), self.r.pick(&[0.0, 0.5, 1.0, -1.0, 2.5, 100.0, 4096.0, 3e9, 1e10]));
        match ty {
            Type::F32 => self.b().f32(x),
            Type::B1 => self.b().iconst(ty, k & 1),
            _ => self.b().iconst(ty, k),
        }
    }
    fn value(&mut self, ty: Type) -> Value {
        if self.r.chance(35)
            && let Some((_, p, at)) = self.any(|m| m.vars.iter().filter(|v| v.0 == ty).copied().collect())
        {
            return self.b().load(ty, p, at);
        }
        if self.r.chance(85)
            && let Some((_, v)) = self.any(|m| m.vals.iter().filter(|v| v.0 == ty).copied().collect())
        {
            return v;
        }
        self.constant(ty)
    }
    fn any<T: Copy>(&mut self, all: impl Fn(&Self) -> Vec<T>) -> Option<T> {
        let all = all(self);
        (!all.is_empty()).then(|| self.r.pick(&all))
    }
    fn keep(&mut self, v: Value) {
        self.vals.push((self.f.ty(v), v));
    }
    fn masked(&mut self, v: Value, mask: i64) -> Value {
        let ty = self.f.ty(v);
        let mask = self.b().iconst(ty, mask);
        self.b().bin(BinOp::And, v, mask)
    }
    fn whole(&mut self, ty: Type) -> Value {
        use BinOp::*;
        let (a, b) = (self.value(ty), self.value(ty));
        let bits = ty.scalar_bits() as i64;
        match self.r.below(12) {
            0..5 => {
                let op = self.r.pick(&[Add, Add, Sub, Mul, And, Or, Xor, SMin, SMax, UMin, UMax]);
                self.b().bin(op, a, b)
            }
            5 | 6 => {
                let by = self.masked(b, bits - 1);
                let op = self.r.pick(&[Shl, LShr, AShr]);
                self.b().bin(op, a, by)
            }
            7 if ty == Type::I32 => {
                let one = self.b().iconst(ty, 1);
                let by = self.b().bin(Or, b, one);
                let op = self.r.pick(&[UDiv, URem]);
                self.b().bin(op, a, by)
            }
            8 if ty == Type::I32 => {
                let by = self.r.range(1, 9) as i64;
                let by = self.b().iconst(ty, by);
                let op = self.r.pick(&[SDiv, SRem]);
                self.b().bin(op, a, by)
            }
            9 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Popcnt, UnOp::Clz]);
                self.b().un(op, a)
            }
            10 => {
                let (a, b) = (self.masked(a, 0xffff), self.masked(b, if ty == Type::I32 { 0x7fff_ffff } else { 0xffff }));
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub]);
                self.traps(Inst::Ck(op, a, b)).unwrap()
            }
            _ => self.b().bin(Add, a, b),
        }
    }
    fn number(&mut self) -> Value {
        use BinOp::*;
        let (a, b) = (self.value(Type::F32), self.value(Type::F32));
        match self.r.below(10) {
            0..7 => {
                let op = self.r.pick(&[FAdd, FAdd, FSub, FMul, FMul, FDiv, FMin, FMax]);
                self.b().bin(op, a, b)
            }
            7 => {
                let a = self.b().un(UnOp::FAbs, a);
                self.b().un(UnOp::FSqrt, a)
            }
            _ => {
                let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FFloor, UnOp::FTrunc]);
                self.b().un(op, a)
            }
        }
    }
    fn truth(&mut self) -> Value {
        let ty = self.r.pick(&[Type::I32, Type::I32, Type::F32, Type::F32, Type::I64, Type::B1]);
        let (a, b) = (self.value(ty), self.value(ty));
        match ty {
            Type::F32 => {
                let cc = self.r.pick(&[Fcc::Eq, Fcc::Ne, Fcc::Lt, Fcc::Le, Fcc::Gt, Fcc::Ge]);
                self.b().ins(Inst::Fcmp(cc, a, b))
            }
            Type::B1 => {
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]);
                self.b().bin(op, a, b)
            }
            _ => {
                let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Slt, Cc::Sge, Cc::Ult, Cc::Ule]);
                self.b().cmp(cc, a, b)
            }
        }
    }
    fn changed(&mut self) -> Value {
        use CastOp::*;
        let (op, from, to) = self.r.pick(&[
            (Zext, Type::I32, Type::I64),
            (Sext, Type::I32, Type::I64),
            (Trunc, Type::I64, Type::I32),
            (SiToFp, Type::I32, Type::F32),
            (UiToFp, Type::I32, Type::F32),
            (Zext, Type::B1, Type::I32),
            (Bitcast, Type::I32, Type::F32),
            (Bitcast, Type::F32, Type::I32),
            (FpToSi, Type::F32, Type::I32),
            (FpToUi, Type::F32, Type::I32),
        ]);
        let v = self.value(from);
        if matches!(op, FpToSi | FpToUi) && self.r.chance(70) {
            let shift = self.r.pick(&[0.0, 0.0, 4096.0, 0.5]);
            let shift = self.b().f32(shift);
            let v = if self.r.chance(50) { self.b().un(UnOp::FFloor, v) } else { v };
            let v = self.b().bin(BinOp::FAdd, v, shift);
            let (least, most) = if op == FpToSi { (-2147483648.0, 2147483648.0) } else { (-1.0, 4294967296.0) };
            let (least, most) = (self.b().f32(least), self.b().f32(most));
            let low = self.b().ins(Inst::Fcmp(if op == FpToSi { Fcc::Ge } else { Fcc::Gt }, v, least));
            let high = self.b().ins(Inst::Fcmp(Fcc::Lt, v, most));
            if self.r.chance(50) {
                let both = self.b().bin(BinOp::And, low, high);
                self.check(both, TrapCode::Cast);
            } else {
                self.check(low, TrapCode::Cast);
                self.check(high, TrapCode::Cast);
            }
            return self.b().cast(op, to, v);
        }
        self.b().cast(op, to, v)
    }
    fn chosen(&mut self) -> Value {
        let ty = self.r.pick(&KINDS);
        let (c, a, b) = (self.truth(), self.value(ty), self.value(ty));
        self.b().ins(Inst::Select(c, a, b))
    }
    fn place(&mut self, len: u32) -> Value {
        let at = self.value(Type::I32);
        let at = match self.r.below(4) {
            0 => self.masked(at, 7),
            _ => {
                let len = self.b().iconst(Type::I32, len as i64);
                self.b().bin(BinOp::URem, at, len)
            }
        };
        if self.r.chance(60) {
            let len = self.b().iconst(Type::I32, len as i64);
            let fits = self.b().cmp(Cc::Ult, at, len);
            self.check(fits, TrapCode::Bounds);
            return self.b().cast(CastOp::Zext, Type::I64, at);
        }
        let last = self.b().iconst(Type::I32, len as i64 - 1);
        let at = self.b().bin(BinOp::UMin, at, last);
        self.b().cast(CastOp::Zext, Type::I64, at)
    }
    fn listed(&mut self) {
        let Some((p, len, _)) = self.any(|m| m.lists.clone()) else { return };
        let at = self.place(len);
        let ty = self.r.pick(&[Type::I32, Type::F32]);
        let p = self.b().addr(p, at, 4, 0);
        let v = self.b().load(ty, p, 0);
        self.keep(v);
    }
    fn cell(&mut self) {
        let Some((p, may_write)) = self.at_cells else { return };
        let at = self.place(CELLS);
        let part = self.r.below(self.cells.parts.len());
        let ty = if self.r.chance(90) { self.cells.parts[part] } else { self.r.pick(&[Type::I32, Type::F32]) };
        let stride = self.cells.stride();
        let p = self.b().addr(p, at, stride, part as i32 * 4);
        if may_write && self.r.chance(30) {
            let v = self.value(ty);
            self.b().store(v, p, 0);
        }
        let v = self.b().load(ty, p, 0);
        self.keep(v);
    }
    fn write(&mut self) {
        let Some((p, len, _)) = self.any(|m| m.lists.iter().filter(|l| l.2).copied().collect()) else { return };
        let at = self.place(len);
        let ty = self.r.pick(&[Type::I32, Type::F32]);
        let v = self.value(ty);
        let p = self.b().addr(p, at, 4, 0);
        self.b().store(v, p, 0);
    }
    fn home(&mut self, size: u32, align: u32) -> Value {
        let slot = self.b().slot(size, align);
        let entry = Function::ENTRY;
        let i = self.f.make_inst(Inst::SlotAddr(slot, 0), &[Type::PTR], Span::NONE);
        self.f.blocks[entry].insts.insert(0, i);
        self.f.insts[i].first
    }
    fn list(&mut self) {
        let len = self.r.range(3, 9) as u32;
        let p = self.home(len * 4, 4);
        let table = self.any(|m| m.tables.iter().filter(|t| t.1 >= len).copied().collect());
        let size = self.b().i64(len as i64 * 4);
        if let Some((g, _)) = table.filter(|_| self.r.chance(50)) {
            let from = self.b().ins(Inst::GlobalAddr(g, 0));
            self.b().emit(Inst::MemCopy(p, from, size, 2));
        } else {
            let zero = self.b().iconst(Type::I8, 0);
            self.b().emit(Inst::MemSet(p, zero, size, 2));
        }
        self.lists.push((p, len, true));
    }
    fn var(&mut self) {
        let ty = self.r.pick(&KINDS);
        let (p, v) = (self.home(8, 8), self.value(ty));
        self.b().store(v, p, 0);
        self.vars.push((ty, p, 0));
    }
    fn call(&mut self) {
        let known = self.helpers.iter().filter(|h| self.at_cells.is_some() || !h.params.iter().any(|p| matches!(p, Taken::Cells))).collect::<Vec<_>>();
        if known.is_empty() {
            return;
        }
        let h = known[self.r.below(known.len())].clone();
        let (mut args, mut back) = (vec![], vec![]);
        for p in &h.params {
            match p {
                Taken::One(ty) => args.push(self.value(*ty)),
                Taken::Cells => {
                    let p = self.at_cells.unwrap().0;
                    let stride = self.cells.stride() as i32;
                    let is_moved = self.is_entry && self.r.chance(8);
                    args.push(if is_moved { self.b().ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: stride }) } else { p });
                }
                Taken::Fields(fields, n, is_changed) => {
                    let p = self.home(*n as u32 * 4, 4);
                    for (k, ty) in fields[..*n].iter().enumerate() {
                        let v = self.value(*ty);
                        self.b().store(v, p, k as i32 * 4);
                        back.extend(is_changed.then_some((*ty, p, k as i32 * 4)));
                    }
                    args.push(p);
                }
            }
        }
        let got = self.b().call(Callee::Func(h.id), &h.rets, &args);
        got.into_iter().for_each(|v| self.keep(v));
        for (ty, p, at) in back {
            let v = self.b().load(ty, p, at);
            self.keep(v);
        }
    }
    fn within(&mut self, steps: usize) -> bool {
        let (vals, vars, lists) = (self.vals.len(), self.vars.len(), self.lists.len());
        self.depth += 1;
        let goes_on = self.steps(steps);
        self.depth -= 1;
        self.vals.truncate(vals);
        self.vars.truncate(vars);
        self.lists.truncate(lists);
        goes_on
    }
    fn choice(&mut self) {
        let c = self.truth();
        let (then, els, join) = (self.b().block(), self.b().block(), self.b().block());
        self.b().br(c, then, &[], els, &[]);
        for (b, may) in [(then, 100), (els, 40)] {
            self.cur = b;
            let steps = if self.r.chance(may) { self.r.range(1, 4) } else { 0 };
            if self.within(steps) {
                self.b().jump(join, &[]);
            }
        }
        self.cur = join;
    }
    fn turns(&mut self) {
        let p = self.home(4, 4);
        let limit = match self.r.below(3) {
            0 => {
                let v = self.value(Type::I32);
                self.masked(v, 7)
            }
            _ => {
                let n = self.r.range(1, 7) as i64;
                self.b().iconst(Type::I32, n)
            }
        };
        let zero = self.b().iconst(Type::I32, 0);
        self.b().store(zero, p, 0);
        let (head, body, next, exit) = (self.b().block(), self.b().block(), self.b().block(), self.b().block());
        self.b().jump(head, &[]);
        self.cur = head;
        let at = self.b().load(Type::I32, p, 0);
        let goes = self.b().cmp(Cc::Ult, at, limit);
        self.b().br(goes, body, &[], exit, &[]);
        self.cur = body;
        self.keep(at);
        let steps = self.r.range(2, 6);
        self.loops += 1;
        if self.within(steps) {
            if self.r.chance(30) {
                let c = self.truth();
                self.b().br(c, exit, &[], next, &[]);
            } else {
                self.b().jump(next, &[]);
            }
        }
        self.loops -= 1;
        self.vals.pop();
        self.cur = next;
        let at = self.b().load(Type::I32, p, 0);
        let one = self.b().iconst(Type::I32, 1);
        let at = self.b().bin(BinOp::Add, at, one);
        self.b().store(at, p, 0);
        self.b().jump(head, &[]);
        self.cur = exit;
    }
    fn steps(&mut self, many: usize) -> bool {
        for _ in 0..many {
            self.left -= 1;
            if self.left < 0 {
                return true;
            }
            match self.r.below(30) {
                0..6 => {
                    let v = self.number();
                    self.keep(v);
                }
                6..10 => {
                    let v = self.whole(Type::I32);
                    self.keep(v);
                }
                10 => {
                    let v = self.whole(Type::I64);
                    self.keep(v);
                }
                11..14 => {
                    let v = self.changed();
                    self.keep(v);
                }
                14 => {
                    let v = self.chosen();
                    self.keep(v);
                }
                15 => {
                    let v = self.truth();
                    self.keep(v);
                }
                16 => self.var(),
                17 | 18 => {
                    if let Some((ty, p, at)) = self.any(|m| m.vars.clone()) {
                        let v = self.value(ty);
                        self.b().store(v, p, at);
                    }
                }
                19 if self.depth < 3 => self.list(),
                20 => self.listed(),
                21 => if self.at_cells.is_some() { self.cell() } else { self.listed() },
                22 => self.write(),
                23 | 24 if self.depth < 3 => self.choice(),
                25 if self.depth < 3 && self.loops < 2 => self.turns(),
                26 | 27 if self.loops < 2 => self.call(),
                28 => {
                    let v = self.value(Type::I32);
                    let v = self.masked(v, 15);
                    let k = self.r.below(16) as i64;
                    let k = self.b().iconst(Type::I32, k);
                    let fine = self.b().cmp(Cc::Ne, v, k);
                    self.check(fine, TrapCode::Assert);
                }
                29 if self.depth > 0 && self.r.chance(50) => {
                    self.ends();
                    return false;
                }
                _ => {}
            }
        }
        true
    }
    fn ends(&mut self) {
        for (p, at, ty) in self.lent.clone() {
            if self.r.chance(40) {
                let v = self.value(ty);
                self.b().store(v, p, at);
            }
        }
        let rets = self.f.sig.rets.clone();
        let all: Vec<Value> = rets.iter().map(|ty| self.value(*ty)).collect();
        self.b().ret(&all);
    }
    fn word(&mut self, v: Value) -> Value {
        match self.f.ty(v) {
            Type::I64 => {
                let by = self.b().i64(32);
                let high = self.b().bin(BinOp::LShr, v, by);
                let v = self.b().bin(BinOp::Xor, v, high);
                self.b().cast(CastOp::Trunc, Type::I32, v)
            }
            Type::F32 => self.b().cast(CastOp::Bitcast, Type::I32, v),
            Type::B1 => self.b().cast(CastOp::Zext, Type::I32, v),
            _ => v,
        }
    }
    fn mixed(&mut self) -> Vec<Value> {
        let mut all = vec![];
        for k in 0..COLORS {
            let mut sum = self.b().iconst(Type::I32, k as i64);
            for (n, (_, v)) in self.vals.clone().into_iter().enumerate().filter(|(n, _)| n % COLORS == k) {
                let v = self.word(v);
                let by = self.b().iconst(Type::I32, (n as i64 % 9) * 2 + 1);
                let v = self.b().bin(BinOp::Mul, v, by);
                sum = self.b().bin(BinOp::Xor, sum, v);
            }
            all.push(sum);
        }
        all
    }
}

fn helper(m: &mut Module, r: &mut Rng, tables: &[(GlobalId, u32)], known: &[Helper], cells: &Cells, spans: &mut u32) -> Helper {
    let mut params: Vec<Taken> = (0..r.range(1, 6)).map(|_| Taken::One(r.pick(&KINDS))).collect();
    if r.chance(30) {
        let (n, fields) = (r.range(1, 5), std::array::from_fn(|_| r.pick(&[Type::I32, Type::F32])));
        params.insert(r.below(params.len() + 1), Taken::Fields(fields, n, r.chance(60)));
    }
    if r.chance(40) {
        params.insert(r.below(params.len() + 1), Taken::Cells);
    }
    let rets: Vec<Type> = (0..r.pick(&[1, 1, 1, 2, 3])).map(|_| r.pick(&KINDS)).collect();
    let of = |p: &Taken| match p {
        Taken::One(ty) => Param::new(*ty),
        Taken::Cells => Param { flags: Param::NONNULL, align_log2: 2, ..Param::new(Type::PTR) },
        Taken::Fields(_, n, is_changed) => {
            Param { flags: Param::NONNULL | if *is_changed { Param::NOALIAS } else { Param::NOALIAS | Param::READONLY }, align_log2: 2, deref: *n as u32 * 4, ..Param::new(Type::PTR) }
        }
    };
    let sig = Sig { params: params.iter().map(of).collect(), rets: rets.clone(), ..Sig::default() };
    let attrs = FuncAttrs { inline: if r.chance(60) { Inline::Never } else { Inline::Auto }, ..FuncAttrs::default() };
    let id = m.declare(format!("helper{}", known.len()), sig.clone(), attrs.clone());
    let mut f = Function { sig, attrs, ..Function::default() };
    Builder::start(&mut f);
    let taken = f.blocks[Function::ENTRY].params.clone();
    let (mut vals, mut vars, mut lists, mut lent, mut at_cells) = (vec![], vec![], vec![], vec![], None);
    for (v, p) in taken.iter().zip(&params) {
        match p {
            Taken::One(ty) => vals.push((*ty, *v)),
            Taken::Cells => at_cells = Some((*v, cells.is_written && r.chance(30))),
            Taken::Fields(fields, n, is_changed) => {
                lists.extend(r.chance(40).then_some((*v, *n as u32, *is_changed)));
                for (k, ty) in fields[..*n].iter().enumerate() {
                    if *is_changed {
                        vars.push((*ty, *v, k as i32 * 4));
                        lent.push((*v, k as i32 * 4, *ty));
                    } else {
                        let v = Builder::at(&mut f, Function::ENTRY).load(*ty, *v, k as i32 * 4);
                        vals.push((*ty, v));
                    }
                }
            }
        }
    }
    let left = r.pick(&[4, 8, 12, 20, 30]);
    let mut x = Make { r, f, cur: Function::ENTRY, vals, vars, lists, cells, at_cells, tables, helpers: known, lent, left, depth: 0, is_entry: false, loops: 0, spans };
    x.lend_tables();
    x.cell();
    if x.steps(30) {
        x.ends();
    }
    let f = x.f;
    m.define(id, f);
    *spans += 1;
    m.decls[id].span = Span::new(*spans, *spans + 1);
    Helper { id, params, rets }
}

impl Make<'_> {
    fn lend_tables(&mut self) {
        for (g, len) in self.tables {
            if self.r.chance(30) {
                let p = self.b().ins(Inst::GlobalAddr(*g, 0));
                self.lists.push((p, *len, false));
            }
        }
    }
}

pub fn generate(seed: u64, is_picture: bool) -> Program {
    let mut r = Rng::new(seed ^ 0xf0c7_1045);
    let mut m = Module::default();
    let tables: Vec<(GlobalId, u32)> = (0..r.below(3))
        .map(|k| {
            let len = r.range(3, 12) as u32;
            let data = (0..len).flat_map(|_| (if r.chance(50) { r.below(40) as u32 } else { (r.below(64) as f32 * 0.25 - 4.0).to_bits() }).to_le_bytes()).collect();
            (m.globals.push(Global { name: format!("table{k}"), data, zeroed: 0, align_log2: 2, writable: false, relocs: vec![] }), len)
        })
        .collect();
    let cells = Cells { parts: (0..r.pick(&[1, 1, 2, 4])).map(|_| r.pick(&[Type::I32, Type::F32])).collect(), is_written: r.chance(12) };
    let writes_cells = cells.is_written;
    let (mut helpers, mut spans) = (vec![], 0);
    for _ in 0..r.range(1, 4) {
        let h = helper(&mut m, &mut r, &tables, &helpers, &cells, &mut spans);
        helpers.push(h);
    }
    let given = Param { flags: Param::NOALIAS | Param::NONNULL, align_log2: 4, deref: WORDS as u32 * 4, ..Param::new(Type::PTR) };
    let out = Param { flags: Param::NOALIAS | Param::NONNULL, align_log2: 2, ..Param::new(Type::PTR) };
    let read = Param { flags: Param::NOALIAS | Param::NONNULL | if writes_cells { 0 } else { Param::READONLY }, align_log2: 2, ..Param::new(Type::PTR) };
    let sig = Sig { params: if is_picture { vec![read, given] } else { vec![out, read, given] }, rets: if is_picture { [vec![Type::B1], vec![Type::F32; COLORS]].concat() } else { vec![] }, ..Sig::default() };
    let attrs = FuncAttrs::default();
    let entry = m.declare("shader", sig.clone(), attrs.clone());
    let mut f = Function { sig, attrs, ..Function::default() };
    Builder::start(&mut f);
    let taken = f.blocks[Function::ENTRY].params.clone();
    let given = *taken.last().unwrap();
    let left = r.range(6, 24) as i32;
    let mut x = Make { r: &mut r, f, cur: Function::ENTRY, vals: vec![], vars: vec![], lists: vec![], cells: &cells, at_cells: Some((taken[taken.len() - 2], writes_cells)), tables: &tables, helpers: &helpers, lent: vec![], left, depth: 1, is_entry: true, loops: 0, spans: &mut spans };
    let mut read = |ty: Type, k: usize| {
        let v = x.b().load(ty, given, k as i32 * 4);
        x.keep(v);
    };
    (0..3).for_each(|k| read(Type::I32, k));
    (3..WORDS).for_each(|k| read(Type::F32, k));
    x.lend_tables();
    for _ in 0..x.r.range(2, 5) {
        x.call();
        if x.r.chance(60) {
            x.within_the_entry();
        }
    }
    let all = x.mixed();
    if is_picture {
        let keeps = if x.r.chance(60) { x.b().iconst(Type::B1, 1) } else { x.truth() };
        let all: Vec<Value> = all
            .into_iter()
            .map(|v| {
                let v = x.masked(v, 0xffff);
                x.b().cast(CastOp::UiToFp, Type::F32, v)
            })
            .collect();
        x.b().ret(&[vec![keeps], all].concat());
    } else {
        all.into_iter().enumerate().for_each(|(k, v)| x.b().store(v, taken[0], k as i32 * 4));
        x.b().ret(&[]);
    }
    let f = x.f;
    m.define(entry, f);
    let word = |r: &mut Rng, k: usize| match k {
        0..3 if r.chance(70) => r.below(20) as u32,
        0..3 => r.int(32) as u32,
        _ if r.chance(80) => ((r.below(256) as f32 - 64.0) * 0.25).to_bits(),
        _ => r.float_bits(true) as u32,
    };
    let given = (0..4).map(|_| (0..WORDS).flat_map(|k| word(&mut r, k).to_le_bytes()).collect()).collect();
    let cells = (0..cells.size() / 4).flat_map(|k| word(&mut r, if cells.parts[k % cells.parts.len()] == Type::I32 { 0 } else { 3 }).to_le_bytes()).collect();
    Program { module: m, entry, is_picture, given, cells, writes_cells }
}

impl Make<'_> {
    fn within_the_entry(&mut self) {
        let many = self.r.range(1, 4);
        for _ in 0..many {
            match self.r.below(4) {
                0 => self.keep_going(),
                3 => self.cell(),
                1 => {
                    let v = self.changed();
                    self.keep(v);
                }
                _ => {
                    let v = self.number();
                    self.keep(v);
                }
            }
        }
    }
    fn keep_going(&mut self) {
        let v = self.whole(Type::I32);
        self.keep(v);
        self.listed();
    }
}

pub struct Written {
    pub text: String,
    code: Vec<u32>,
    given: usize,
    pub own: usize,
    pub goes_on: bool,
    troubles: Vec<(TrapCode, Span)>,
}

fn inputs_of(p: &Program) -> Vec<Input> {
    let cells = Input::Buffer { place: 1, access: if p.writes_cells { Access::Writes } else { Access::Reads }, size: (p.cells.len() as u32 / (CELLS + 1)).next_multiple_of(4).max(4) };
    if p.is_picture { vec![cells, Input::Given] } else { vec![Input::Buffer { place: 0, access: Access::Writes, size: 4 }, cells, Input::Given] }
}

fn joined_for(p: &Program, target: &Target) -> Result<Module, String> {
    joined(&p.module, p.entry, &inputs_of(p), &|own, _| own, target, if p.is_picture { Fails::Drops } else { Fails::Tells }).map_err(|e| e.message)
}

pub fn made_ready(p: &Program, target: &Target) -> Result<Ready, String> {
    ready(&joined_for(p, target)?, p.entry, target).map_err(|e| e.message)
}

pub fn written(p: &Program, to: Tongue) -> Result<Written, String> {
    written_for(p, &Target::Text(to))
}

fn written_for(p: &Program, target: &Target) -> Result<Written, String> {
    let inputs = inputs_of(p);
    let m = joined_for(p, target)?;
    verify::module(&m).unwrap_or_else(|e| panic!("joined, it is malformed: {e}\n{}\nfrom\n{}", m, p.module));
    let mut now = ready(&m, p.entry, target).map_err(|e| e.message)?;
    if p.is_picture {
        now.leaves_early(0);
    }
    let trouble = (!p.is_picture && now.stops() > 0).then_some(2);
    let stage = if p.is_picture { Stage::Fragment } else { Stage::Kernel(1) };
    let outputs = if p.is_picture { [Output::Keeps].into_iter().chain((0..COLORS as u8).map(|part| Output::Color { target: 0, part })).collect() } else { vec![] };
    let face = Interface { stage, down: 1, group: 0, inputs, outputs, given: now.reads_of(1 + !p.is_picture as usize, WORDS as u32 * 4).next_multiple_of(16), given_at: 3, count_at: None, trouble };
    let given = face.given as usize;
    let (text, code) = match now.write(&face, if matches!(target, Target::Text(Tongue::Metal)) { "shader" } else { "main" }, target).map_err(|e| e.message)? {
        Code::Text(text) => (text, vec![]),
        Code::Words(code) => (String::new(), code),
        Code::Bytes(code, _) => (String::new(), super::by_direct(&code, given)?),
    };
    if let Some(dir) = std::env::var_os("DREAM_KEEP_SHADERS") {
        std::fs::write(std::path::Path::new(&dir).join("last.text"), format!("{text}\n{}\n=== joined\n{m}\n=== ready\n{}\n=== own\n{}", p.module, now.module, now.own.iter().map(|o| o.1.module.to_string()).collect::<String>())).unwrap();
    }
    let own = m.decls.iter_enumerated().filter(|(g, d)| d.name.starts_with("gpu.own") && m.bodies[*g].is_some()).count();
    Ok(Written { goes_on: text.contains("bad = bad |"), text, code, given, own, troubles: now.troubles.iter().map(|t| (t.code, t.span)).collect() })
}

#[derive(Debug)]
pub enum Expected {
    Gives(Vec<u8>),
    Drops,
    Traps(TrapCode, Span),
}
use Expected::*;

pub fn expected(p: &Program, given: &[u8]) -> Result<Expected, String> {
    let mut x = Machine::with(&p.module, Limits { fuel: FUEL, ..Limits::default() }, Box::new(NoHost)).map_err(|e| format!("{e:?}"))?;
    let given = x.buffer(given, 16).unwrap();
    let out = x.buffer(&[0; COLORS * 4], 16).unwrap();
    let cells = x.buffer(&p.cells, 16).unwrap();
    let args = if p.is_picture { vec![cells, given] } else { vec![out, cells, given] };
    match x.call(p.entry, &args) {
        Outcome::Returned(all) if p.is_picture => Ok(if all[0].bits() & 1 == 0 { Drops } else { Gives(all[1..].iter().flat_map(|v| (v.bits() as u32).to_le_bytes()).collect()) }),
        Outcome::Returned(_) => Ok(Gives(x.read(out, COLORS as u64 * 4).unwrap().0)),
        Outcome::Trapped(code, span) => Ok(Traps(code, span)),
        other => Err(format!("{other:?}")),
    }
}

pub fn fitted(seed: u64, is_picture: bool, which: Engine) -> Program {
    let mut p = generate(seed, is_picture);
    tamed(&mut p.module, which);
    verify::module(&p.module).unwrap_or_else(|e| panic!("malformed: {e}\n{}", p.module));
    p
}

pub fn agrees(w: &Written, is_picture: bool, wanted: &Expected, got: &[u8], trouble: u32) -> Result<(), String> {
    match wanted {
        Drops | Traps(..) if is_picture && trouble != 0 => Ok(()),
        Traps(code, at) if !is_picture && trouble != 0 => {
            let (told, place) = w.troubles[trouble as usize - 1];
            if told == *code && (place == *at || !code.tells_its_place()) { Ok(()) } else { Err(format!("expected {wanted:?}, got {told:?} at {place:?}")) }
        }
        Gives(all) if trouble == 0 && all == got => Ok(()),
        _ => Err(format!("expected {wanted:?}, got {got:?} with trouble {trouble}")),
    }
}

pub fn plainly(seed: u64, is_picture: bool) -> Result<Option<(usize, bool)>, String> {
    plainly_of(&fitted(seed, is_picture, Engine::Plain))
}

pub fn kernel_of(text: &str, given: &[[u32; WORDS]]) -> Program {
    let mut module = dream_ir::parse::parse_module(text).unwrap();
    let mut at = 0;
    let mut next = || {
        at += 2;
        Span::new(at, at + 1)
    };
    module.decls.iter_mut().for_each(|d| d.span = next());
    module.bodies.iter_mut().flatten().flat_map(|f| f.spans.iter_mut()).for_each(|s| *s = next());
    let entry = module.decls.iter_enumerated().find(|d| d.1.name == "shader").unwrap().0;
    Program { module, entry, is_picture: false, given: given.iter().map(|g| g.iter().flat_map(|w| w.to_le_bytes()).collect()).collect(), cells: vec![0; 256], writes_cells: false }
}

pub fn plainly_of(p: &Program) -> Result<Option<(usize, bool)>, String> {
    let is_picture = p.is_picture;
    let w = written(p, Tongue::Metal)?;
    let mut later = None;
    for given in &p.given {
        let Ok(wanted) = expected(p, given) else { return Ok(None) };
        let ask = plain::Ask { text: w.text.clone(), runs: 1, group: 1, given: Some((3, given.clone())), buffers: vec![(0, vec![0; COLORS * 4]), (2, vec![0; 4]), (1, p.cells.clone())] };
        match plain::answer(ask) {
            Ok(got) => agrees(&w, is_picture, &wanted, &got[0], u32::from_le_bytes(got[1][..].try_into().unwrap()))?,
            Err(e) => later = Some(e),
        }
    }
    later.map_or(Ok(Some((w.own, w.goes_on))), Err)
}

pub fn in_chrome(seed: u64) -> Result<Option<usize>, String> {
    on(Engine::Chrome, &fitted(seed, false, Engine::Chrome))
}

pub fn on(which: Engine, p: &Program) -> Result<Option<usize>, String> {
    let mut w = written_for(p, &match which {
        Engine::Vulkan | Engine::Strict => Target::Vulkan(Vulkan { exact: true, keeps_nan: true, ..Vulkan::default() }),
        Engine::Chrome => Target::Text(Tongue::Wgsl),
        Engine::Metal | Engine::Plain => Target::Text(Tongue::Metal),
        Engine::Direct => Target::Direct { exact: true },
    })?;
    if !w.text.is_empty() {
        let mut bytes = w.text.clone().into_bytes();
        bytes.resize(bytes.len().next_multiple_of(4), b' ');
        w.code = bytes.chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
    }
    for given in &p.given {
        let Ok(wanted) = expected(p, given) else { return Ok(None) };
        let mut given = given.clone();
        given.resize(w.given, 0);
        let mut buffers = [vec![0; COLORS * 4], if p.cells.is_empty() { vec![0; 4] } else { p.cells.clone() }, vec![0; 4]];
        on_card(which, &w.code, &given, [1, 1, 1], &mut buffers).map_err(|e| format!("{e}\n{}", w.text))?;
        agrees(&w, false, &wanted, &buffers[0], u32::from_le_bytes(buffers[2][..].try_into().unwrap()))?;
    }
    Ok(Some(w.own))
}
