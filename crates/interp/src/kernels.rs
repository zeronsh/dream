use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const REGIONS: usize = 4;
const REGION: usize = 2304;
const BASE: usize = 128;
const RESULTS: usize = 256;
const MAX_TRIP: i64 = 70;
const WIDEST_GROUP: usize = 28;
const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];

#[derive(Clone, Copy, PartialEq)]
enum Step {
    Up(i64),
    Down,
}

struct Kernel<'a> {
    r: Rng,
    b: Builder<'a>,
    ptrs: Vec<Value>,
    tys: [Type; REGIONS],
    n: Value,
    len: Value,
    vals: Vec<(Type, Value)>,
    i: Value,
    top: Value,
    fixed: Vec<(Type, Value)>,
    writes: [bool; REGIONS],
    exit_block: Block,
    traps: bool,
    size: usize,
    tables: Vec<(GlobalId, usize, Type)>,
    gathers: bool,
    bit: Option<Value>,
    group: usize,
}

pub fn generate(seed: u64) -> Case {
    if seed % 4 == 1 {
        return crate::nests::generate(seed);
    }
    if seed % 32 == 2 {
        return crate::sentinels::generate(seed);
    }
    if seed % 32 == 6 {
        return crate::longest::generate(seed);
    }
    if seed % 16 == 14 {
        return crate::scanners::generate(seed);
    }
    if seed % 16 == 10 {
        return crate::arms::generate(seed);
    }
    let mut r = Rng::new(seed ^ 0x6b65_726e);
    let floats = r.chance(40);
    let narrow = r.chance(50);
    let looks_up = r.chance(15);
    let main_ty = if looks_up && r.chance(80) { Type::I8 } else if floats { r.pick(&[Type::F32, Type::F64]) } else { r.pick(&INTS) };
    let mut tys = [main_ty; REGIONS];
    for t in &mut tys {
        if r.chance(if looks_up { 12 } else if narrow { 20 } else { 40 }) {
            *t = r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64, Type::I32, Type::I8]);
        }
    }
    let overlap = r.chance(25);
    let readonly = [r.chance(60), r.chance(60), false, false];
    let mut at = [0usize; REGIONS];
    for (k, a) in at.iter_mut().enumerate() {
        *a = RESULTS + k * REGION + BASE;
    }
    if overlap {
        let shift = r.pick(&[0usize, 8, 16, 32, 64, 128, 512]);
        at[1] = at[2] + shift;
        tys[1] = tys[2];
    }
    let mut params = vec![];
    for k in 0..REGIONS {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL;
        if !(overlap && (k == 1 || k == 2)) {
            if readonly[k] {
                p.flags |= Param::READONLY;
            }
            if r.chance(70) {
                p.flags |= Param::NOALIAS;
            }
        }
        params.push(p);
    }
    params.push(Param::new(Type::I64));
    params.push(Param::new(Type::I64));
    let extra = [r.pick(&INTS), Type::I32, Type::I64, main_ty];
    params.extend(extra.iter().map(|t| Param::new(*t)));
    if r.chance(12) {
        let k = r.below(REGIONS);
        if !(overlap && (k == 1 || k == 2)) {
            tys[k] = Type::B1;
        }
    }
    let mut m = Module::default();
    let mut tables = vec![];
    if looks_up {
        for k in 0..r.range(1, 3) {
            let ty = if r.chance(20) { Type::B1 } else { Type::I8 };
            let size = if r.chance(50) { r.pick(&[16, 32, 64, 128]) } else { r.range(1, 150) };
            let data = (0..size).map(|_| if ty == Type::B1 { r.below(2) as u8 } else { r.next() as u8 }).collect();
            let g = Global { name: format!("table{k}"), data, zeroed: 0, align_log2: 0, writable: false, relocs: vec![] };
            tables.push((m.globals.push(g), size, ty));
        }
    }
    let mut f = Function { sig: Sig { params: params.clone(), rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let rets = {
        let b = Builder::start(&mut f);
        let ptrs = (0..REGIONS).map(|k| b.param(k)).collect();
        let (n, len) = (b.param(REGIONS), b.param(REGIONS + 1));
        let fixed: Vec<(Type, Value)> = extra.iter().enumerate().map(|(k, t)| (*t, b.param(REGIONS + 2 + k))).collect();
        let writes = std::array::from_fn(|k| !readonly[k] || overlap && k == 1);
        let traps = r.chance(if looks_up { 10 } else { 45 });
        let mut g = Kernel { r: Rng::new(seed), b, ptrs, tys, n, len, vals: vec![], i: Value::NONE, top: n, fixed, writes, exit_block: Block::NONE, traps, size: 0, tables, gathers: false, bit: None, group: 0 };
        g.kernel()
    };
    f.sig.rets = rets.clone();
    let sig = f.sig.clone();
    let id = m.declare("kernel", sig, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);
    let mut p = Param::new(Type::PTR);
    let size = RESULTS + REGIONS * REGION;
    p.flags = Param::NONNULL;
    p.deref = size as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let len = if r.chance(70) { MAX_TRIP } else { r.range(1, MAX_TRIP as usize) as i64 };
    let n = match r.below(10) {
        0 => r.below(4) as i64,
        1 => len + r.below(3) as i64 - 1,
        2 => MAX_TRIP,
        3 => r.pick(&[4, 8, 16, 32, 64]),
        _ => r.range(1, MAX_TRIP as usize) as i64,
    }
    .clamp(0, MAX_TRIP);
    let opaque = r.chance(40);
    {
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let mut args: Vec<Value> = at.iter().map(|a| b.addr(mem, Value::NONE, 1, *a as i32)).collect();
        for (k, x) in [n, len].into_iter().enumerate() {
            args.push(if opaque { b.load(Type::I64, mem, k as i32 * 8) } else { b.i64(x) });
        }
        for t in extra {
            let c = r.below(40) as i64 - 10;
            args.push(match t {
                Type::F32 => b.f32(c as f32 * 0.5),
                Type::F64 => b.f64(c as f64 * 0.5),
                t => b.iconst(t, c),
            });
        }
        let out = b.call(Callee::Func(id), &rets, &args);
        for (k, v) in out.into_iter().enumerate() {
            b.store(v, mem, k as i32 * 8);
        }
        b.ret(&[]);
    }
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    let mut mem = vec![0u8; size];
    if opaque {
        mem[..8].copy_from_slice(&n.to_le_bytes());
        mem[8..16].copy_from_slice(&len.to_le_bytes());
    }
    let extremes = r.chance(25);
    for k in 0..REGIONS {
        let area = &mut mem[RESULTS + k * REGION..RESULTS + (k + 1) * REGION];
        let ty = tys[k];
        for c in area.chunks_mut(ty.bytes() as usize) {
            let v = match ty {
                Type::B1 => r.below(2) as u64,
                t if t.is_float() && extremes && r.chance(20) => crate::edges::extreme(&mut r, t),
                Type::F32 => (((r.below(400) as f32) - 150.0) * 0.25).to_bits() as u64,
                Type::F64 => (((r.below(400) as f64) - 150.0) * 0.25).to_bits(),
                _ if extremes && r.chance(30) => r.int(ty.scalar_bits()),
                _ if extremes => r.next(),
                _ => r.below(60) as u64,
            };
            let n = c.len();
            c.copy_from_slice(&v.to_le_bytes()[..n]);
        }
    }
    Case { module: m, entry, mem }
}

impl Kernel<'_> {
    fn kernel(&mut self) -> Vec<Type> {
        let zero = self.b.i64(0);
        if self.r.chance(60) {
            for k in 0..REGIONS {
                if self.r.chance(80) {
                    let most = self.b.i64(MAX_TRIP);
                    let c = self.b.cmp(Cc::Ule, self.n, most);
                    self.b.emit(Inst::Assume(c));
                    self.b.emit(Inst::Valid(self.ptrs[k], self.n, self.tys[k].bytes()));
                }
            }
        }
        self.gathers = self.r.chance(8);
        self.traps &= !self.gathers;
        if self.gathers || self.r.chance(15) {
            self.n = self.small_bound();
            self.top = self.n;
        }
        if self.r.chance(4) {
            return self.lowest_bits();
        }
        if self.r.chance(6) {
            return self.groups();
        }
        let outer = self.r.chance(12);
        if !outer {
            return self.finish();
        }
        let (head, body, done) = (self.b.block(), self.b.block(), self.b.block());
        self.b.jump(head, &[zero]);
        self.b.switch_to(head);
        let j = self.b.f.add_param(head, Type::I64);
        let times = self.b.i64(3);
        let c = self.b.cmp(Cc::Ult, j, times);
        self.b.br(c, body, &[], done, &[]);
        self.b.switch_to(body);
        self.fixed.push((Type::I64, j));
        let old = self.ptrs.clone();
        for k in 0..REGIONS {
            if self.r.chance(50) {
                let w = self.tys[k].bytes();
                let back = self.b.addr(old[k], j, w, 0);
                self.ptrs[k] = back;
            }
        }
        if self.r.chance(50) {
            let reach = self.r.range(2, 9) as i64;
            let reach = self.b.i64(reach);
            self.n = self.b.bin(if self.r.chance(60) { BinOp::Sub } else { BinOp::Add }, reach, j);
            self.top = self.n;
        }
        self.inner();
        let one = self.b.i64(1);
        let next = self.b.bin(BinOp::Add, j, one);
        self.b.jump(head, &[next]);
        self.b.switch_to(done);
        self.b.ret(&[]);
        vec![]
    }
    fn small_bound(&mut self) -> Value {
        let k = self.r.below(20) as i64;
        let (c, one) = (self.b.i64(k), self.b.i64(1));
        match self.r.below(9) {
            7 | 8 => c,
            0 => {
                let less = self.b.cmp(Cc::Ult, self.n, c);
                let wide = self.b.cast(CastOp::Sext, Type::I64, less);
                self.b.bin(BinOp::Add, wide, one)
            }
            1 => {
                let less = self.b.cmp(Cc::Slt, c, self.n);
                let wide = self.b.cast(CastOp::Zext, Type::I64, less);
                self.b.bin(BinOp::Shl, wide, one)
            }
            2 => {
                let odd = self.b.bin(BinOp::And, self.n, one);
                self.b.bin(BinOp::Sub, self.n, odd)
            }
            3 => self.b.bin(BinOp::USubSat, self.n, c),
            4 => self.b.bin(BinOp::UMin, self.n, c),
            5 => self.b.bin(BinOp::LShr, self.n, one),
            _ => {
                let less = self.b.cmp(Cc::Ult, self.n, c);
                self.b.ins(Inst::Select(less, self.n, c))
            }
        }
    }
    fn lowest_bits(&mut self) -> Vec<Type> {
        let ty = self.r.pick(&[Type::I32, Type::I64, Type::I16]);
        let base = self.ptrs[0];
        let mut x = self.b.load(ty, base, 0);
        let (zero, one, less) = (self.b.iconst(ty, 0), self.b.iconst(ty, 1), self.b.iconst(ty, -1));
        let count = self.b.iconst(Type::I64, 5);
        let (head, exit) = (self.b.block(), self.b.block());
        let (rest, seen) = (self.b.f.add_param(head, ty), self.b.f.add_param(head, Type::I64));
        let out = self.b.f.add_param(exit, Type::I64);
        match self.r.below(3) {
            0 => {
                let pre = self.b.block();
                let some = self.b.cmp(Cc::Ne, x, zero);
                self.b.br(some, pre, &[], exit, &[count]);
                self.b.switch_to(pre);
            }
            1 => x = self.b.bin(BinOp::Or, x, one),
            _ => {}
        }
        self.b.jump(head, &[x, count]);
        self.b.switch_to(head);
        let lower = if self.r.chance(50) { self.b.bin(BinOp::Add, rest, less) } else { self.b.bin(BinOp::Sub, rest, one) };
        let next = if self.r.chance(50) { self.b.bin(BinOp::And, rest, lower) } else { self.b.bin(BinOp::And, lower, rest) };
        let step = self.b.i64(1);
        let more = self.b.bin(BinOp::Add, seen, step);
        if self.r.chance(50) {
            let c = self.b.cmp(Cc::Ne, next, zero);
            self.b.br(c, head, &[next, more], exit, &[more]);
        } else {
            let c = self.b.cmp(Cc::Eq, next, zero);
            self.b.br(c, exit, &[more], head, &[next, more]);
        }
        self.b.switch_to(exit);
        self.b.ret(&[out]);
        vec![Type::I64]
    }
    fn groups(&mut self) -> Vec<Type> {
        let (zero, one) = (self.b.i64(0), self.b.i64(1));
        let (body, done) = (self.b.block(), self.b.block());
        let some = self.b.cmp(Cc::Ne, self.n, zero);
        self.b.br(some, body, &[zero], done, &[]);
        self.b.switch_to(body);
        let i = self.b.f.add_param(body, Type::I64);
        self.group = self.r.pick(&[2usize, 3, 3, 3, 4, 5, 6, 6, 7, 8, 12]);
        self.i = i;
        for _ in 0..self.r.pick(&[1, 1, 1, 2]) {
            self.side_by_side();
        }
        let next = self.b.bin(BinOp::Add, i, one);
        let more = self.b.cmp(Cc::Ult, next, self.n);
        self.b.br(more, body, &[next], done, &[]);
        self.b.switch_to(done);
        self.b.ret(&[]);
        vec![]
    }
    fn finish(&mut self) -> Vec<Type> {
        let (out, tys) = self.inner();
        self.b.ret(&out);
        tys
    }
    fn constant(&mut self, ty: Type) -> Value {
        let c = self.r.pick(&[0i64, 1, 2, 3, -1, 5, 7, 16, 100, -20]);
        match ty {
            Type::F32 => self.b.f32(c as f32 * 0.5),
            Type::F64 => self.b.f64(c as f64 * 0.5),
            t => self.b.iconst(t, c),
        }
    }
    fn val(&mut self, ty: Type) -> Value {
        let same: Vec<Value> = self.vals.iter().filter(|x| x.0 == ty).map(|x| x.1).collect();
        if !same.is_empty() && self.r.chance(80) {
            let k = same.len() - 1 - self.r.below(same.len()).min(self.r.below(same.len()));
            return same[k];
        }
        let outer: Vec<Value> = self.fixed.iter().filter(|x| x.0 == ty).map(|x| x.1).collect();
        if !outer.is_empty() && self.r.chance(35) {
            return self.r.pick(&outer);
        }
        let floats: Vec<Value> = self.vals.iter().filter(|x| x.0.is_float()).map(|x| x.1).collect();
        if matches!(ty, Type::I8 | Type::I16 | Type::I32) && !floats.is_empty() && self.r.chance(30) {
            let x = self.r.pick(&floats);
            return self.b.cast(if self.r.chance(80) { CastOp::FpToSi } else { CastOp::FpToUi }, ty, x);
        }
        let others: Vec<(Type, Value)> = self.vals.iter().copied().filter(|x| x.0 != ty && x.0.is_int() == ty.is_int() && x.0 != Type::B1).collect();
        if !others.is_empty() && ty != Type::B1 && self.r.chance(70) {
            let (from, v) = self.r.pick(&others);
            let op = match (from.scalar_bits() < ty.scalar_bits(), ty.is_float()) {
                (true, false) => self.r.pick(&[CastOp::Zext, CastOp::Sext]),
                (false, false) => CastOp::Trunc,
                (true, true) => CastOp::FpExt,
                (false, true) => CastOp::FpTrunc,
            };
            return self.b.cast(op, ty, v);
        }
        if ty.is_float() && self.r.chance(30) {
            let from = self.r.pick(&[Type::I32, Type::I32, Type::I16, Type::I8, Type::I64]);
            let x = self.val(from);
            let op = self.r.pick(&[CastOp::SiToFp, CastOp::SiToFp, CastOp::UiToFp]);
            return self.b.cast(op, ty, x);
        }
        self.constant(ty)
    }
    fn some_ty(&mut self) -> Type {
        if self.vals.is_empty() || self.r.chance(10) {
            let k = self.r.below(REGIONS);
            return self.tys[k];
        }
        let k = self.r.below(self.vals.len());
        self.vals[k].0
    }
    fn cond(&mut self) -> Value {
        let ty = self.some_ty();
        let ty = if ty == Type::B1 { Type::I32 } else { ty };
        let (x, y) = (self.val(ty), self.val(ty));
        if ty.is_float() {
            let cc = self.r.pick(&[Fcc::Lt, Fcc::Ge, Fcc::Eq, Fcc::Le]);
            return self.b.ins(Inst::Fcmp(cc, x, y));
        }
        if self.r.chance(8) {
            return self.member(x);
        }
        if self.r.chance(8) {
            return self.in_turn();
        }
        let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Slt, Cc::Ult, Cc::Sge, Cc::Ugt, Cc::Sle, Cc::Uge]);
        let c = self.b.cmp(cc, x, y);
        if self.size < 3 && self.r.chance(15) {
            self.size += 1;
            let d = self.cond();
            let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]);
            return self.b.bin(op, c, d);
        }
        c
    }
    fn in_turn(&mut self) -> Value {
        let ty = self.r.pick(&[Type::I64, Type::I64, Type::I32, Type::I8]);
        let mut x = if ty == Type::I64 { self.i } else { self.b.cast(CastOp::Trunc, ty, self.i) };
        let by = self.r.pick(&[1i64, 1, 1, 2, 3, 5, 6, -1, 1 << 20]);
        if by != 1 {
            let by = self.b.iconst(ty, by);
            x = self.b.bin(BinOp::Mul, x, by);
        }
        let from = self.r.pick(&[0i64, 0, 0, 1, 3, -1, 6]);
        if from != 0 {
            let from = self.b.iconst(ty, from);
            x = self.b.bin(BinOp::Add, x, from);
        }
        if self.r.chance(25) {
            return self.b.cast(CastOp::Trunc, Type::B1, x);
        }
        let mask = self.r.pick(&[1i64, 1, 2, 3, 3, 6, 7, 8, 15, 63]);
        let mask = self.b.iconst(ty, mask);
        let low = self.b.bin(BinOp::And, x, mask);
        let wanted = self.r.pick(&[0i64, 0, 1, 2, 3]);
        let wanted = self.b.iconst(ty, wanted);
        let cc = self.r.pick(&[Cc::Eq, Cc::Eq, Cc::Ne, Cc::Ult]);
        self.b.cmp(cc, low, wanted)
    }
    fn member(&mut self, x: Value) -> Value {
        let (cc, op) = self.r.pick(&[(Cc::Eq, BinOp::Or), (Cc::Ne, BinOp::And)]);
        let from = self.r.pick(&[-20i64, 0, 0, 32, 90]);
        let tests: Vec<Value> = (0..3 + self.r.below(3))
            .map(|_| {
                let k = from + self.r.below(40) as i64;
                let k = self.b.iconst(self.b.f.ty(x), k);
                self.b.cmp(cc, x, k)
            })
            .collect();
        tests.into_iter().reduce(|a, c| self.b.bin(op, a, c)).unwrap()
    }
    fn place(&mut self, k: usize) -> (Value, i32) {
        let w = self.tys[k].bytes();
        let off = if self.r.chance(35) { self.r.pick(&[-2i32, -1, 1, 2, 3, 4, 8, 9]) } else { 0 };
        let off = off * w as i32;
        let p = self.ptrs[k];
        match self.r.below(12) {
            0 => {
                let two = self.b.i64(2);
                let x = self.b.bin(BinOp::Mul, self.i, two);
                (self.b.addr(p, x, w, 0), off)
            }
            1 => {
                let two = self.b.i64(1);
                let x = self.b.bin(BinOp::Sub, self.top, self.i);
                let x = self.b.bin(BinOp::Sub, x, two);
                (self.b.addr(p, x, w, 0), off)
            }
            2 => {
                let s = self.r.pick(&[2i64, 3, 4]);
                let s = if w == 8 { s.min(3) } else { s };
                let two = self.b.i64(s);
                let x = self.b.bin(BinOp::Mul, self.i, two);
                (self.b.addr(p, x, w, 0), off)
            }
            _ => (self.b.addr(p, self.i, w, 0), off),
        }
    }
    fn load(&mut self) {
        let k = self.r.below(REGIONS);
        let ty = self.tys[k];
        let narrow: Vec<Value> = self.vals.iter().filter(|x| x.0 == Type::I8).map(|x| x.1).collect();
        let (p, off) = if !narrow.is_empty() && self.r.chance(12) {
            let v = self.r.pick(&narrow);
            let mask = self.b.iconst(Type::I8, 63);
            let v = self.b.bin(BinOp::And, v, mask);
            let v = self.b.cast(CastOp::Zext, Type::I64, v);
            (self.b.addr(self.ptrs[k], v, ty.bytes(), 0), 0)
        } else if self.r.chance(10) {
            (self.shared_by_turns(k), 0)
        } else {
            self.place(k)
        };
        let v = self.b.load(ty, p, off);
        self.vals.push((ty, v));
    }
    fn shared_by_turns(&mut self, k: usize) -> Value {
        let from = if self.r.chance(25) { self.r.pick(&[1i64, 2, 7, 8, 64]) } else { 0 };
        let from = self.b.i64(from);
        let turn = if self.r.chance(70) { self.i } else { self.b.bin(BinOp::Add, self.i, from) };
        let mut most_apart = 1;
        let mut at = if self.r.chance(80) {
            let by = self.r.range(1, 7) as i64;
            most_apart = if by > 1 && turn == self.i { 4 } else { 1 };
            let by = self.b.i64(by);
            self.b.bin(BinOp::LShr, turn, by)
        } else {
            let by = self.r.pick(&[3i64, 5, 7, 10, 24]);
            let by = self.b.i64(by);
            self.b.bin(BinOp::UDiv, turn, by)
        };
        if self.traps && self.r.chance(70) {
            let end = if self.r.chance(70) {
                self.len
            } else {
                let few = self.r.range(1, 40) as i64;
                self.b.i64(few)
            };
            let c = match self.r.below(3) {
                0 => self.b.cmp(Cc::Ugt, end, at),
                _ => self.b.cmp(Cc::Ult, at, end),
            };
            self.b.emit(Inst::Check(c, TrapCode::Bounds));
        }
        if self.r.chance(30) {
            let few = self.r.range(1, 5) as i64;
            let few = self.b.i64(few);
            at = self.b.bin(BinOp::Add, at, few);
            most_apart = 1;
        }
        let apart = self.r.range(1, most_apart) as u32;
        self.b.addr(self.ptrs[k], at, self.tys[k].bytes() * apart, 0)
    }
    fn look_up(&mut self) {
        let wholes: Vec<usize> = (0..REGIONS).filter(|k| self.tys[*k].is_int() && self.tys[*k] != Type::B1).collect();
        if wholes.is_empty() {
            return self.load();
        }
        let from = self.r.pick(&wholes);
        let (p, off) = self.place(from);
        let ty = self.tys[from];
        let mut v = self.b.load(ty, p, off);
        let checked = self.traps && self.r.chance(50);
        if !checked {
            let most = self.b.iconst(ty, 63);
            v = self.b.bin(BinOp::And, v, most);
        } else if self.r.chance(30) {
            let most = if ty == Type::I64 { self.len } else { self.b.cast(CastOp::Trunc, ty, self.len) };
            v = self.b.bin(BinOp::UMin, v, most);
        }
        let at = if ty == Type::I64 { v } else { self.b.cast(CastOp::Zext, Type::I64, v) };
        if self.traps {
            let end = match self.r.below(4) {
                0 if !checked => self.b.i64(63),
                1 if !checked => {
                    let far = self.r.pick(&[200i64, 1 << 16, 1 << 32]);
                    let far = self.b.i64(far);
                    self.b.bin(BinOp::Add, self.len, far)
                }
                _ => self.len,
            };
            let c = self.b.cmp(Cc::Ult, at, end);
            self.b.emit(Inst::Check(c, TrapCode::Bounds));
        }
        let k = self.r.below(REGIONS);
        let ty = self.tys[k];
        let p = self.b.addr(self.ptrs[k], at, ty.bytes(), 0);
        let v = self.b.load(ty, p, 0);
        self.vals.push((ty, v));
    }
    fn store(&mut self) {
        let ks: Vec<usize> = (0..REGIONS).filter(|k| self.writes[*k]).collect();
        let k = self.r.pick(&ks);
        let ty = self.tys[k];
        if self.r.chance(12) {
            let two = self.b.i64(2);
            let x = self.b.bin(BinOp::Mul, self.i, two);
            let p = self.b.addr(self.ptrs[k], x, ty.bytes(), 0);
            let (a, b) = (self.val(ty), self.val(ty));
            self.b.store(a, p, 0);
            self.b.store(b, p, ty.bytes() as i32);
            return;
        }
        let (p, off) = self.place(k);
        let v = self.val(ty);
        self.b.store(v, p, off);
    }
    fn members(&mut self) {
        let ks: Vec<usize> = (0..REGIONS).filter(|k| self.writes[*k] && self.tys[*k] != Type::B1).collect();
        if ks.is_empty() {
            return self.load();
        }
        let k = self.r.pick(&ks);
        let (ty, w) = (self.tys[k], self.tys[k].bytes() as i32);
        let count = self.r.range(2, 4) as i64;
        let by = self.b.i64(count);
        let at = self.b.bin(BinOp::Mul, self.i, by);
        let p = self.b.addr(self.ptrs[k], at, w as u32, 0);
        for m in 0..count as i32 {
            if self.r.chance(85) {
                let v = self.b.load(ty, p, m * w);
                self.vals.push((ty, v));
            }
        }
        self.arith();
        for _ in 0..self.r.range(1, 2) {
            let c = self.cond();
            let (then, after) = (self.b.block(), self.b.block());
            let els = if self.r.chance(40) { self.b.block() } else { after };
            let mark = self.vals.len();
            self.b.br(c, then, &[], els, &[]);
            for b in [then, els] {
                if b == after {
                    continue;
                }
                self.b.switch_to(b);
                self.arith();
                for m in 0..count as i32 {
                    if self.r.chance(60) {
                        let v = self.val(ty);
                        self.b.store(v, p, m * w);
                    }
                }
                self.b.jump(after, &[]);
                self.vals.truncate(mark);
            }
            self.b.switch_to(after);
        }
    }
    fn recur(&mut self) {
        let ks: Vec<usize> = (0..REGIONS).filter(|k| self.writes[*k] && self.tys[*k] != Type::B1).collect();
        if ks.is_empty() {
            return self.load();
        }
        let k = self.r.pick(&ks);
        let (ty, w) = (self.tys[k], self.tys[k].bytes());
        let far = self.r.pick(&[1i32, 1, 2, 2, 3, 4, 5, 8, 16]) * w as i32;
        let (ahead, off) = (self.r.chance(50), if self.r.chance(30) { w as i32 } else { 0 });
        let p = self.b.addr(self.ptrs[k], self.i, w, 0);
        let odd = if self.r.chance(8) { 1 } else { 0 };
        let v = self.b.load(ty, p, if ahead { off } else { off - far } + odd * (w as i32 / 2));
        self.vals.push((ty, v));
        for _ in 0..self.r.below(3) {
            self.arith();
        }
        if self.r.chance(10) {
            self.store();
        }
        let v = self.val(ty);
        self.b.store(v, p, if ahead { off + far } else { off });
    }
    fn side_by_side(&mut self) {
        let grouped = self.group > 0;
        let fits = |t: Type| !grouped || self.group * t.bytes() as usize <= WIDEST_GROUP;
        let ks: Vec<usize> = (0..REGIONS).filter(|k| self.writes[*k] && self.tys[*k] != Type::B1 && fits(self.tys[*k])).collect();
        if ks.is_empty() {
            return if grouped { () } else { self.load() };
        }
        let to = self.r.pick(&ks);
        let ty = self.tys[to];
        let w = ty.bytes() as i32;
        let (lanes, index) = if grouped {
            let step = self.b.i64(self.group as i64);
            (self.group, self.b.bin(BinOp::Mul, self.i, step))
        } else {
            (self.r.pick(&[2usize, 2, 4, 4, 8]), self.i)
        };
        let alike: Vec<usize> = (0..REGIONS).filter(|k| self.tys[*k] == ty).collect();
        let mut columns: Vec<Vec<Value>> = vec![];
        for _ in 0..self.r.range(2, 4) {
            let column = match self.r.below(8) {
                0 => {
                    let v = self.val(ty);
                    vec![v; lanes]
                }
                1 => (0..lanes).map(|_| self.constant(ty)).collect(),
                way => {
                    let k = self.r.pick(&alike);
                    let p = self.b.addr(self.ptrs[k], index, w as u32, 0);
                    let off = self.r.pick(&[0i32, 0, 0, 1, 2, -1]);
                    (0..lanes).map(|n| {
                        let n = if way == 2 { lanes - 1 - n } else if way == 3 { self.r.below(lanes) } else { n };
                        self.b.load(ty, p, (off + n as i32) * w)
                    }).collect()
                }
            };
            columns.push(column);
        }
        for _ in 0..self.r.range(1, 5) {
            let near = |g: &mut Self| columns.len() - 1 - g.r.below(columns.len()).min(g.r.below(columns.len()));
            let (x, y) = (near(self), near(self));
            let ops: &[BinOp] = if ty.is_float() { &[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax] } else { &[BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Mul] };
            let op = self.r.pick(ops);
            let root = ty.is_float() && self.r.chance(15);
            let turned = self.r.chance(20);
            let odd = if self.r.chance(10) { self.r.below(lanes) } else { lanes };
            let column = (0..lanes).map(|n| {
                let (mut a, mut b) = (columns[x][n], columns[y][n]);
                if op.commutative() && self.r.chance(30) {
                    (a, b) = (b, a);
                }
                if root && n != odd {
                    return self.b.un(UnOp::FSqrt, a);
                }
                let op = match op {
                    _ if n == odd => self.r.pick(ops),
                    BinOp::FAdd if turned && n % 2 == 0 => BinOp::FSub,
                    BinOp::FSub if turned && n % 2 == 0 => BinOp::FAdd,
                    BinOp::Add if turned && n % 3 == 0 => BinOp::Sub,
                    op => op,
                };
                if !op.commutative() && (a, b) == (columns[y][n], columns[x][n]) {
                    (a, b) = (b, a);
                }
                self.b.bin(op, a, b)
            }).collect();
            columns.push(column);
            if self.r.chance(10) {
                self.store();
            }
        }
        for _ in 0..self.r.range(1, 2) {
            let k = columns.len() - 1 - self.r.below(2);
            let to = if self.r.chance(80) { to } else { self.r.pick(&ks) };
            if self.tys[to] == ty {
                let p = self.b.addr(self.ptrs[to], index, w as u32, 0);
                let off = self.r.pick(&[0i32, 0, 0, 1, 4, -2]);
                let left_out = if grouped && self.r.chance(30) { self.r.below(1 << lanes) } else { 0 };
                (0..lanes).filter(|n| left_out >> n & 1 == 0).for_each(|n| self.b.store(columns[k][n], p, (off + n as i32) * w));
            }
        }
        let (k, n) = (self.r.below(columns.len()), self.r.below(lanes));
        self.vals.push((ty, columns[k][n]));
    }
    fn arith(&mut self) {
        let ty = self.some_ty();
        if ty == Type::B1 {
            return;
        }
        let (x, y) = (self.val(ty), self.val(ty));
        let v = if ty.is_float() {
            match self.r.below(8) {
                0 => {
                    let z = self.val(ty);
                    self.b.ins(Inst::Fma(x, y, z))
                }
                1 => self.b.un(UnOp::FAbs, x),
                2 => self.b.un(UnOp::FNeg, x),
                _ => {
                    let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMin, BinOp::FMax, BinOp::FDiv]);
                    self.b.bin(op, x, y)
                }
            }
        } else {
            match self.r.below(15) {
                14 if ty != Type::B1 => {
                    let i = if ty == Type::I64 { self.i } else { self.b.cast(CastOp::Trunc, ty, self.i) };
                    let mask = self.r.pick(&[1i64, 1, 3, 3, 7, 5, 12]);
                    let mask = self.b.iconst(ty, mask);
                    let low = self.b.bin(BinOp::And, i, mask);
                    let op = self.r.pick(&[BinOp::Add, BinOp::Xor, BinOp::Mul]);
                    self.b.bin(op, x, low)
                }
                12 => {
                    let d = if self.r.chance(50) { self.r.pick(&[2i64, 3, 7, 10, 25, 60, 64, 100, 125, -3, -8]) } else { self.r.below(1 << (ty.scalar_bits() - 1).min(31)) as i64 | 2 };
                    let d = self.b.iconst(ty, d);
                    let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                    self.b.bin(op, x, d)
                }
                13 => {
                    let op = self.r.pick(&[UnOp::Clz, UnOp::Ctz, UnOp::Bitrev, UnOp::Bswap]);
                    self.b.un(op, x)
                }
                0 => {
                    let c = self.r.below(ty.scalar_bits() as usize) as i64;
                    let c = self.b.iconst(ty, c);
                    let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr]);
                    self.b.bin(op, x, c)
                }
                1 => {
                    let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Popcnt]);
                    self.b.un(op, x)
                }
                2 | 3 => {
                    let c = self.cond();
                    self.b.ins(Inst::Select(c, x, y))
                }
                4 if self.traps && ty != Type::B1 && self.r.chance(35) => {
                    let start = self.fixed.iter().filter(|x| x.0 == Type::I64).map(|x| x.1).last().unwrap_or(self.len);
                    let shift = self.r.pick(&[0i64, 0, 1, -40, -70, -130]);
                    let shift = self.b.i64(shift);
                    let start = self.b.bin(BinOp::Add, start, shift);
                    let at = self.b.bin(BinOp::Add, start, self.i);
                    let step = self.r.pick(&[1i64, 1, 2, 9]);
                    let step = self.b.i64(step);
                    let sum = self.b.ins(Inst::Ck(CkOp::UAdd, at, step));
                    if ty == Type::I64 { sum } else { self.b.cast(CastOp::Trunc, ty, sum) }
                }
                4 if self.traps && ty != Type::B1 && self.r.chance(35) => {
                    let by = if self.r.chance(70) { self.r.pick(&[1i64, 2, 3, 5, 7, 10, 100, -1, -3]) } else { 1 << self.r.below(ty.scalar_bits() as usize - 1) };
                    let by = if self.r.chance(80) { self.b.iconst(ty, by) } else { y };
                    let op = self.r.pick(&[CkOp::SMul, CkOp::UMul]);
                    self.b.ins(Inst::Ck(op, x, by))
                }
                4 if self.traps && ty != Type::B1 => {
                    let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub]);
                    self.b.ins(Inst::Ck(op, x, y))
                }
                _ => {
                    let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax]);
                    self.b.bin(op, x, y)
                }
            }
        };
        self.vals.push((ty, v));
    }
    fn table(&mut self) {
        let (table, size, to) = self.r.pick(&self.tables.clone());
        let ty = if self.r.chance(60) { Type::I8 } else { self.r.pick(&INTS) };
        let v = self.val(ty);
        let below = size.min(1 << (ty.scalar_bits() - 1).min(20)) as i64;
        let below = if self.r.chance(85) { 1 << below.ilog2() } else { below };
        let v = if below & (below - 1) == 0 {
            let most = self.b.iconst(ty, below - 1);
            self.b.bin(BinOp::And, v, most)
        } else {
            let count = self.b.iconst(ty, below);
            self.b.bin(BinOp::URem, v, count)
        };
        let at = if ty == Type::I64 { v } else { self.b.cast(CastOp::Zext, Type::I64, v) };
        let base = self.b.ins(Inst::GlobalAddr(table, 0));
        let p = self.b.addr(base, at, 1, 0);
        let v = self.b.load(to, p, 0);
        self.vals.push((to, v));
    }
    fn joined(&mut self) {
        let ty = self.r.pick(&[Type::I16, Type::I32, Type::I32, Type::I64]);
        let mut all = Value::NONE;
        for _ in 0..self.r.range(2, 5) {
            let v = self.val(Type::I8);
            let v = self.b.cast(CastOp::Zext, ty, v);
            let by = if self.r.chance(80) { 8 * self.r.below(ty.bytes() as usize) } else { self.r.below(ty.scalar_bits() as usize) };
            let by = self.b.iconst(ty, by as i64);
            let v = self.b.bin(BinOp::Shl, v, by);
            all = if all.is_none() { v } else { self.b.bin(self.r.pick(&[BinOp::Or, BinOp::Or, BinOp::Xor]), all, v) };
        }
        for _ in 0..self.r.range(1, 4) {
            let by = self.r.below(ty.scalar_bits() as usize) as i64;
            let by = self.b.iconst(ty, by);
            let mut v = self.b.bin(BinOp::LShr, all, by);
            if self.r.chance(60) {
                let mask = self.r.pick(&[63i64, 15, 255, 1, 3, 0x7e, 0xf0]);
                let mask = self.b.iconst(ty, mask);
                v = self.b.bin(BinOp::And, v, mask);
            }
            let v = self.b.cast(CastOp::Trunc, Type::I8, v);
            self.vals.push((Type::I8, v));
        }
    }
    fn wide_tree(&mut self) {
        let small: Vec<(Type, Value)> = self.vals.iter().copied().filter(|x| matches!(x.0, Type::I8 | Type::I16)).collect();
        if small.is_empty() {
            return self.load();
        }
        let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
        let mut tree: Vec<Value> = vec![];
        for _ in 0..2 + self.r.below(2) {
            let (_, v) = self.r.pick(&small);
            let op = self.r.pick(&[CastOp::Zext, CastOp::Zext, CastOp::Sext]);
            tree.push(self.b.cast(op, ty, v));
        }
        for _ in 0..2 + self.r.below(6) {
            let (x, y) = (self.r.pick(&tree), self.r.pick(&tree));
            let v = match self.r.below(9) {
                0 | 1 => {
                    let c = self.r.pick(&[1i64, 2, 3, 7, 8, 15, 16]);
                    let c = self.b.iconst(ty, c);
                    let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::LShr, BinOp::AShr]);
                    self.b.bin(op, x, c)
                }
                2 => {
                    let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Abs]);
                    self.b.un(op, x)
                }
                3 => {
                    let c = self.r.pick(&[3i64, 10, 255, 256, 1000, 40000, -5]);
                    let c = self.b.iconst(ty, c);
                    let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                    self.b.bin(op, x, c)
                }
                4 => {
                    let c = self.r.pick(&[0i64, 1, 128, 255, 256, 32767, 32768, 65535, -128]);
                    let c = self.b.iconst(ty, c);
                    let op = self.r.pick(&[BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax, BinOp::Add, BinOp::Mul]);
                    self.b.bin(op, x, c)
                }
                5 => {
                    let c = self.cond();
                    self.b.ins(Inst::Select(c, x, y))
                }
                _ => {
                    let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor]);
                    self.b.bin(op, x, y)
                }
            };
            tree.push(v);
        }
        for _ in 0..1 + self.r.below(3) {
            let from = tree[tree.len() - 1 - self.r.below(2)];
            let to = self.r.pick(&[Type::I8, Type::I8, Type::I16, Type::I32]);
            if to != ty {
                let v = self.b.cast(CastOp::Trunc, to, from);
                self.vals.push((to, v));
            } else {
                self.vals.push((ty, from));
            }
        }
    }
    fn product(&mut self) -> Option<Value> {
        let small: Vec<(Type, Value)> = self.vals.iter().copied().filter(|x| matches!(x.0, Type::I8 | Type::I16)).collect();
        if small.is_empty() {
            return None;
        }
        let widen = if self.r.chance(60) { CastOp::Sext } else { CastOp::Zext };
        let [x, y] = [0, 1].map(|_| {
            let (_, v) = self.r.pick(&small);
            let v = self.b.cast(widen, Type::I32, v);
            if self.r.chance(80) {
                return v;
            }
            let (_, w) = self.r.pick(&small);
            let w = self.b.cast(widen, Type::I32, w);
            self.b.bin(BinOp::Sub, v, w)
        });
        let y = match self.r.below(10) {
            0 => x,
            1..=3 => {
                let c = self.r.pick(&[3i64, 7, -3, 100, 255, 32767, -32768, 32768, 65535]);
                self.b.iconst(Type::I32, c)
            }
            _ => y,
        };
        Some(self.b.bin(BinOp::Mul, x, y))
    }
    fn squeezed(&mut self) {
        let small: Vec<(Type, Value)> = self.vals.iter().copied().filter(|x| matches!(x.0, Type::I8 | Type::I16)).collect();
        if small.is_empty() {
            return self.load();
        }
        let (to, a) = self.r.pick(&small);
        let same: Vec<Value> = small.iter().filter(|x| x.0 == to).map(|x| x.1).collect();
        let b = self.r.pick(&same);
        let ty = if to == Type::I8 { self.r.pick(&[Type::I16, Type::I32, Type::I64]) } else { self.r.pick(&[Type::I32, Type::I64]) };
        let widen = self.r.pick(&[CastOp::Zext, CastOp::Zext, CastOp::Zext, CastOp::Zext, CastOp::Sext]);
        let (x, y) = (self.b.cast(widen, ty, a), self.b.cast(CastOp::Zext, ty, b));
        let top = (1i64 << to.scalar_bits()) - 1;
        let off = if self.r.chance(15) { self.r.pick(&[-1i64, 1]) } else { 0 };
        let one = self.b.iconst(ty, 1 + off);
        let v = match self.r.below(5) {
            0 | 1 => {
                let (sum, last) = if self.r.chance(50) { (self.b.bin(BinOp::Add, x, y), one) } else { (self.b.bin(BinOp::Add, x, one), y) };
                let sum = if self.r.chance(50) { self.b.bin(BinOp::Add, sum, last) } else { self.b.bin(BinOp::Add, last, sum) };
                let (op, by) = self.r.pick(&[(BinOp::LShr, 1i64), (BinOp::LShr, 1), (BinOp::AShr, 1), (BinOp::UDiv, 2), (BinOp::SDiv, 2), (BinOp::LShr, 2)]);
                let by = self.b.iconst(ty, by);
                self.b.bin(op, sum, by)
            }
            2 => {
                let sum = self.b.bin(BinOp::Add, x, y);
                let most = self.b.iconst(ty, (top + off) & if ty == Type::I16 { 0x7fff } else { -1 });
                let op = self.r.pick(&[BinOp::UMin, BinOp::SMin]);
                self.b.bin(op, sum, most)
            }
            3 => {
                let gap = self.b.bin(BinOp::Sub, x, y);
                let least = self.b.iconst(ty, off);
                self.b.bin(BinOp::SMax, gap, least)
            }
            _ => {
                let by = self.r.pick(&[1i64, 3, 5, 8]);
                let by = self.b.iconst(ty, by);
                let v = self.b.bin(BinOp::Mul, x, by);
                let v = self.b.bin(BinOp::Sub, v, y);
                let (low, high) = if self.r.chance(60) { (0, top) } else { (-(top / 2) - 1, top / 2) };
                let (low, high) = (self.b.iconst(ty, low), self.b.iconst(ty, high + off));
                if self.r.chance(50) {
                    let v = self.b.bin(BinOp::SMin, v, high);
                    self.b.bin(BinOp::SMax, v, low)
                } else {
                    let v = self.b.bin(BinOp::SMax, v, low);
                    self.b.bin(BinOp::SMin, v, high)
                }
            }
        };
        let v = self.b.cast(CastOp::Trunc, to, v);
        self.vals.push((to, v));
    }
    fn held_back(&mut self) {
        let of = |s: &Self, bits: u32| s.vals.iter().copied().filter(|x| x.0.is_int() && x.0 != Type::B1 && x.0.scalar_bits() <= bits).collect::<Vec<_>>();
        if of(self, 64).is_empty() {
            return self.load();
        }
        match self.r.below(4) {
            0 => {
                let (ty, x) = self.r.pick(&of(self, 64));
                let y = self.val(ty);
                let (p, q) = if self.r.chance(80) { (x, y) } else { (y, x) };
                let (gap, none) = (self.b.bin(BinOp::Sub, p, q), self.b.iconst(ty, 0));
                let cc = self.r.pick(&[Cc::Ugt, Cc::Uge, Cc::Ult, Cc::Ule, Cc::Sgt]);
                let c = self.b.cmp(cc, x, y);
                let turned = matches!(cc, Cc::Ult | Cc::Ule) != self.r.chance(10);
                let v = self.b.ins(if turned { Inst::Select(c, none, gap) } else { Inst::Select(c, gap, none) });
                self.vals.push((ty, v));
            }
            1 => {
                let ty = self.r.pick(&[Type::I8, Type::I16, Type::I32]);
                let mut all = None;
                for _ in 0..1 + self.r.below(3) {
                    let c = self.cond();
                    let bit = self.b.cast(CastOp::Zext, ty, c);
                    let by = self.r.below(ty.scalar_bits() as usize) as i64;
                    let by = self.b.iconst(ty, by);
                    let bit = self.b.bin(BinOp::Shl, bit, by);
                    all = Some(all.map_or(bit, |a| self.b.bin(BinOp::Or, a, bit)));
                }
                self.vals.extend(all.map(|v| (ty, v)));
            }
            _ => {
                let small = of(self, 32);
                if small.is_empty() {
                    return self.load();
                }
                let (from, x) = self.r.pick(&small);
                let wide = if from == Type::I32 { Type::I64 } else { self.r.pick(&[Type::I32, Type::I64]) };
                let to = if wide == Type::I32 { self.r.pick(&[Type::I8, Type::I16]) } else { self.r.pick(&[Type::I32, Type::I32, Type::I16]) };
                let same: Vec<Value> = small.iter().filter(|v| v.0 == from).map(|v| v.1).collect();
                let y = self.r.pick(&same);
                let widen = self.r.pick(&[CastOp::Sext, CastOp::Sext, CastOp::Zext]);
                let (x, y) = (self.b.cast(widen, wide, x), self.b.cast(widen, wide, y));
                let by = self.r.pick(&[1i64, 3, 256, 65536]);
                let by = self.b.iconst(wide, by);
                let x = self.b.bin(BinOp::Mul, x, by);
                let v = self.b.bin(self.r.pick(&[BinOp::Add, BinOp::Sub]), x, y);
                let kept = self.b.cast(CastOp::Trunc, to, v);
                let half = 1i64 << (to.scalar_bits() - 1);
                let plain = self.r.chance(30);
                let (low, high) = if plain { (0, 2 * half - 1) } else { (-half, half - 1) };
                let off = if self.r.chance(15) { self.r.pick(&[-1i64, 1]) } else { 0 };
                let first = self.r.chance(50);
                let mut out = kept;
                for above in [first, !first] {
                    let (cc, k) = if above { (Cc::Sgt, high) } else { (Cc::Slt, low + off) };
                    let cc = if self.r.chance(10) { cc.swap() } else { cc };
                    let (limit, held) = (self.b.iconst(wide, k), self.b.iconst(to, if above { high } else { low }));
                    let c = self.b.cmp(cc, v, limit);
                    out = self.b.ins(Inst::Select(c, held, out));
                }
                self.vals.push((to, out));
            }
        }
    }
    fn arm(&mut self, ty: Type, store: bool, to: Block) {
        let mark = self.vals.len();
        for _ in 0..self.r.below(3) {
            match self.r.below(4) {
                0 => self.load(),
                _ => self.arith(),
            }
        }
        if store {
            self.store();
        }
        let v = self.val(ty);
        self.b.jump(to, &[v]);
        self.vals.truncate(mark);
    }
    fn branch(&mut self) {
        let ty = self.some_ty();
        let ty = if ty == Type::B1 { Type::I32 } else { ty };
        let c = if self.r.chance(25) {
            let k = self.b.i64(12);
            self.b.cmp(Cc::Ult, self.len, k)
        } else {
            self.cond()
        };
        let (a, m) = (self.b.block(), self.b.block());
        let p = self.b.f.add_param(m, ty);
        let stores = self.r.chance(30);
        if self.r.chance(50) {
            let v = self.val(ty);
            self.b.br(c, a, &[], m, &[v]);
            self.b.switch_to(a);
            self.arm(ty, stores, m);
        } else {
            let z = self.b.block();
            self.b.br(c, a, &[], z, &[]);
            self.b.switch_to(a);
            self.arm(ty, stores, m);
            self.b.switch_to(z);
            let more = self.r.chance(30);
            self.arm(ty, more, m);
        }
        self.b.switch_to(m);
        self.vals.push((ty, p));
    }
    fn statement(&mut self, carried: &[Value]) {
        match self.r.below(16) {
            _ if !self.tables.is_empty() && self.r.chance(25) => self.table(),
            0 if self.r.chance(60) => self.look_up(),
            0..=3 => self.load(),
            4 if self.r.chance(15) => self.joined(),
            4 if self.r.chance(50) => self.wide_tree(),
            4 if self.r.chance(60) => self.squeezed(),
            4 if self.r.chance(60) => {
                let v = self.product();
                self.vals.extend(v.map(|v| (Type::I32, v)));
            }
            4 if self.r.chance(40) => self.held_back(),
            5 if self.r.chance(50) => self.recur(),
            6 if self.r.chance(50) => self.side_by_side(),
            7 if self.r.chance(25) => self.members(),
            4..=8 => self.arith(),
            9 | 10 => self.branch(),
            11 | 12 => self.store(),
            13 if self.traps => {
                let c = if self.r.chance(50) { self.b.cmp(Cc::Ult, self.i, self.len) } else { self.unlikely() };
                let code = self.r.pick(&[TrapCode::Bounds, TrapCode::Assert]);
                self.b.emit(Inst::Check(c, code));
            }
            14 => {
                let c = self.unlikely();
                let next = self.b.block();
                let out = self.exit_block;
                let args = carried.to_vec();
                self.b.br(c, next, &[], out, &args);
                self.b.switch_to(next);
            }
            _ => self.arith(),
        }
    }
    fn unlikely(&mut self) -> Value {
        let ty = self.some_ty();
        if ty.is_float() || ty == Type::B1 {
            let i = self.i;
            let k = self.r.below(80) as i64;
            let k = self.b.i64(k);
            return self.b.cmp(Cc::Ne, i, k);
        }
        let x = self.val(ty);
        let c = self.r.pick(&[33i64, 59, 11, 61, -7]);
        let c = self.b.iconst(ty, c);
        let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Ne, Cc::Slt, Cc::Ule]);
        self.b.cmp(cc, x, c)
    }
    fn push(&mut self, acc: Value, ty: Type, c: Value) -> Value {
        let below = self.r.chance(60);
        let (one, none) = (self.b.iconst(ty, 1), self.b.iconst(ty, 0));
        let moved = self.b.bin(if below { BinOp::Shl } else { BinOp::LShr }, acc, one);
        let bit = self.b.iconst(ty, if below { 1 } else { i64::MIN >> (64 - ty.scalar_bits()) });
        let op = self.r.pick(&[BinOp::Or, BinOp::Or, BinOp::Add, BinOp::Xor]);
        match self.r.below(3) {
            0 => {
                let set = self.b.bin(op, moved, bit);
                self.b.ins(if self.r.chance(70) { Inst::Select(c, set, moved) } else { Inst::Select(c, moved, set) })
            }
            1 if below => {
                let bit = self.b.cast(CastOp::Zext, ty, c);
                self.b.bin(op, moved, bit)
            }
            _ => {
                let bit = self.b.ins(Inst::Select(c, bit, none));
                self.b.bin(op, moved, bit)
            }
        }
    }
    fn gather(&mut self, acc: Value, ty: Type) -> Value {
        let c = self.cond();
        if self.r.chance(40) {
            return self.push(acc, ty, c);
        }
        if let Some(bit) = self.bit.filter(|b| self.b.f.ty(*b) == ty && *b != acc) {
            let none = self.b.iconst(ty, 0);
            if self.r.chance(50) {
                let set = self.b.bin(BinOp::Or, acc, bit);
                return self.b.ins(Inst::Select(c, set, acc));
            }
            let bit = self.b.ins(Inst::Select(c, bit, none));
            return self.b.bin(BinOp::Or, acc, bit);
        }
        let mut at = self.i;
        if self.r.chance(35) {
            let last = self.b.i64(ty.scalar_bits() as i64 - 1);
            at = self.b.bin(BinOp::Sub, last, at);
        } else if self.r.chance(20) {
            let more = self.b.i64(self.r.range(1, 9) as i64);
            at = self.b.bin(BinOp::Add, at, more);
        }
        let at = if ty == Type::I64 { at } else { self.b.cast(CastOp::Trunc, ty, at) };
        let op = self.r.pick(&[BinOp::Or, BinOp::Or, BinOp::Add, BinOp::Xor]);
        let one = self.b.iconst(ty, 1);
        match self.r.below(4) {
            0 => {
                let bit = self.b.bin(BinOp::Shl, one, at);
                let set = self.b.bin(op, acc, bit);
                self.b.ins(if self.r.chance(70) { Inst::Select(c, set, acc) } else { Inst::Select(c, acc, set) })
            }
            1 => {
                let bit = self.b.bin(BinOp::Shl, one, at);
                let none = self.b.iconst(ty, 0);
                let bit = self.b.ins(Inst::Select(c, bit, none));
                self.b.bin(op, acc, bit)
            }
            _ => {
                let bit = self.b.cast(CastOp::Zext, ty, c);
                let bit = self.b.bin(BinOp::Shl, bit, at);
                self.b.bin(op, acc, bit)
            }
        }
    }
    fn carry(&mut self, acc: Value) -> Value {
        let ty = self.b.f.ty(acc);
        let next = self.reduce(acc);
        let same: Vec<usize> = (0..REGIONS).filter(|k| self.writes[*k] && self.tys[*k] == ty).collect();
        if !same.is_empty() && self.r.chance(30) {
            let k = self.r.pick(&same);
            let (p, off) = self.place(k);
            let v = if self.r.chance(70) { next } else { acc };
            self.b.store(v, p, off);
        }
        next
    }
    fn reduce(&mut self, acc: Value) -> Value {
        let ty = self.b.f.ty(acc);
        if ty == Type::B1 || !self.r.chance(35) {
            return self.step(acc);
        }
        let before = if self.r.chance(20) { self.step(acc) } else { acc };
        let c = self.cond();
        let kept = if self.r.chance(50) {
            let more = self.step(before);
            self.b.ins(if self.r.chance(60) { Inst::Select(c, more, before) } else { Inst::Select(c, before, more) })
        } else {
            let (a, m) = (self.b.block(), self.b.block());
            let p = self.b.f.add_param(m, ty);
            if self.r.chance(60) { self.b.br(c, a, &[], m, &[before]) } else { self.b.br(c, m, &[before], a, &[]) }
            self.b.switch_to(a);
            let mark = self.vals.len();
            let more = if self.r.chance(30) { self.reduce(before) } else { self.step(before) };
            self.vals.truncate(mark);
            self.b.jump(m, &[more]);
            self.b.switch_to(m);
            p
        };
        if self.r.chance(20) { self.step(kept) } else { kept }
    }
    fn step(&mut self, acc: Value) -> Value {
        let ty = self.b.f.ty(acc);
        if self.gathers && ty.is_int() && ty != Type::B1 && self.r.chance(70) {
            return self.gather(acc, ty);
        }
        let product = if ty == Type::I32 && self.r.chance(30) { self.product() } else { None };
        if let Some(x) = product {
            let op = self.r.pick(&[BinOp::Add, BinOp::Add, BinOp::Add, BinOp::Sub]);
            return self.b.bin(op, acc, x);
        }
        let x = self.val(ty);
        if ty.is_float() {
            let op = self.r.pick(&[BinOp::FAdd, BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMin]);
            let more = self.b.bin(op, acc, x);
            return match self.r.below(4) {
                0 => {
                    let c = self.cond();
                    self.b.ins(if self.r.chance(70) { Inst::Select(c, more, acc) } else { Inst::Select(c, acc, more) })
                }
                1 => {
                    let y = self.val(ty);
                    self.b.bin(if op == BinOp::FSub { BinOp::FAdd } else { op }, more, y)
                }
                _ => more,
            };
        }
        match self.r.below(10) {
            0 => {
                let c = self.cond();
                let one = self.b.iconst(ty, 1);
                let s = self.b.bin(BinOp::Add, acc, one);
                self.b.ins(Inst::Select(c, s, acc))
            }
            1 if ty != Type::B1 => {
                let c = self.cond();
                let one = self.b.cast(CastOp::Zext, ty, c);
                self.b.bin(BinOp::Add, acc, one)
            }
            2 if self.r.chance(40) => self.ladder(acc),
            2 => {
                let c = self.cond();
                let (a, m) = (self.b.block(), self.b.block());
                let p = self.b.f.add_param(m, ty);
                self.b.br(c, a, &[], m, &[acc]);
                self.b.switch_to(a);
                let x = if self.r.chance(50) { self.b.iconst(ty, 1) } else { x };
                let s = self.b.bin(BinOp::Add, acc, x);
                self.b.jump(m, &[s]);
                self.b.switch_to(m);
                p
            }
            3 | 4 => {
                let cc = self.r.pick(&[Cc::Slt, Cc::Sgt, Cc::Ult, Cc::Uge]);
                let c = self.b.cmp(cc, x, acc);
                self.b.ins(Inst::Select(c, x, acc))
            }
            5 | 6 if self.traps && ty != Type::B1 => {
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::SAdd]);
                self.b.ins(Inst::Ck(op, acc, x))
            }
            7 => x,
            _ => {
                let op = self.r.pick(&[BinOp::Add, BinOp::Add, BinOp::Sub, BinOp::Xor, BinOp::Or, BinOp::And, BinOp::SMin, BinOp::UMax, BinOp::Mul]);
                self.b.bin(op, acc, x)
            }
        }
    }
    fn ladder(&mut self, acc: Value) -> Value {
        let ty = self.b.f.ty(acc);
        let one = self.b.iconst(ty, 1);
        let m = self.b.block();
        let p = self.b.f.add_param(m, ty);
        for _ in 0..1 + self.r.below(3) {
            let c = self.cond();
            let (hit, next) = (self.b.block(), self.b.block());
            self.b.br(c, hit, &[], next, &[]);
            self.b.switch_to(hit);
            let v = if self.r.chance(30) { self.b.bin(BinOp::Add, acc, one) } else { acc };
            self.b.jump(m, &[v]);
            self.b.switch_to(next);
        }
        let more = self.b.bin(BinOp::Add, acc, one);
        let last = match self.r.below(4) {
            0 => more,
            k => {
                let d = self.cond();
                self.b.ins(if k == 1 { Inst::Select(d, acc, more) } else { Inst::Select(d, more, acc) })
            }
        };
        self.b.jump(m, &[last]);
        self.b.switch_to(m);
        p
    }
    fn whether(&mut self) -> (Vec<Value>, Vec<Type>) {
        let (head, exit) = (self.b.block(), self.b.block());
        self.exit_block = exit;
        let (zero, one) = (self.b.i64(0), self.b.i64(1));
        let some = self.b.cmp(Cc::Ne, self.n, zero);
        let answers = [0, 1].map(|_| self.r.range(1, 1000) as i64).map(|k| self.b.i64(k));
        self.b.br(some, head, &[zero], exit, &[answers[0]]);
        self.b.switch_to(head);
        self.i = self.b.f.add_param(head, Type::I64);
        let out = self.b.f.add_param(exit, Type::I64);
        self.vals.clear();
        for _ in 0..1 + self.r.below(2) {
            self.load();
            let c = if self.r.chance(80) { self.unlikely() } else { self.cond() };
            let next = self.b.block();
            let found = if self.r.chance(90) { answers[1] } else { self.i };
            self.b.br(c, exit, &[found], next, &[]);
            self.b.switch_to(next);
        }
        let next = self.b.bin(BinOp::Add, self.i, one);
        let more = self.b.cmp(Cc::Ult, next, self.n);
        self.b.br(more, head, &[next], exit, &[answers[0]]);
        self.b.switch_to(exit);
        self.vals.clear();
        (vec![out], vec![Type::I64])
    }
    fn inner(&mut self) -> (Vec<Value>, Vec<Type>) {
        if self.r.chance(6) {
            return self.whether();
        }
        let step = match self.r.below(10) {
            0 => Step::Up(2),
            1 => Step::Up(3),
            2 => Step::Down,
            3 if self.gathers => Step::Down,
            _ => Step::Up(1),
        };
        let shape = self.r.below(3);
        let (head, exit) = (self.b.block(), self.b.block());
        self.exit_block = exit;
        let turned = !self.gathers && self.r.chance(8);
        let carried = if turned { 3 + self.r.below(5) } else if self.gathers { 1 + self.r.below(2) } else { self.r.below(4) };
        let mut tys: Vec<Type> = vec![Type::I64];
        for _ in 0..carried {
            if turned && tys.len() > 1 {
                tys.push(tys[1]);
                continue;
            }
            let k = self.r.below(REGIONS);
            tys.push(if self.gathers && self.r.chance(60) || self.tys[k].is_float() && self.r.chance(60) { self.r.pick(&[Type::I64, Type::I32]) } else { self.tys[k] });
        }
        let moving = self.gathers && tys.get(1).is_some_and(|t| t.is_int()) && self.r.chance(35);
        if moving {
            tys.push(tys[1]);
        }
        let narrow = self.r.chance(12) && step == Step::Up(1);
        let zero = self.b.i64(0);
        let mut init = vec![if step == Step::Down { self.n } else { zero }];
        for t in tys[1..].to_vec() {
            let v = self.constant(t);
            init.push(v);
        }
        if moving {
            let first = self.r.pick(&[1i64, 1, 1, 2, 16, 64, 3]);
            *init.last_mut().unwrap() = self.b.iconst(tys[1], first);
        }
        let one = self.b.i64(match step {
            Step::Up(d) => d,
            Step::Down => 1,
        });
        let unguarded = shape == 1 && step != Step::Down && self.r.chance(30);
        if shape != 0 && !unguarded {
            let c = match step {
                Step::Up(_) => self.b.cmp(Cc::Ult, init[0], self.n),
                Step::Down => self.b.cmp(Cc::Ne, init[0], zero),
            };
            let pre = self.b.block();
            self.b.br(c, pre, &[], exit, &init);
            self.b.switch_to(pre);
        }
        if narrow {
            init[0] = self.b.iconst(Type::I32, 0);
        }
        self.b.jump(head, &init);
        self.b.switch_to(head);
        let ps: Vec<Value> = tys.iter().enumerate().map(|(k, t)| self.b.f.add_param(head, if k == 0 && narrow { Type::I32 } else { *t })).collect();
        let outs: Vec<Value> = tys.iter().map(|t| self.b.f.add_param(exit, *t)).collect();
        let signed = self.r.chance(50);
        let mut iv = ps[0];
        if narrow {
            iv = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, iv);
        }
        let mut carried = ps.clone();
        carried[0] = iv;
        let up = if signed { Cc::Slt } else { Cc::Ult };
        if shape == 0 {
            let c = match step {
                Step::Up(_) => self.b.cmp(up, iv, self.n),
                Step::Down => self.b.cmp(if self.r.chance(50) { Cc::Ne } else { Cc::Ugt }, iv, zero),
            };
            let body = self.b.block();
            self.b.br(c, body, &[], exit, &carried);
            self.b.switch_to(body);
        }
        self.i = if step == Step::Down { self.b.bin(BinOp::Sub, iv, one) } else { iv };
        self.vals.clear();
        if self.r.chance(30) {
            self.vals.push((Type::I64, self.i));
        }
        self.bit = if moving { ps.last().copied() } else { None };
        for p in &ps[1..] {
            if self.r.chance(if Some(*p) == self.bit { 5 } else { 35 }) {
                self.vals.push((self.b.f.ty(*p), *p));
            }
        }
        let plain = self.r.chance(12);
        if !plain || self.r.chance(70) {
            self.load();
        }
        if plain {
            self.vals.retain(|_| self.r.chance(80));
            if self.r.chance(70) {
                self.store();
            }
        }
        for _ in 0..if plain { 0 } else { self.r.range(1, if self.gathers { 3 } else { 6 }) } {
            self.statement(&carried);
        }
        let mut next = vec![];
        for (k, p) in ps[1..].iter().enumerate() {
            if Some(*p) == self.bit {
                let one = self.b.iconst(self.b.f.ty(*p), 1);
                next.push(self.b.bin(BinOp::Shl, *p, one));
                continue;
            }
            let v = match ps.get(k + 2) {
                Some(q) if turned && self.r.chance(80) => *q,
                None if turned && self.r.chance(20) => ps[1],
                _ => self.carry(*p),
            };
            next.push(v);
        }
        if next.is_empty() || self.r.chance(50) {
            self.store();
        }
        let ni = if narrow {
            let one = self.b.iconst(Type::I32, 1);
            if self.r.chance(50) { self.b.bin(BinOp::Add, ps[0], one) } else { self.b.ins(Inst::Ck(CkOp::SAdd, ps[0], one)) }
        } else if step == Step::Down {
            self.i
        } else if self.r.chance(30) {
            self.b.ins(Inst::Ck(if signed { CkOp::SAdd } else { CkOp::UAdd }, iv, one))
        } else {
            self.b.bin(BinOp::Add, iv, one)
        };
        next.insert(0, ni);
        if shape == 0 {
            self.b.jump(head, &next);
        } else {
            let mut outs = next.clone();
            if narrow {
                outs[0] = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, ni);
            }
            let c = match step {
                Step::Up(_) => self.b.cmp(up, outs[0], self.n),
                Step::Down => self.b.cmp(Cc::Ne, outs[0], zero),
            };
            self.b.br(c, head, &next, exit, &outs);
        }
        self.b.switch_to(exit);
        self.vals.clear();
        (outs, tys)
    }
}
