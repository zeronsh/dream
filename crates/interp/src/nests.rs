use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const REGIONS: usize = 3;
const SIDE: i64 = 40;
const MARGIN: usize = 512;
const REGION: usize = (SIDE as usize + 3) * (SIDE as usize + 3) * 8 + 2 * MARGIN;
const RESULTS: usize = 256;

struct Level {
    iv: Value,
    dim: Value,
}

struct Nest<'a> {
    r: Rng,
    b: Builder<'a>,
    ptrs: Vec<Value>,
    tys: [Type; REGIONS],
    dims: Vec<Value>,
    len: Value,
    levels: Vec<Level>,
    vals: Vec<(Type, Value)>,
    checked: bool,
    exact: bool,
    tidy: bool,
    depth: usize,
    close: bool,
    wide: bool,
    sums: bool,
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x006e_6573_7473);
    let main_ty = r.pick(&[Type::F32, Type::F64, Type::I32, Type::I64, Type::F32, Type::I32, Type::I16]);
    let mut tys = [main_ty; REGIONS];
    if r.chance(20) {
        tys[1] = r.pick(&[Type::I8, Type::I32, Type::F64, Type::F32, Type::I64]);
    }
    let wide = matches!(main_ty, Type::F64 | Type::I64) && r.chance(20);
    if wide {
        tys[1..].fill(Type::I64);
    }
    let sums = !wide && r.chance(15);
    let tidy = wide || sums || r.chance(40);
    let alone = tidy || r.chance(75);
    let mut params = vec![];
    for k in 0..REGIONS {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL | if k == 0 && alone { Param::NOALIAS } else { 0 } | if k > 0 && (tidy || r.chance(60)) { Param::READONLY } else { 0 };
        params.push(p);
    }
    let writes: Vec<usize> = (0..REGIONS).filter(|k| !params[*k].has(Param::READONLY)).collect();
    let square = r.chance(50);
    params.extend([Param::new(Type::I64); 3]);
    let mut m = Module::default();
    let mut f = Function { sig: Sig { params: params.clone(), rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let side = |r: &mut Rng| match r.below(8) {
        0 => r.below(4) as i64,
        1 | 2 => r.pick(&[4, 8, 16, 32]),
        _ => r.range(1, SIDE as usize) as i64,
    };
    let (mut rows, cols) = (side(&mut r), side(&mut r));
    let mut cols = cols;
    if square {
        rows = cols;
    } else if r.chance(50) {
        (rows, cols) = (r.range(SIDE as usize, 200) as i64, r.range(1, 7) as i64);
        if r.chance(15) {
            (rows, cols) = (cols, rows);
        }
    }
    let checked = r.chance(if tidy { 25 } else { 60 });
    let area = rows * cols;
    let len = match r.below(12) {
        0 => (area - 1).max(0),
        1 => r.below(area as usize + 2) as i64,
        2 => i64::MIN,
        3 => (1 << 62) + 5,
        _ => area,
    };
    let known = r.chance(25);
    {
        let b = Builder::start(&mut f);
        let ptrs = (0..REGIONS).map(|k| b.param(k)).collect();
        let (n, w, len) = (b.param(REGIONS), b.param(REGIONS + 1), b.param(REGIONS + 2));
        let depth = if sums { r.pick(&[2usize, 3]) } else { r.pick(&[2usize, 2, 2, 3, 3, 1]) };
        let mut g = Nest { r: Rng::new(seed), b, ptrs, tys, dims: vec![n, if square { n } else { w }], len, levels: vec![], vals: vec![], checked, exact: checked && r.chance(70), tidy, depth, close: r.chance(6), wide, sums };
        if known {
            let (x, y) = (g.b.i64(rows), g.b.i64(cols));
            g.dims = vec![x, if square { x } else { y }];
        }
        if r.chance(60) {
            let most = g.b.i64((SIDE + 2) * SIDE);
            let room = g.b.bin(BinOp::UMin, len, most);
            for (k, t) in tys.iter().enumerate() {
                g.b.emit(Inst::Valid(g.ptrs[k], room, t.bytes()));
            }
        }
        g.level(&writes);
        g.b.ret(&[]);
    }
    let sig = f.sig.clone();
    let id = m.declare("nest", sig, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);
    let mut p = Param::new(Type::PTR);
    let size = RESULTS + REGIONS * REGION;
    p.flags = Param::NONNULL;
    p.deref = size as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    {
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let mut args: Vec<Value> = (0..REGIONS).map(|k| b.addr(mem, Value::NONE, 1, (RESULTS + k * REGION + MARGIN) as i32)).collect();
        if !alone && r.chance(50) {
            args[1] = b.addr(args[0], Value::NONE, 1, r.pick(&[0, 8, 64, 256]));
        }
        for v in [rows, cols, len] {
            args.push(b.i64(v));
        }
        b.call(Callee::Func(id), &[], &args);
        b.ret(&[]);
    }
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    let mut mem = vec![0u8; size];
    let large = r.chance(if wide { 80 } else { 15 });
    for k in 0..REGIONS {
        let ty = tys[k];
        for c in mem[RESULTS + k * REGION..RESULTS + (k + 1) * REGION].chunks_mut(ty.bytes() as usize) {
            let v = match ty {
                Type::F32 => ((r.below(400) as f32 - 150.0) * 0.25).to_bits() as u64,
                Type::F64 => ((r.below(400) as f64 - 150.0) * 0.25).to_bits(),
                _ if large => r.next() >> r.below(64),
                _ => r.below(100) as u64,
            };
            let n = c.len();
            c.copy_from_slice(&v.to_le_bytes()[..n]);
        }
    }
    Case { module: m, entry, mem }
}

impl Nest<'_> {
    fn add(&mut self, x: Value, y: Value) -> Value {
        if self.exact { self.b.ins(Inst::Ck(CkOp::UAdd, x, y)) } else { self.b.bin(BinOp::Add, x, y) }
    }
    fn mul(&mut self, x: Value, y: Value) -> Value {
        if self.exact { self.b.ins(Inst::Ck(CkOp::UMul, x, y)) } else { self.b.bin(BinOp::Mul, x, y) }
    }
    fn nudge(&mut self, x: Value) -> Value {
        if !self.r.chance(20) {
            return x;
        }
        let one = self.b.i64(1);
        if self.r.chance(50) {
            return self.add(x, one);
        }
        if self.exact { self.b.ins(Inst::Ck(CkOp::USub, x, one)) } else { self.b.bin(BinOp::Sub, x, one) }
    }
    fn index(&mut self) -> Value {
        let last = self.levels.len() - 1;
        let a = if last > 0 && self.r.chance(70) { self.r.below(last) } else { self.r.below(last + 1) };
        let c = if self.r.chance(70) { last } else { self.r.below(last + 1) };
        let (a, c) = if self.r.chance(25) { (c, a) } else { (a, c) };
        let (x, y) = (self.levels[a].iv, self.levels[c].iv);
        if last == 0 || self.r.chance(15) {
            return self.nudge(y);
        }
        let dim = if self.r.chance(80) { self.levels[c].dim } else { self.dims[1] };
        let x = self.nudge(x);
        let row = self.mul(x, dim);
        let y = self.nudge(y);
        self.add(row, y)
    }
    fn apart(&self, ty: Type) -> u32 {
        if self.close && !ty.is_float() { (ty.bytes() / 2).max(1) } else { ty.bytes() }
    }
    fn place(&mut self, k: usize) -> Value {
        let i = self.index();
        if self.checked {
            let c = self.b.cmp(Cc::Ult, i, self.len);
            self.b.emit(Inst::Check(c, TrapCode::Bounds));
        }
        self.b.addr(self.ptrs[k], i, self.apart(self.tys[k]), 0)
    }
    fn own_place(&mut self, k: usize) -> Value {
        let last = self.levels.len() - 1;
        if self.sums && last > 0 && self.r.chance(95) {
            return self.sum_place(k);
        }
        let across = last > 0 && self.r.chance(70);
        let mut i = self.levels[if across { last } else { 0 }].iv;
        if across {
            let row = self.b.bin(BinOp::Mul, i, self.levels[last - 1].dim);
            i = self.b.bin(BinOp::Add, row, self.levels[last - 1].iv);
        }
        for d in 1..if across { 0 } else { last + 1 } {
            let row = self.b.bin(BinOp::Mul, i, self.levels[d].dim);
            i = self.b.bin(BinOp::Add, row, self.levels[d].iv);
        }
        if self.checked {
            let c = self.b.cmp(Cc::Ult, i, self.len);
            self.b.emit(Inst::Check(c, TrapCode::Bounds));
        }
        self.b.addr(self.ptrs[k], i, self.apart(self.tys[k]), 0)
    }
    fn sum_place(&mut self, k: usize) -> Value {
        let last = self.levels.len() - 1;
        let mut i = self.levels[last].iv;
        if last > 1 {
            let dim = if self.r.chance(90) { self.levels[last].dim } else { self.dims[0] };
            let row = self.b.bin(BinOp::Mul, self.levels[0].iv, dim);
            i = self.b.bin(BinOp::Add, row, i);
        }
        if self.checked {
            let c = self.b.cmp(Cc::Ult, i, self.len);
            self.b.emit(Inst::Check(c, TrapCode::Bounds));
        }
        self.b.addr(self.ptrs[k], i, self.apart(self.tys[k]), 0)
    }
    fn load(&mut self) {
        let k = if self.tidy && self.r.chance(95) { self.r.range(1, REGIONS - 1) } else { self.r.below(REGIONS) };
        let p = self.place(k);
        let (ty, m) = (self.tys[k], Mem::align(self.apart(self.tys[k])));
        let v = self.b.ins(Inst::Load(ty, p, 0, m));
        self.vals.push((self.tys[k], v));
    }
    fn store(&mut self, writes: &[usize]) {
        let k = if self.r.chance(70) { 0 } else { self.r.pick(writes) };
        let v = self.val(self.tys[k]);
        let p = if self.tidy && self.r.chance(95) { self.own_place(k) } else { self.place(k) };
        let m = Mem::align(self.apart(self.tys[k]));
        self.b.emit(Inst::Store(v, p, 0, m));
        if self.r.chance(if self.wide { 15 } else { 6 }) {
            let ty = match self.tys[k] {
                Type::F32 => Type::I32,
                Type::I32 => Type::F32,
                Type::F64 => Type::I64,
                Type::I64 => Type::F64,
                t => t,
            };
            let ty = if self.r.chance(60) { ty } else { self.tys[k] };
            let v = self.b.ins(Inst::Load(ty, p, 0, m));
            self.vals.push((ty, v));
        }
    }
    fn update(&mut self, writes: &[usize]) {
        let k = if self.r.chance(70) { 0 } else { self.r.pick(writes) };
        let (ty, m) = (self.tys[k], Mem::align(self.apart(self.tys[k])));
        let x = self.val(ty);
        let p = self.own_place(k);
        let old = self.b.ins(Inst::Load(ty, p, 0, m));
        let op = if ty.is_float() { self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul]) } else { self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Xor]) };
        let mut v = self.b.bin(op, old, x);
        if self.sums && self.r.chance(30) {
            let op = if ty.is_float() { self.r.pick(&[BinOp::FMax, BinOp::FAdd]) } else { self.r.pick(&[BinOp::SMin, BinOp::Mul]) };
            let y = self.val(ty);
            v = self.b.bin(op, v, y);
        }
        self.b.emit(Inst::Store(v, p, 0, m));
        if !self.sums || self.r.chance(10) {
            self.vals.push((ty, old));
        }
    }
    fn bounded(&mut self) -> Value {
        let x = self.val(Type::I64);
        let k = self.r.pick(&[0i64, 1, 8, 11, 12, 13, 31, 32, 33]);
        let (op, k) = if self.r.chance(30) { (BinOp::And, u64::MAX as i64 >> k.max(1)) } else { (self.r.pick(&[BinOp::LShr, BinOp::LShr, BinOp::AShr]), k) };
        let k = self.b.i64(k);
        self.b.bin(op, x, k)
    }
    fn at_the_edge(&mut self) {
        let x = self.bounded();
        let v = if self.r.chance(50) {
            let y = self.bounded();
            (Type::I64, self.b.bin(BinOp::Mul, x, y))
        } else {
            let op = self.r.pick(&[CastOp::SiToFp, CastOp::UiToFp]);
            let ty = self.r.pick(&[Type::F64, Type::F64, Type::F32]);
            (ty, self.b.cast(op, ty, x))
        };
        self.vals.push(v);
    }
    fn constant(&mut self, ty: Type) -> Value {
        let c = self.r.pick(&[0i64, 1, 2, 3, 5, -1]);
        match ty {
            Type::F32 => self.b.f32(c as f32 * 0.5),
            Type::F64 => self.b.f64(c as f64 * 0.5),
            t => self.b.iconst(t, c),
        }
    }
    fn val(&mut self, ty: Type) -> Value {
        let same: Vec<Value> = self.vals.iter().filter(|x| x.0 == ty).map(|x| x.1).collect();
        if !same.is_empty() && self.r.chance(85) {
            return same[same.len() - 1 - self.r.below(same.len()).min(self.r.below(same.len()))];
        }
        let others: Vec<(Type, Value)> = self.vals.iter().filter(|x| x.0 != ty).copied().collect();
        if !others.is_empty() && self.r.chance(50) {
            let (from, v) = self.r.pick(&others);
            let op = match (from.is_float(), ty.is_float()) {
                (true, true) if from == Type::F32 => CastOp::FpExt,
                (true, true) => CastOp::FpTrunc,
                (false, true) => self.r.pick(&[CastOp::SiToFp, CastOp::UiToFp]),
                (true, false) => return self.constant(ty),
                _ if from.bytes() > ty.bytes() => CastOp::Trunc,
                _ => self.r.pick(&[CastOp::Sext, CastOp::Zext]),
            };
            return self.b.cast(op, ty, v);
        }
        if self.r.chance(40) {
            let i = self.r.below(self.levels.len());
            let v = self.levels[i].iv;
            let v = if self.r.chance(40) {
                let j = self.r.below(self.levels.len());
                let j = self.levels[j].iv;
                let s = self.add(v, j);
                let one = self.b.i64(1);
                let t = self.add(s, one);
                self.mul(s, t)
            } else {
                v
            };
            return match ty {
                Type::I64 => v,
                t if t.is_float() => {
                    let op = self.r.pick(&[CastOp::SiToFp, CastOp::UiToFp]);
                    self.b.cast(op, t, v)
                }
                t => self.b.cast(CastOp::Trunc, t, v),
            };
        }
        self.constant(ty)
    }
    fn arith(&mut self) {
        let ty = if self.vals.is_empty() { self.tys[0] } else { self.r.pick(&self.vals.clone()).0 };
        let (x, y) = (self.val(ty), self.val(ty));
        let op = if ty.is_float() {
            self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMul, BinOp::FDiv, BinOp::FMax])
        } else {
            self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Xor, BinOp::SMin, BinOp::UMax])
        };
        let v = if self.r.chance(8) && !ty.is_float() {
            let k = self.r.pick(&[1i64, 2, 3, 7]);
            let (op, k) = self.r.pick(&[(BinOp::Shl, k), (BinOp::LShr, k), (BinOp::AShr, k), (BinOp::UDiv, 1 << k.min(6)), (BinOp::URem, 1 << k.min(6))]);
            let k = self.b.iconst(ty, k);
            self.b.bin(op, x, k)
        } else if self.r.chance(6) {
            let op = if ty.is_float() { self.r.pick(&[UnOp::FNeg, UnOp::FAbs]) } else { self.r.pick(&[UnOp::Neg, UnOp::Not]) };
            self.b.ins(Inst::Un(op, x))
        } else if self.r.chance(12) {
            let c = if ty.is_float() { self.b.ins(Inst::Fcmp(Fcc::Lt, x, y)) } else { self.b.cmp(Cc::Slt, x, y) };
            self.b.ins(Inst::Select(c, x, y))
        } else {
            self.b.bin(op, x, y)
        };
        self.vals.push((ty, v));
    }
    fn statements(&mut self, most: usize, writes: &[usize]) {
        for _ in 0..self.r.below(most + 1) {
            match self.r.below(8) {
                0..=2 => self.load(),
                3 => self.store(writes),
                4 | 5 if self.wide => self.at_the_edge(),
                _ => self.arith(),
            }
        }
    }
    fn level(&mut self, writes: &[usize]) {
        let depth = self.levels.len();
        let innermost = depth + 1 == self.depth;
        let dim = if self.depth == 3 || depth == 0 { self.dims[(depth == 2) as usize] } else { self.dims[1] };
        let trimmed = self.r.chance(15);
        let one = self.b.i64(1);
        let from = match self.r.below(12) {
            0 => one,
            1 if depth > 0 => self.levels[depth - 1].iv,
            _ => self.b.i64(0),
        };
        let to = if trimmed { if self.exact { self.b.ins(Inst::Ck(CkOp::USub, dim, one)) } else { self.b.bin(BinOp::USubSat, dim, one) } } else { dim };
        let ty = self.tys[0];
        let carried = self.r.chance(if self.sums { 3 } else if innermost && self.tidy { 85 } else if innermost { 60 } else if self.tidy { 3 } else { 15 });
        let start = self.constant(ty);
        let (head, body, done) = (self.b.block(), self.b.block(), self.b.block());
        self.b.jump(head, if carried { vec![from, start] } else { vec![from] }.as_slice());
        self.b.switch_to(head);
        let iv = self.b.f.add_param(head, Type::I64);
        let acc = carried.then(|| self.b.f.add_param(head, ty));
        let c = self.b.cmp(Cc::Ult, iv, to);
        self.b.br(c, body, &[], done, &[]);
        self.b.switch_to(body);
        self.levels.push(Level { iv, dim });
        let mark = self.vals.len();
        if self.sums && !innermost {
            self.load();
        } else {
            self.statements(2, writes);
        }
        if innermost {
            self.load();
            self.statements(3, writes);
            if acc.is_none() && self.r.chance(if self.sums { 95 } else { 15 }) {
                self.update(writes);
            } else if acc.is_none() {
                self.store(writes);
            }
        } else {
            self.level(writes);
            if !self.sums || self.r.chance(10) {
                self.statements(1, writes);
                if self.r.chance(if self.close { 60 } else { 15 }) {
                    self.update(writes);
                } else if self.r.chance(80) {
                    self.store(writes);
                }
            }
        }
        let next = acc.map(|a| {
            let x = self.val(ty);
            let op = if ty.is_float() { self.r.pick(&[BinOp::FAdd, BinOp::FAdd, BinOp::FMul, BinOp::FMax]) } else { self.r.pick(&[BinOp::Add, BinOp::Xor, BinOp::SMin]) };
            self.b.bin(op, a, x)
        });
        let step = self.b.i64(1);
        let ni = self.b.bin(BinOp::Add, iv, step);
        self.b.jump(head, &[Some(ni), next].into_iter().flatten().collect::<Vec<_>>());
        self.b.switch_to(done);
        self.levels.pop();
        self.vals.truncate(mark);
        if let Some(a) = acc {
            self.vals.push((ty, a));
        }
    }
}
