use super::plan::*;
use dream_ir::*;

#[derive(Clone, Copy, Default, Debug)]
pub struct Res {
    pub load: f64,
    pub store: f64,
    pub alu: f64,
    pub shuffle: f64,
    pub fp: f64,
    pub other: f64,
}
impl Res {
    pub fn add(&mut self, o: Res, k: f64) {
        self.load += o.load * k;
        self.store += o.store * k;
        self.alu += o.alu * k;
        self.shuffle += o.shuffle * k;
        self.fp += o.fp * k;
        self.other += o.other * k;
    }
    fn uops(&self) -> f64 {
        self.load + self.store + self.alu + self.shuffle + self.fp + self.other
    }
    pub fn vector_cycles(&self) -> f64 {
        (self.load / 2.0).max(self.store).max((self.alu + self.shuffle) / 4.0).max(self.shuffle / 2.0).max(self.fp / 2.0).max(self.uops() / 5.0) + self.other
    }
    pub fn scalar_cycles(&self) -> f64 {
        (self.load / 3.0).max(self.store / 2.0).max(self.alu / 4.0).max(self.fp / 2.0).max(self.uops() / 5.0) + self.other
    }
}
const fn alu(n: f64) -> Res {
    Res { load: 0.0, store: 0.0, alu: n, shuffle: 0.0, fp: 0.0, other: 0.0 }
}
const fn shuffle(n: f64) -> Res {
    Res { load: 0.0, store: 0.0, alu: 0.0, shuffle: n, fp: 0.0, other: 0.0 }
}
const fn fp(n: f64) -> Res {
    Res { load: 0.0, store: 0.0, alu: 0.0, shuffle: 0.0, fp: n, other: 0.0 }
}

pub fn supported(f: &Function, op: &Inst) -> bool {
    let ty = |v: Value| f.ty(v);
    match *op {
        Inst::Bin(o, a, _) => {
            let t = ty(a);
            if t == Type::B1 {
                return matches!(o, BinOp::And | BinOp::Or | BinOp::Xor);
            }
            match o {
                BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => super::divide::supported(f, *op),
                BinOp::SAddSat | BinOp::SSubSat | BinOp::UAddSat | BinOp::USubSat => t.scalar_bytes() <= 2,
                BinOp::SMulHi | BinOp::UMulHi => t == Type::I16,
                _ => true,
            }
        }
        Inst::Ck(o, a, _) => o.wrapping() != BinOp::Mul && ty(a) != Type::B1,
        Inst::Un(o, a) => {
            if ty(a) == Type::B1 {
                return o == UnOp::Not;
            }
            o != UnOp::MoveMask
        }
        Inst::Cmp(cc, a, _) => (ty(a).is_int() && ty(a) != Type::B1) || ty(a) == Type::B1 && matches!(cc, Cc::Eq | Cc::Ne),
        Inst::Fcmp(..) | Inst::Select(..) | Inst::Fma(..) => true,
        Inst::Cast(o, to, a) => {
            let from = ty(a);
            match o {
                CastOp::Zext | CastOp::Sext => !to.is_ptr(),
                CastOp::Trunc => true,
                CastOp::SiToFp | CastOp::UiToFp => from != Type::B1 && from.scalar_bits() <= 32,
                CastOp::FpToSi => to == Type::I32,
                CastOp::FpExt | CastOp::FpTrunc => true,
                CastOp::Bitcast => true,
                _ => false,
            }
        }
        _ => false,
    }
}

fn split(vf: u32, bytes: u32) -> f64 {
    ((vf * bytes) as f64 / VBYTES as f64).max(1.0)
}

fn vector_op(f: &Function, op: &Inst, ty: Type, vf: u32) -> Res {
    let n = split(vf, ty.scalar_bytes());
    let sb = ty.scalar_bytes();
    let mut r = Res::default();
    match *op {
        Inst::Bin(o, a, _) if f.ty(a) == Type::B1 => {
            let _ = o;
            r.add(alu(1.0), n.max(split(vf, 4)));
        }
        Inst::Bin(o, a, b) => {
            let known = f.as_iconst(b).is_some() || f.as_iconst(a).is_some();
            let c = match o {
                BinOp::Mul => match sb {
                    1 => alu(5.0),
                    2 => alu(1.0),
                    4 => fp(1.0),
                    _ => alu(7.0),
                },
                BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax if sb == 8 => alu(if matches!(o, BinOp::SMin | BinOp::SMax) { 2.0 } else { 4.0 }),
                BinOp::Shl | BinOp::LShr if sb >= 4 => alu(1.0),
                BinOp::AShr if sb == 4 => alu(1.0),
                BinOp::Shl | BinOp::LShr | BinOp::AShr if known && sb >= 2 => alu(if sb == 8 { 2.0 } else { 1.0 }),
                BinOp::Shl | BinOp::LShr | BinOp::AShr => alu(6.0),
                BinOp::Rotl | BinOp::Rotr => alu(3.0),
                BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FMin | BinOp::FMax => fp(1.0),
                BinOp::FDiv => fp(if sb == 8 { 10.0 } else { 7.0 }),
                BinOp::FCopysign => alu(3.0),
                BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem => {
                    r.add(if sb == 4 { fp(2.0) } else { alu(1.0) }, n);
                    alu(6.0)
                }
                _ => alu(1.0),
            };
            r.add(c, n);
        }
        Inst::Ck(o, ..) => r.add(alu(if signed_ck(o) { 5.0 } else { 3.0 }), n),
        Inst::Un(o, _) => {
            let c = match o {
                UnOp::FSqrt => fp(if sb == 8 { 9.0 } else { 6.0 }),
                UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound => fp(1.0),
                UnOp::Popcnt => alu(8.0),
                UnOp::Bitrev => alu(7.0),
                UnOp::Ctz => alu(10.0),
                UnOp::Clz => alu(17.0),
                UnOp::Abs if sb == 8 => alu(3.0),
                _ => alu(1.0),
            };
            r.add(c, n);
        }
        Inst::Cmp(cc, a, _) => {
            let b = f.ty(a).scalar_bytes();
            let unsigned = matches!(cc, Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge) && b >= 4;
            r.add(alu(if unsigned { 3.0 } else { 1.0 }), split(vf, b));
        }
        Inst::Fcmp(_, a, _) => r.add(fp(1.0), split(vf, f.ty(a).scalar_bytes())),
        Inst::Select(..) => r.add(alu(1.0), n),
        Inst::Fma(..) => r.add(fp(1.0), n),
        Inst::Cast(o, to, a) => {
            let from = f.ty(a);
            let (s, t) = (from.scalar_bytes(), to.scalar_bytes());
            let wide = split(vf, s.max(t));
            match o {
                CastOp::Zext if from == Type::B1 => r.add(alu(1.0), n),
                CastOp::Zext | CastOp::Sext => {
                    r.add(shuffle(1.0), n);
                    r.add(shuffle(0.5), n);
                }
                CastOp::Trunc => r.add(shuffle(2.0), split(vf, s)),
                CastOp::Bitcast => {}
                _ => {
                    r.add(fp(1.0), wide);
                    r.add(shuffle(1.0), wide);
                }
            }
        }
        _ => r.add(alu(1.0), n),
    }
    r
}

fn scalar_op(op: &Inst) -> Res {
    match op {
        Inst::Load(..) => Res { load: 1.0, ..Res::default() },
        Inst::Store(..) => Res { store: 1.0, ..Res::default() },
        Inst::Bin(o, ..) if o.is_float() => fp(if *o == BinOp::FDiv { 5.0 } else { 1.0 }),
        Inst::Fma(..) | Inst::Fcmp(..) => fp(1.0),
        Inst::Un(UnOp::FSqrt, _) => fp(5.0),
        Inst::Bin(BinOp::Mul, ..) => alu(2.0),
        Inst::Ck(..) => alu(1.5),
        Inst::Check(..) => alu(1.0),
        Inst::Iconst(..) | Inst::Fconst(..) | Inst::Addr { .. } | Inst::Assume(_) | Inst::Valid(..) | Inst::Nop | Inst::Vconst(..) => Res::default(),
        Inst::Cast(CastOp::Zext | CastOp::Trunc, ..) => alu(0.5),
        Inst::Select(..) => alu(1.0),
        _ => alu(1.0),
    }
}

fn widths(f: &Function, p: &Plan) -> (u32, u32) {
    let mut small = 8;
    let mut big = 1;
    let mut note = |t: Type| {
        small = small.min(t.scalar_bytes());
        big = big.max(t.scalar_bytes());
    };
    for &v in &p.need {
        if f.ty(v) != Type::B1 {
            note(f.ty(v));
        }
    }
    for m in p.mem.values() {
        if m.store.is_some() || p.need.contains(&f.insts[m.inst].first) {
            note(m.ty);
        }
    }
    for r in &p.reds {
        if r.count.is_none() {
            note(f.ty(r.param));
        }
    }
    if big < small { (8, 8) } else { (small, big) }
}

pub fn epilogue(f: &Function, p: &Plan) -> Option<u32> {
    let (small, big) = widths(f, p);
    let vf = if small == 1 { 16 } else { VBYTES / big.max(small) };
    let simple = p.conflicts.is_empty() && p.flagged.is_empty() && p.start_checks.is_empty() && !p.leave_one && !p.gap;
    let left = p.trip.known.map_or(u64::MAX, |k| k % p.vf as u64);
    (simple && vf >= 4 && p.vf >= 2 * vf && left >= vf as u64).then_some(vf)
}

pub fn choose(pl: &mut Planner, p: &Plan, max_vf: u32) -> Option<(f64, u32)> {
    let f = pl.function();
    let mut scalar = Res::default();
    let mut branches = 0.0;
    for &b in &p.blocks {
        let w = if pl.unconditional(p, b) { 1.0 } else { 0.5 };
        for &i in &f.blocks[b].insts {
            scalar.add(scalar_op(&f.insts[i].op), w);
        }
        if let Term::Br { then, els, .. } = f.blocks[b].term {
            scalar.add(alu(0.5), w);
            let inner = [then, els].iter().all(|t| pl.s.n.loops.contains(p.l, t.block));
            if inner && b != p.shape.latch {
                branches += 1.5 * w;
            }
        }
    }
    let chain = p.reds.iter().map(|r| r.terms.len()).max().unwrap_or(0) as f64;
    let scalar_cycles = scalar.scalar_cycles().max(chain).max(1.0) + branches;
    let (small, big) = widths(f, p);
    let top = (4 * VBYTES / small).min(8 * VBYTES / big).min(max_vf).min(128);
    let mut best: Option<(f64, u32)> = None;
    let mut vf = 2;
    while vf <= top {
        if p.trip.known.is_some_and(|k| k < vf as u64 + p.leave_one as u64) {
            break;
        }
        let r = vector_cost(f, p, vf);
        let regs: f64 = p.reds.iter().map(|r| split(vf, f.ty(r.param).scalar_bytes())).sum::<f64>();
        if regs <= 12.0 {
            let mut cycles = r.vector_cycles().max(chain) + 0.6;
            if let Some(k) = p.trip.known {
                let whole = k / vf as u64;
                cycles += scalar_cycles * (k - whole * vf as u64) as f64 / whole as f64;
            }
            let per = cycles / vf as f64;
            if best.is_none_or(|b| per < b.0 * 0.97) {
                best = Some((per, vf));
            }
        }
        vf *= 2;
    }
    let (per, vf) = best?;
    if per * 1.2 > scalar_cycles {
        if std::env::var_os("DREAM_VEC_DEBUG").is_some() {
            eprintln!("not vectorized: {per:.2} vector cycles per element at vf {vf}, {scalar_cycles:.2} scalar");
        }
        return None;
    }
    Some((per, vf))
}

fn vector_cost(f: &Function, p: &Plan, vf: u32) -> Res {
    let mut r = alu(2.0);
    for m in p.mem.values() {
        let used = m.store.is_some() || p.need.contains(&f.insts[m.inst].first);
        if !used {
            continue;
        }
        let n = split(vf, m.ty.bytes());
        let access = if m.store.is_some() { Res { store: 1.0, ..Res::default() } } else { Res { load: 1.0, ..Res::default() } };
        match m.shape {
            Shape::Consecutive => r.add(access, n),
            Shape::Reverse => {
                r.add(access, n);
                r.add(shuffle(1.5), n);
            }
            Shape::Uniform => {
                r.add(access, 1.0);
                r.add(shuffle(1.0), 1.0);
            }
            Shape::Strided { factor, .. } => {
                r.add(access, n * if m.store.is_some() { 1.0 } else { 0.7 * factor as f64 });
                r.add(shuffle(1.5), n * (factor - 1) as f64);
            }
            Shape::Gather => {
                r.add(access, vf as f64);
                r.add(shuffle(2.0), vf as f64);
                r.add(alu(0.5), vf as f64);
            }
        }
        if m.store.is_some() && !p.same_mask.contains_key(&m.block) && m.block != p.shape.header {
            r.add(Res { load: 1.0, alu: 1.0, ..Res::default() }, n);
        }
    }
    for &v in &p.need {
        let ty = f.ty(v);
        if p.polys.contains_key(&v) {
            r.add(alu(1.0), split(vf, ty.scalar_bytes()));
            continue;
        }
        match f.values[v].def {
            Def::Inst(i, _) => {
                let op = f.insts[i].op;
                if !matches!(op, Inst::Load(..)) {
                    let ck_free = matches!(op, Inst::Ck(..)) && !p.flagged.contains(&i);
                    if ck_free { r.add(alu(1.0), split(vf, ty.scalar_bytes())) } else { r.add(vector_op(f, &op, ty, vf), 1.0) }
                }
            }
            Def::Param(b, _) if b != p.shape.header => r.add(alu(1.0), split(vf, ty.scalar_bytes().max(4))),
            _ => {}
        }
    }
    for h in &p.headers {
        if let Header::Rec(v) = h {
            r.add(shuffle(2.0), split(vf, f.ty(*v).scalar_bytes()));
        }
    }
    for x in &p.reds {
        let n = split(vf, f.ty(x.param).scalar_bytes());
        match (x.count, x.overflow) {
            (Some(_), _) => r.add(alu(1.0), split(vf, 4)),
            (_, Overflow::Magnitude) => r.add(alu(1.0 + x.signed as u32 as f64), n * x.terms.len() as f64),
            (_, Overflow::AbsSum) => {
                r.add(alu(1.5), 2.0 * n * x.terms.len() as f64);
                r.add(shuffle(1.5), 2.0 * n * x.terms.len() as f64);
            }
            _ => {}
        }
    }
    let bails = p.bails.len() as f64;
    if bails > 0.0 || !p.deferred && !p.flagged.is_empty() {
        r.add(alu(3.0), 1.0);
        r.add(alu(1.0), bails * split(vf, 1).max(1.0));
    }
    r
}
