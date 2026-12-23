use dream_ir::{BinOp, Builder, CastOp, Function, Inst, InstId, Type, UnOp, Value};

pub fn expand_vectors(f: &mut Function) {
    if !f.values.iter().any(|v| v.ty.is_vector()) {
        return;
    }
    for b in f.blocks.ids() {
        if !f.blocks[b].insts.iter().any(|i| is_expanded(f, *i)) {
            continue;
        }
        let insts = std::mem::take(&mut f.blocks[b].insts);
        let term = std::mem::replace(&mut f.blocks[b].term, dream_ir::Term::None);
        for i in insts {
            if is_expanded(f, i) {
                let mut x = Builder::at(f, b);
                x.span = x.f.spans[i];
                let op = x.f.insts[i].op;
                let ty = x.f.ty(x.f.insts[i].first);
                x.f.insts[i].op = expanded(&mut x, op, ty);
            }
            f.blocks[b].insts.push(i);
        }
        f.blocks[b].term = term;
    }
}

fn is_expanded(f: &Function, i: InstId) -> bool {
    let op = &f.insts[i].op;
    match *op {
        Inst::Reduce(..) => true,
        Inst::Shuffle(a, b, c) => a != b && one_source(&f.consts[c], f.ty(a).lanes()).is_some(),
        _ => is_lanewise(f, op),
    }
}

fn one_source(mask: &[u8], lanes: u32) -> Option<bool> {
    let second = |l: &u8| *l as u32 >= lanes;
    if !mask.iter().any(second) {
        return Some(false);
    }
    mask.iter().all(second).then_some(true)
}

pub fn uniform(f: &Function, v: Value) -> Option<Result<Value, i64>> {
    match f.def_inst(v)? {
        Inst::Splat(_, x) => Some(f.as_iconst(x).map_or(Ok(x), Err)),
        Inst::Vconst(ty, c) => {
            let bytes = &f.consts[c];
            let size = ty.scalar_bytes() as usize;
            let first = &bytes[..size];
            bytes.chunks(size).all(|l| l == first).then(|| {
                let mut word = [0; 8];
                word[..size].copy_from_slice(first);
                Err(i64::from_le_bytes(word))
            })
        }
        _ => None,
    }
}

fn is_lanewise(f: &Function, op: &Inst) -> bool {
    use BinOp::*;
    match *op {
        Inst::Bin(o, a, b) => {
            let ty = f.ty(a);
            if !ty.is_vector() {
                return false;
            }
            let bits = ty.scalar_bits();
            match o {
                UDiv | SDiv | URem | SRem => true,
                Shl | LShr | AShr | Rotl | Rotr => bits == 1 || uniform(f, b).is_none(),
                SAddSat | SSubSat | UAddSat | USubSat => bits == 1,
                SMulHi | UMulHi => bits != 16 && bits != 32,
                _ => false,
            }
        }
        Inst::Un(o, a) => f.ty(a).is_vector() && matches!(o, UnOp::Clz | UnOp::Ctz | UnOp::Bitrev) && f.ty(a).scalar_bits() > 1,
        Inst::Fma(a, ..) => f.ty(a).is_vector(),
        Inst::Cast(o, to, a) if to.is_vector() => {
            let from = f.ty(a);
            match o {
                CastOp::FpToSi | CastOp::FpToUi => to.scalar() == Type::I64 || to.scalar() == Type::B1,
                CastOp::SiToFp | CastOp::UiToFp => from.scalar() == Type::I64,
                _ => false,
            }
        }
        _ => false,
    }
}

fn expanded(x: &mut Builder, op: Inst, ty: Type) -> Inst {
    match op {
        Inst::Reduce(o, a) => {
            let mut v = a;
            loop {
                let n = x.f.ty(v).lanes() as u8;
                if n == 2 {
                    let (low, high) = (x.ins(Inst::Extract(v, 0)), x.ins(Inst::Extract(v, 1)));
                    return Inst::Bin(o.bin(), low, high);
                }
                let [low, high] = [0..n / 2, n / 2..n].map(|lanes| {
                    let c = x.f.consts.push(lanes.collect());
                    x.ins(Inst::Shuffle(v, v, c))
                });
                v = x.bin(o.bin(), low, high);
            }
        }
        Inst::Shuffle(a, b, c) => {
            let lanes = x.f.ty(a).lanes();
            if one_source(&x.f.consts[c], lanes) == Some(true) {
                let mask = x.f.consts[c].iter().map(|l| l - lanes as u8).collect();
                Inst::Shuffle(b, b, x.f.consts.push(mask))
            } else {
                Inst::Shuffle(a, a, c)
            }
        }
        _ => {
            let mut parts = vec![];
            x.f.operands(&op, |v| parts.push(v));
            let zero = x.vconst(ty, &vec![0; ty.bytes() as usize]);
            let mut all = zero;
            for lane in 0..ty.lanes() as u8 {
                let p: Vec<Value> = parts.iter().map(|v| x.ins(Inst::Extract(*v, lane))).collect();
                let one = x.ins(match op {
                    Inst::Bin(o, ..) => Inst::Bin(o, p[0], p[1]),
                    Inst::Un(o, _) => Inst::Un(o, p[0]),
                    Inst::Fma(..) => Inst::Fma(p[0], p[1], p[2]),
                    Inst::Cast(o, ..) => Inst::Cast(o, ty.scalar(), p[0]),
                    _ => unreachable!(),
                });
                if lane as u32 + 1 == ty.lanes() {
                    return Inst::Insert(all, one, lane);
                }
                all = x.ins(Inst::Insert(all, one, lane));
            }
            unreachable!()
        }
    }
}
