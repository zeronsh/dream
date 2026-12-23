use crate::fold;
use dream_base::{FxHashMap, Span};
use dream_ir::*;

pub fn rename(f: &mut Function, blocks: &[Block], names: &FxHashMap<Value, Value>) {
    if names.is_empty() {
        return;
    }
    let mut now: Vec<Value> = f.values.ids().collect();
    for (&old, &new) in names {
        let mut new = new;
        while let Some(next) = names.get(&new) {
            new = *next;
        }
        now[old.0 as usize] = new;
    }
    rename_all(f, blocks.iter().copied(), &now);
}

pub fn rename_all(f: &mut Function, blocks: impl IntoIterator<Item = Block>, now: &[Value]) {
    for b in blocks {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, |v| now[v.0 as usize]);
        }
        f.map_term_operands(b, |v| now[v.0 as usize]);
    }
}

pub struct Emitter<'a> {
    pub f: &'a mut Function,
    pub out: Vec<InstId>,
    pub leaves: Vec<InstId>,
    pub span: Span,
    constants: Vec<(Type, u64, Value)>,
}

impl<'a> Emitter<'a> {
    pub fn new(f: &'a mut Function) -> Emitter<'a> {
        Emitter { f, out: vec![], leaves: vec![], span: Span::NONE, constants: vec![] }
    }
    pub fn emit(&mut self, op: Inst) -> Value {
        let tys = self.f.result_types(&op).unwrap();
        let i = self.f.make_inst(op, tys.as_slice(), self.span);
        self.out.push(i);
        self.f.insts[i].first
    }
    pub fn constant(&mut self, ty: Type, bits: u64) -> Value {
        let bits = bits & fold::mask(ty.scalar_bits());
        if let Some(z) = self.constants.iter().find(|z| z.0 == ty && z.1 == bits) {
            return z.2;
        }
        let op = if ty.is_vector() {
            let c = self.f.consts.push(fold::pack(ty, &vec![bits; ty.lanes() as usize]));
            Inst::Vconst(ty, c)
        } else if ty.is_float() {
            Inst::Fconst(ty, bits)
        } else {
            fold::iconst(ty, bits)
        };
        let i = self.f.make_inst(op, &[ty], Span::NONE);
        self.leaves.push(i);
        let v = self.f.insts[i].first;
        self.constants.push((ty, bits, v));
        v
    }
    pub fn flush_leaves(&mut self) {
        let old = std::mem::take(&mut self.f.blocks[Function::ENTRY].insts);
        let mut entry = std::mem::take(&mut self.leaves);
        entry.extend(old);
        self.f.blocks[Function::ENTRY].insts = entry;
    }
    pub fn cast(&mut self, op: CastOp, ty: Type, v: Value) -> Value {
        self.emit(Inst::Cast(op, ty, v))
    }
    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        self.emit(Inst::Bin(op, a, b))
    }
    fn shuffle(&mut self, a: Value, b: Value, lanes: Vec<u8>) -> Value {
        let c = self.f.consts.push(lanes.into());
        self.emit(Inst::Shuffle(a, b, c))
    }
    pub fn coerce(&mut self, v: Value, to: Type) -> Value {
        let from = self.f.ty(v);
        if from == to {
            return v;
        }
        if from.scalar() == Type::B1 {
            let v = self.cast(CastOp::Zext, Type::I8.vec(from.lanes()), v);
            return self.coerce(v, to);
        }
        if to.scalar() == Type::B1 {
            let v = self.coerce(v, Type::I8.vec(to.lanes()));
            return self.cast(CastOp::Trunc, to, v);
        }
        if from.is_ptr() {
            let v = self.cast(CastOp::PtrToInt, Type::I64, v);
            let v = self.resize(v, Type::int_of_bytes(from.bytes()));
            return self.coerce(v, to);
        }
        if to.is_ptr() {
            let v = self.coerce(v, Type::int_of_bytes(to.bytes()));
            let v = self.resize(v, Type::I64);
            return self.cast(CastOp::IntToPtr, to, v);
        }
        self.cast(CastOp::Bitcast, to, v)
    }
    fn resize(&mut self, v: Value, to: Type) -> Value {
        match self.f.ty(v).bytes().cmp(&to.bytes()) {
            std::cmp::Ordering::Less => self.cast(CastOp::Zext, to, v),
            std::cmp::Ordering::Equal => v,
            std::cmp::Ordering::Greater => self.cast(CastOp::Trunc, to, v),
        }
    }
    pub fn extract_bytes(&mut self, v: Value, at: u32, ty: Type) -> Value {
        let from = self.f.ty(v);
        if from.bytes() == ty.bytes() {
            return self.coerce(v, ty);
        }
        if from.is_vector() && from.scalar() == ty {
            return self.emit(Inst::Extract(v, (at / ty.bytes()) as u8));
        }
        if ty.bytes() > 8 {
            let (n, first) = (ty.lanes(), at / ty.scalar_bytes());
            let v = self.coerce(v, ty.scalar().vec(from.bytes() / ty.scalar_bytes()));
            return self.shuffle(v, v, (first..first + n).map(|l| l as u8).collect());
        }
        let int = Type::int_of_bytes(ty.bytes());
        let part = if from.is_vector() {
            let v = self.coerce(v, int.vec(from.bytes() / ty.bytes()));
            self.emit(Inst::Extract(v, (at / ty.bytes()) as u8))
        } else {
            let whole = Type::int_of_bytes(from.bytes());
            let mut v = self.coerce(v, whole);
            if at > 0 {
                let n = self.constant(whole, at as u64 * 8);
                v = self.bin(BinOp::LShr, v, n);
            }
            self.cast(CastOp::Trunc, int, v)
        };
        self.coerce(part, ty)
    }
    pub fn insert_bytes(&mut self, old: Value, at: u32, v: Value) -> Value {
        let (whole_ty, ty) = (self.f.ty(old), self.f.ty(v));
        if whole_ty.bytes() == ty.bytes() {
            return self.coerce(v, whole_ty);
        }
        if ty.bytes() > 8 {
            let lanes = whole_ty.bytes() / ty.scalar_bytes();
            let (n, first) = (ty.lanes(), at / ty.scalar_bytes());
            let old = self.coerce(old, ty.scalar().vec(lanes));
            let wide = self.shuffle(v, v, (0..lanes).map(|l| (l % n) as u8).collect());
            let new = self.shuffle(old, wide, (0..lanes).map(|l| if (first..first + n).contains(&l) { lanes + l } else { l } as u8).collect());
            return self.coerce(new, whole_ty);
        }
        let int = Type::int_of_bytes(ty.bytes());
        let part = self.coerce(v, int);
        if whole_ty.is_vector() && whole_ty.scalar() == ty {
            return self.emit(Inst::Insert(old, v, (at / ty.bytes()) as u8));
        }
        if whole_ty.is_vector() {
            let old = self.coerce(old, int.vec(whole_ty.bytes() / ty.bytes()));
            let new = self.emit(Inst::Insert(old, part, (at / ty.bytes()) as u8));
            return self.coerce(new, whole_ty);
        }
        let whole = Type::int_of_bytes(whole_ty.bytes());
        let old = self.coerce(old, whole);
        let mut wide = self.cast(CastOp::Zext, whole, part);
        if at > 0 {
            let n = self.constant(whole, at as u64 * 8);
            wide = self.bin(BinOp::Shl, wide, n);
        }
        let hole = self.constant(whole, !(fold::mask(ty.bytes() * 8) << (at * 8)));
        let kept = self.bin(BinOp::And, old, hole);
        let new = self.bin(BinOp::Or, kept, wide);
        self.coerce(new, whole_ty)
    }
}

pub fn append_args(f: &mut Function, p: Block, mut added: impl FnMut(&mut Function, Block) -> Vec<Value>) {
    let mut t = f.blocks[p].term;
    let mut extend = |f: &mut Function, t: &mut Target| {
        let new = added(f, t.block);
        if !new.is_empty() {
            let mut l = f.vals[t.args].to_vec();
            l.extend(new);
            t.args = f.vals.extend(l);
        }
    };
    match &mut t {
        Term::Jump(t) => extend(f, t),
        Term::Br { then, els, .. } => {
            extend(f, then);
            extend(f, els);
        }
        Term::Switch { cases, default, .. } => {
            let mut copied = f.cases[*cases].to_vec();
            copied.iter_mut().for_each(|c| extend(f, &mut c.1));
            *cases = f.cases.extend(copied);
            extend(f, default);
        }
        Term::Invoke { ok, err, .. } => {
            extend(f, ok);
            extend(f, err);
        }
        _ => {}
    }
    f.blocks[p].term = t;
}
