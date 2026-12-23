use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const MEMORY: usize = 4096;
const OUT: usize = 2560;
const ANSWERS: usize = 3840;
const MOST: usize = 70;
const NUMBERS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const PURE: [BinOp; 11] = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::UMin, BinOp::SMax, BinOp::Shl, BinOp::LShr, BinOp::AShr];
const TRAPPING: [CkOp; 6] = [CkOp::UAdd, CkOp::USub, CkOp::UMul, CkOp::SAdd, CkOp::SSub, CkOp::SMul];

#[derive(Clone, Copy)]
struct Field {
    at: usize,
    ty: Type,
}

struct Plan {
    size: usize,
    tag: Field,
    fields: Vec<Field>,
    kinds: usize,
    wide: Type,
    stores: bool,
    traps: bool,
    readable: bool,
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6172_6d73);
    let p = plan(&mut r);
    let count = r.range(0, (OUT / p.size).min(MOST));
    let first = OUT - count * p.size;
    let mut mem: Vec<u8> = (0..MEMORY).map(|_| r.below(256) as u8).collect();
    let small = r.chance(60);
    for record in mem[first..OUT].chunks_mut(p.size) {
        let kind = if r.chance(3) { r.below(256) } else { r.below(p.kinds) };
        put(record, p.tag, kind as u64);
        for x in &p.fields {
            let v = if small && !r.chance(1) { r.below(100) as u64 } else { r.next() };
            put(record, *x, v);
        }
    }
    let mut m = Module::default();
    let mut params = vec![];
    for k in 0..2 {
        let mut q = Param::new(Type::PTR);
        q.flags = Param::NONNULL | if r.chance(70) { Param::NOALIAS } else { 0 } | if k == 0 && r.chance(70) { Param::READONLY } else { 0 };
        params.push(q);
    }
    params.extend([Param::new(Type::I64), Param::new(p.wide)]);
    let mut f = Function { sig: Sig { params, rets: vec![p.wide], errs: None, conv: Conv::Dream }, ..Function::default() };
    kernel(&mut Builder::start(&mut f), &mut r, &p);
    let sig = f.sig.clone();
    let id = m.declare("kernel", sig, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);

    let mut q = Param::new(Type::PTR);
    q.flags = Param::NONNULL;
    q.deref = MEMORY as u32;
    q.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![q], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let start = b.param(0);
    let mut args: Vec<Value> = [first, OUT].iter().map(|a| b.addr(start, Value::NONE, 1, *a as i32)).collect();
    args.push(b.i64(count as i64));
    args.push(b.iconst(p.wide, r.below(100) as i64));
    let out = b.call(Callee::Func(id), &[p.wide], &args);
    b.store(out[0], start, ANSWERS as i32);
    b.ret(&[]);
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    Case { module: m, entry, mem }
}

fn put(record: &mut [u8], x: Field, v: u64) {
    let n = x.ty.bytes() as usize;
    record[x.at..x.at + n].copy_from_slice(&v.to_le_bytes()[..n]);
}

fn plan(r: &mut Rng) -> Plan {
    let unit = r.pick(&[Type::I32, Type::I32, Type::I32, Type::I64, Type::I16]);
    let each = unit.bytes() as usize;
    let words = r.range(1, 4);
    let size = each * words;
    let tag = if r.chance(70) { Type::I8 } else { r.pick(&[Type::I16, unit]) };
    let tag = if tag.bytes() as usize > each { Type::I8 } else { tag };
    let room = (each - tag.bytes() as usize) / tag.bytes() as usize;
    let tag = Field { at: if r.chance(70) { 0 } else { r.below(words) * each + r.below(room + 1) * tag.bytes() as usize }, ty: tag };
    let mut fields: Vec<Field> = (0..words).filter(|k| *k != tag.at / each).map(|k| Field { at: k * each, ty: unit }).collect();
    if fields.is_empty() || r.chance(25) {
        fields.push(tag);
    }
    let wide = if r.chance(60) { Type::I64 } else { r.pick(&NUMBERS) };
    Plan { size, tag, fields, kinds: r.range(2, 8), wide, stores: r.chance(35), traps: r.chance(50), readable: r.chance(85) }
}

fn sized(b: &mut Builder, r: &mut Rng, v: Value, to: Type) -> Value {
    let from = b.f.ty(v);
    match from.bytes().cmp(&to.bytes()) {
        std::cmp::Ordering::Equal => v,
        std::cmp::Ordering::Less => b.cast(if r.chance(70) { CastOp::Zext } else { CastOp::Sext }, to, v),
        std::cmp::Ordering::Greater => b.cast(CastOp::Trunc, to, v),
    }
}

fn arm(b: &mut Builder, r: &mut Rng, p: &Plan, known: &[Value]) -> Value {
    let mut pool = known.to_vec();
    for _ in 0..r.below(4) {
        let x = r.pick(&pool);
        let y = if r.chance(35) { b.iconst(p.wide, r.below(9) as i64) } else { r.pick(&pool) };
        let made = if p.traps && r.chance(35) {
            b.ins(Inst::Ck(r.pick(&TRAPPING), x, y))
        } else {
            let op = r.pick(&PURE);
            let shifts = matches!(op, BinOp::Shl | BinOp::LShr | BinOp::AShr);
            let y = if shifts { b.iconst(p.wide, r.below(p.wide.scalar_bits() as usize) as i64) } else { y };
            b.bin(op, x, y)
        };
        pool.push(made);
    }
    *pool.last().unwrap()
}

fn kernel(b: &mut Builder, r: &mut Rng, p: &Plan) {
    let (from, to, n, start) = (b.param(0), b.param(1), b.param(2), b.param(3));
    let (zero, one, size) = (b.i64(0), b.i64(1), b.i64(p.size as i64));
    if p.readable {
        b.emit(Inst::Valid(from, n, p.size as u32));
    }
    let (head, join, done) = (b.block(), b.block(), b.block());
    let (i, sum) = (b.f.add_param(head, Type::I64), b.f.add_param(head, p.wide));
    let answer = b.f.add_param(join, p.wide);
    let second = r.chance(30).then(|| b.f.add_param(join, p.wide));
    let out = b.f.add_param(done, p.wide);
    let some = b.cmp(Cc::Ne, n, zero);
    b.br(some, head, &[zero, start], done, &[start]);
    b.switch_to(head);
    let offset = b.bin(BinOp::Mul, i, size);
    let at = b.addr(from, offset, 1, 0);
    let tag = b.load(p.tag.ty, at, p.tag.at as i32);
    let early = r.chance(60);
    let read = |b: &mut Builder, r: &mut Rng| -> Vec<Value> {
        let mut known = vec![];
        for x in &p.fields {
            let v = b.load(x.ty, at, x.at as i32);
            known.push(sized(b, r, v, p.wide));
        }
        known.push(start);
        known
    };
    let before = if early { read(b, r) } else { vec![] };
    let arms: Vec<Block> = (0..r.range(1, p.kinds)).map(|_| b.block()).collect();
    let joins_directly = r.chance(20);
    let keys = p.kinds.min(r.range(1, 8));
    let mut cases = vec![];
    for k in 0..keys {
        let key = if r.chance(90) { k as i64 } else { r.below(256) as i64 };
        let ty = p.tag.ty;
        let key = if ty == Type::I64 { key } else { key << (64 - ty.scalar_bits()) >> (64 - ty.scalar_bits()) };
        if cases.iter().any(|c: &(i64, Target)| c.0 == key) {
            continue;
        }
        let to = if joins_directly && k == 0 {
            let args = vec![start; 1 + second.is_some() as usize];
            b.target(join, &args)
        } else {
            let to = arms[k % arms.len()];
            b.target(to, &[])
        };
        cases.push((key, to));
    }
    let last = *arms.last().unwrap();
    let default = b.target(last, &[]);
    let cases = b.f.cases.extend(cases);
    b.term(Term::Switch { val: tag, cases, default });
    for a in arms {
        b.switch_to(a);
        let known = if early { before.clone() } else { read(b, r) };
        let mut args = vec![arm(b, r, p, &known)];
        if second.is_some() {
            args.push(arm(b, r, p, &known));
        }
        b.jump(join, &args);
    }
    b.switch_to(join);
    let mut term = answer;
    if let Some(x) = second {
        term = b.bin(r.pick(&[BinOp::Xor, BinOp::Add, BinOp::UMax]), term, x);
    }
    if r.chance(40) {
        term = b.bin(BinOp::Xor, term, start);
    }
    if p.stores {
        let at = b.addr(to, i, p.wide.bytes(), 0);
        b.store(term, at, 0);
    }
    let sum = if p.traps && r.chance(30) { b.ins(Inst::Ck(CkOp::UAdd, sum, term)) } else { b.bin(r.pick(&[BinOp::Add, BinOp::Xor, BinOp::UMax]), sum, term) };
    let next = b.bin(BinOp::Add, i, one);
    let more = b.cmp(Cc::Ult, next, n);
    b.br(more, head, &[next, sum], done, &[sum]);
    b.switch_to(done);
    b.ret(&[out]);
}
