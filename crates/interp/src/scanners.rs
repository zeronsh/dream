use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_base::List;
use dream_ir::build::Builder;
use dream_ir::*;

const MEMORY: usize = 1024;
const TEXT: usize = 256;
const OUT: usize = 512;
const ANSWERS: usize = 768;
const MOST: usize = 90;
const PURE: [BinOp; 6] = [BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Xor, BinOp::UMax, BinOp::Or];

struct Scanner {
    state: Type,
    states: usize,
    letters: usize,
    traps: bool,
    stores: bool,
    second: bool,
}

struct Turn {
    byte: Value,
    i: Value,
    state: Value,
    column: Value,
    sums: Vec<Value>,
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x7363_616e);
    let s = Scanner { state: r.pick(&[Type::I8, Type::I8, Type::I32, Type::I64]), states: r.range(2, 5), letters: r.range(2, 5), traps: r.chance(40), stores: r.chance(35), second: r.chance(45) };
    let count = r.range(0, MOST);
    let mut mem: Vec<u8> = (0..MEMORY).map(|_| r.below(256) as u8).collect();
    for b in &mut mem[TEXT..TEXT + MOST] {
        *b = if r.chance(4) { r.below(256) } else { r.below(s.letters + 1) } as u8;
    }
    let mut m = Module::default();
    let mut from = Param::new(Type::PTR);
    from.flags = Param::NONNULL | if r.chance(70) { Param::NOALIAS } else { 0 };
    let params = vec![from, from, Param::new(Type::I64), Param::new(s.state), Param::new(Type::I64)];
    let mut f = Function { sig: Sig { params, rets: vec![s.state, Type::I64, Type::I64], errs: None, conv: Conv::Dream }, ..Function::default() };
    scan(&mut Builder::start(&mut f), &mut r, &s);
    let sig = f.sig.clone();
    let id = m.declare("scan", sig, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);

    let mut q = Param::new(Type::PTR);
    q.flags = Param::NONNULL;
    q.deref = MEMORY as u32;
    q.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![q], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let start = b.param(0);
    let first = if r.chance(8) { r.below(200) } else { r.below(s.states) };
    let args = [b.addr(start, Value::NONE, 1, TEXT as i32), b.addr(start, Value::NONE, 1, OUT as i32), b.i64(count as i64), b.iconst(s.state, first as i64), b.i64(r.below(4) as i64)];
    let out = b.call(Callee::Func(id), &[s.state, Type::I64, Type::I64], &args);
    for (k, v) in out.iter().enumerate() {
        b.store(*v, start, (ANSWERS + 8 * k) as i32);
    }
    b.ret(&[]);
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    Case { module: m, entry, mem }
}

fn next_state(b: &mut Builder, r: &mut Rng, s: &Scanner, t: &Turn) -> Value {
    let (x, y) = (r.below(s.states) as i64, r.below(s.states) as i64);
    match r.below(10) {
        0 | 1 => t.state,
        2 => {
            let k = b.iconst(Type::I8, r.below(s.letters) as i64);
            let c = b.cmp(r.pick(&[Cc::Eq, Cc::Ne, Cc::Ult]), t.byte, k);
            let (x, y) = (b.iconst(s.state, x), b.iconst(s.state, y));
            b.ins(Inst::Select(c, x, y))
        }
        3 => {
            let k = b.iconst(Type::I8, r.below(s.letters) as i64);
            let c = b.cmp(Cc::Eq, t.byte, k);
            let (c, x) = (b.cast(CastOp::Zext, s.state, c), b.iconst(s.state, x));
            b.bin(BinOp::Add, c, x)
        }
        4 => {
            let one = b.iconst(s.state, 1);
            b.bin(BinOp::Xor, t.state, one)
        }
        5 if r.chance(30) => if s.state == Type::I8 { t.byte } else { b.cast(CastOp::Zext, s.state, t.byte) },
        _ => b.iconst(s.state, x),
    }
}

fn act(b: &mut Builder, r: &mut Rng, s: &Scanner, out: Value, t: &Turn) -> Vec<Value> {
    let mut sums = t.sums.clone();
    let wide = b.cast(CastOp::Zext, Type::I64, t.byte);
    for _ in 0..r.below(3) {
        let k = r.below(sums.len());
        let y = match r.below(3) {
            0 => wide,
            1 => b.i64(r.range(1, 9) as i64),
            _ => r.pick(&sums),
        };
        sums[k] = if s.traps && r.chance(40) { b.ins(Inst::Ck(r.pick(&[CkOp::UAdd, CkOp::SMul, CkOp::USub]), sums[k], y)) } else { b.bin(r.pick(&PURE), sums[k], y) };
    }
    if s.stores && r.chance(40) {
        let at = b.addr(out, t.i, 1, 0);
        b.store(t.byte, at, 0);
    }
    sums
}

fn choose(b: &mut Builder, val: Value, ways: &[Block]) {
    let to = |block: &Block| Target { block: *block, args: List::EMPTY };
    let cases = b.f.cases.extend(ways[1..].iter().enumerate().map(|(k, w)| (k as i64, to(w))));
    b.term(Term::Switch { val, cases, default: to(&ways[0]) });
}

fn scan(b: &mut Builder, r: &mut Rng, s: &Scanner) {
    let (text, out, n, first, column) = (b.param(0), b.param(1), b.param(2), b.param(3), b.param(4));
    let (zero, one) = (b.i64(0), b.i64(1));
    if r.chance(85) {
        b.emit(Inst::Valid(text, n, 1));
    }
    let (head, body, join, done) = (b.block(), b.block(), b.block(), b.block());
    let tys = [Type::I64, s.state, Type::I64, Type::I64, Type::I64];
    let at_head: Vec<Value> = tys.iter().map(|t| b.f.add_param(head, *t)).collect();
    let at_join: Vec<Value> = tys.iter().map(|t| b.f.add_param(join, *t)).collect();
    let started = if r.chance(35) { b.iconst(s.state, r.below(s.states) as i64) } else { first };
    b.jump(head, &[zero, started, if s.second { column } else { zero }, zero, one]);
    b.switch_to(head);
    let more = b.cmp(Cc::Ult, at_head[0], n);
    b.br(more, body, &[], done, &[]);
    b.switch_to(body);
    let at = b.addr(text, at_head[0], 1, 0);
    let byte = b.load(Type::I8, at, 0);
    let t = Turn { byte, i: at_head[0], state: at_head[1], column: at_head[2], sums: at_head[3..].to_vec() };
    let ways: Vec<Block> = (0..r.range(1, s.states)).map(|_| b.block()).collect();
    if r.chance(50) {
        choose(b, t.state, &ways);
    } else {
        for (k, w) in ways[1..].iter().enumerate() {
            let next = b.block();
            let key = b.iconst(s.state, k as i64);
            if r.chance(75) {
                let c = b.cmp(Cc::Eq, t.state, key);
                b.br(c, *w, &[], next, &[]);
            } else {
                let c = b.cmp(r.pick(&[Cc::Ne, Cc::Ugt]), t.state, key);
                b.br(c, next, &[], *w, &[]);
            }
            b.switch_to(next);
        }
        b.jump(ways[0], &[]);
    }
    for w in ways {
        b.switch_to(w);
        let letters: Vec<Block> = (0..r.range(1, s.letters)).map(|_| b.block()).collect();
        choose(b, byte, &letters);
        for l in letters {
            b.switch_to(l);
            if s.second && r.chance(40) {
                let (yes, no) = (b.block(), b.block());
                let two = b.i64(r.below(3) as i64);
                let c = b.cmp(Cc::Eq, t.column, two);
                b.br(c, yes, &[], no, &[]);
                b.switch_to(no);
                turn(b, r, s, out, &t, join, n);
                b.switch_to(yes);
            }
            turn(b, r, s, out, &t, join, n);
        }
    }
    b.switch_to(join);
    b.jump(head, &at_join);
    b.switch_to(done);
    b.ret(&[at_head[1], at_head[3], at_head[4]]);
}

fn turn(b: &mut Builder, r: &mut Rng, s: &Scanner, out: Value, t: &Turn, join: Block, n: Value) {
    let sums = act(b, r, s, out, t);
    let state = next_state(b, r, s, t);
    let column = match r.below(4) {
        _ if !s.second => t.column,
        0 => b.i64(0),
        1 => {
            let one = b.i64(1);
            b.bin(BinOp::Add, t.column, one)
        }
        _ => t.column,
    };
    let step = b.i64(if r.chance(88) { 1 } else { 2 });
    let i = b.bin(BinOp::Add, t.i, step);
    let i = if r.chance(5) { b.bin(BinOp::UMin, i, n) } else { i };
    b.jump(join, &[i, state, column, sums[0], sums[1]]);
}
