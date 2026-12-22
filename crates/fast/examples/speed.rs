use dream_base::Span;
use dream_interp::fuzz::{Config, generate};
use dream_interp::rng::Rng;
use dream_ir::*;
use dream_obj::Target;
use std::hint::black_box;
use std::time::{Duration, Instant};

struct Gen<'a> {
    r: Rng,
    b: Builder<'a>,
    ints: Vec<Value>,
    words: Vec<Value>,
    floats: Vec<Value>,
    pointers: Vec<Value>,
    callees: &'a [FuncId],
    line: u32,
}

impl Gen<'_> {
    fn pick(&mut self, from: fn(&Self) -> &Vec<Value>) -> Value {
        let v = from(self);
        let recent = v.len().min(12);
        let k = v.len() - 1 - self.r.below(recent);
        from(self)[k]
    }
    fn int(&mut self) -> Value {
        self.pick(|g| &g.ints)
    }
    fn int_or_constant(&mut self) -> Value {
        if self.r.chance(35) {
            let k = self.r.below(100) as i64 + 1;
            return self.b.i64(k);
        }
        self.int()
    }
    fn checked_element(&mut self, scale: u32) -> Value {
        let (p, i) = (self.pick(|g| &g.pointers), self.int());
        let n = self.b.load(Type::I64, p, 8);
        let ok = self.b.cmp(Cc::Ult, i, n);
        self.b.emit(Inst::Check(ok, TrapCode::Bounds));
        let data = self.b.load(Type::PTR, p, 0);
        self.b.addr(data, i, scale, 0)
    }
    fn statement(&mut self) {
        self.line += 40;
        self.b.span = Span { lo: self.line, hi: self.line + 20, ..Span::NONE };
        match self.r.below(20) {
            0..5 => {
                let (a, c) = (self.int(), self.int_or_constant());
                let op = self.r.pick(&[CkOp::SAdd, CkOp::SAdd, CkOp::SSub, CkOp::SMul]);
                let v = self.b.ins(Inst::Ck(op, a, c));
                self.ints.push(v);
            }
            5..8 => {
                let (a, c) = (self.int(), self.int_or_constant());
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Add, BinOp::Shl, BinOp::LShr]);
                let v = self.b.bin(op, a, c);
                self.ints.push(v);
            }
            8..11 => {
                let p = self.checked_element(8);
                let v = self.b.load(Type::I64, p, 0);
                self.ints.push(v);
            }
            11 => {
                let p = self.checked_element(8);
                let v = self.int();
                self.b.store(v, p, 0);
            }
            12 => {
                let p = self.pick(|g| &g.pointers);
                let at = 16 + 4 * self.r.below(6) as i32;
                let v = self.b.load(Type::I32, p, at);
                let w = self.b.cast(CastOp::Sext, Type::I64, v);
                self.words.push(v);
                self.ints.push(w);
            }
            13 => {
                let (p, a) = (self.pick(|g| &g.pointers), self.int());
                let v = self.b.cast(CastOp::Trunc, Type::I32, a);
                self.words.push(v);
                self.b.store(v, p, 20);
            }
            14 => {
                let (a, c) = (self.pick(|g| &g.floats), self.pick(|g| &g.floats));
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FMul, BinOp::FSub]);
                let v = self.b.bin(op, a, c);
                self.floats.push(v);
            }
            15 => {
                let p = self.checked_element(8);
                let v = self.b.load(Type::F64, p, 0);
                self.floats.push(v);
            }
            16 => {
                let (a, c, x) = (self.int(), self.int_or_constant(), self.int());
                let cond = self.b.cmp(Cc::Slt, a, c);
                let v = self.b.ins(Inst::Select(cond, x, a));
                self.ints.push(v);
            }
            17 | 18 if !self.callees.is_empty() => {
                let f = self.r.pick(self.callees);
                let args = [self.pick(|g| &g.pointers), self.int(), self.int_or_constant()];
                let v = self.b.call(Callee::Func(f), &[Type::I64], &args);
                self.ints.push(v[0]);
            }
            _ => {
                let (a, c) = (self.pick(|g| &g.words), self.pick(|g| &g.words));
                let v = self.b.bin(BinOp::Add, a, c);
                let w = self.b.cast(CastOp::Zext, Type::I64, v);
                self.words.push(v);
                self.ints.push(w);
            }
        }
    }
    fn scoped(&mut self, f: impl FnOnce(&mut Self)) {
        let sizes = (self.ints.len(), self.words.len(), self.floats.len());
        f(self);
        self.ints.truncate(sizes.0);
        self.words.truncate(sizes.1);
        self.floats.truncate(sizes.2);
    }
    fn body(&mut self, depth: usize) {
        for _ in 0..self.r.range(1, 3) {
            for _ in 0..self.r.range(2, 6) {
                self.statement();
            }
            if depth == 0 {
                continue;
            }
            if self.r.chance(35) { self.repeat(depth) } else { self.branch(depth) }
        }
    }
    fn branch(&mut self, depth: usize) {
        let (a, c) = (self.int(), self.int_or_constant());
        let cc = self.r.pick(&[Cc::Eq, Cc::Slt, Cc::Ult, Cc::Ne]);
        let cond = self.b.cmp(cc, a, c);
        let (then, els, join) = (self.b.block(), self.b.block(), self.b.block());
        self.b.br(cond, then, &[], els, &[]);
        for side in [then, els] {
            self.b.switch_to(side);
            self.scoped(|g| {
                g.body(depth - 1);
                let v = g.int();
                g.b.jump(join, &[v]);
            });
        }
        self.b.switch_to(join);
        let p = self.b.f.add_param(join, Type::I64);
        self.ints.push(p);
    }
    fn repeat(&mut self, depth: usize) {
        let (zero, one, start, end) = (self.b.i64(0), self.b.i64(1), self.int(), self.int());
        let (head, inner, after) = (self.b.block(), self.b.block(), self.b.block());
        self.b.jump(head, &[zero, start]);
        self.b.switch_to(head);
        let i = self.b.f.add_param(head, Type::I64);
        let sum = self.b.f.add_param(head, Type::I64);
        let more = self.b.cmp(Cc::Ult, i, end);
        self.b.br(more, inner, &[], after, &[]);
        self.b.switch_to(inner);
        self.scoped(|g| {
            g.ints.extend([sum, i]);
            g.body(depth - 1);
            let v = g.int();
            let next = g.b.bin(BinOp::Add, i, one);
            g.b.jump(head, &[next, v]);
        });
        self.b.switch_to(after);
        self.ints.push(sum);
    }
}

fn typical(functions: usize) -> Module {
    let mut m = Module::default();
    let sig = Sig { params: [Type::PTR, Type::I64, Type::I64].map(Param::new).into(), rets: vec![Type::I64], errs: None, conv: Conv::Dream };
    let mut r = Rng::new(1);
    let ids: Vec<FuncId> = (0..functions).map(|i| m.declare(format!("f{i}"), sig.clone(), FuncAttrs::default())).collect();
    for &id in &ids {
        let mut f = Function { sig: sig.clone(), ..Default::default() };
        let b = Builder::start(&mut f);
        let (p, x, y) = (b.param(0), b.param(1), b.param(2));
        let mut g = Gen { r: Rng::new(r.next()), b, ints: vec![x, y], words: vec![], floats: vec![], pointers: vec![p], callees: &ids, line: 0 };
        let w = g.b.load(Type::I32, p, 16);
        let v = g.b.load(Type::F64, p, 48);
        let q = g.b.load(Type::PTR, p, 56);
        g.words.push(w);
        g.floats.push(v);
        g.pointers.push(q);
        let depth = g.r.range(0, 3);
        g.body(depth);
        let (a, w) = (g.int(), g.pick(|g| &g.floats));
        let w = g.b.cast(CastOp::FpToSi, Type::I64, w);
        let v = g.b.bin(BinOp::Xor, a, w);
        g.b.ret(&[v]);
        m.define(id, f);
    }
    m
}

fn runs_anywhere(f: &Function) -> bool {
    !f.insts.iter().any(|n| matches!(n.op, Inst::Digest(..) | Inst::ShaRounds(..)))
}
fn measure(name: &str, modules: &[Module], limit: Duration) {
    let only = std::env::args().nth(2);
    for t in [Target::X64_LINUX, Target::A64_MACOS].into_iter().filter(|t| only.as_ref().is_none_or(|n| *n == t.name())) {
        measure_for(t, name, modules, limit);
    }
}
fn measure_for(target: Target, name: &str, modules: &[Module], limit: Duration) {
    let (mut insts, mut functions) = (0, 0);
    for f in modules.iter().flat_map(|m| m.bodies.iter().flatten()).filter(|f| runs_anywhere(f)) {
        functions += 1;
        insts += f.blocks.iter().map(|b| b.insts.len() + 1).sum::<usize>();
    }
    let mut best = Duration::MAX;
    let mut bytes;
    let start = Instant::now();
    loop {
        let t = Instant::now();
        bytes = 0;
        for m in modules {
            for (id, f) in m.bodies.iter_enumerated().filter_map(|(i, f)| Some((i, f.as_ref()?))).filter(|(_, f)| runs_anywhere(f)) {
                bytes += black_box(dream_fast::compile_for(target, m, id, f)).bytes.len();
            }
        }
        best = best.min(t.elapsed());
        if start.elapsed() >= limit {
            break;
        }
    }
    let s = best.as_secs_f64();
    println!(
        "{name}, {target}: {functions} functions, {insts} instructions, {bytes} bytes in {:.2} ms: {:.1} M instructions/s, {:.1} MB/s, {:.1} ns and {:.2} bytes per instruction",
        s * 1e3,
        insts as f64 / s / 1e6,
        bytes as f64 / s / 1e6,
        s * 1e9 / insts as f64,
        bytes as f64 / insts as f64
    );
}

fn main() {
    let m = typical(3000);
    verify::module(&m).unwrap();
    match std::env::args().nth(1).as_deref() {
        Some("print") => return print!("{m}"),
        Some("once") => return measure("typical", &[m], Duration::ZERO),
        _ => {}
    }
    let limit = Duration::from_millis(700);
    measure("typical", &[m], limit);
    let random = |c: Config| (0..1500).map(|s| generate(s, &c).module).collect::<Vec<_>>();
    measure("random scalar", &random(Config::default().scalar()), limit);
    measure("random vector", &random(Config::default()), limit);
}
