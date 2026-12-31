use crate::cx::*;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_asm::{Arch, File, Operand, Reg, Template, Touches};
use dream_base::{Diag, Span, Symbol};
use dream_ir::*;
use dream_obj::Arch as Machine;
use dream_thir::*;

pub(crate) const REFUSED: &str = "E0908";

fn which_to_call(arch: Arch) -> String {
    let asks = match arch {
        Arch::X64 => "on_x64",
        Arch::A64 => "on_arm",
        Arch::Rv64 => "on_riscv",
    };
    format!("decide with `if {asks}()` which of two functions is called")
}

impl Cx<'_> {
    fn error_where_reached(&self, d: Diag) {
        let looks_at_all = self.opts.without_program || !self.p.mains.is_empty();
        if looks_at_all && !self.is_child { crate::told::tell(d) } else { self.error_once(d) }
    }
    pub fn runs(&self, arch: Arch) -> bool {
        matches!((self.opts.target.arch, arch), (Machine::X64, Arch::X64) | (Machine::A64, Arch::A64) | (Machine::Rv64, Arch::Rv64))
    }
    pub fn of_another_processor(&self, d: DefId) -> Option<Arch> {
        self.face(d).machine.filter(|a| !self.runs(*a))
    }
}

fn files(set: u64, vectors_at: u32, masks_at: u32) -> Vec<Reg> {
    let of = |n: u32| match n {
        n if n >= masks_at => Reg { file: File::Mask, n: (n - masks_at) as u8 },
        n if n >= vectors_at => Reg::vector((n - vectors_at) as u8),
        n => Reg::general(n as u8),
    };
    (0..64).filter(|n| set >> n & 1 != 0).map(of).collect()
}

pub fn preserved(arch: Arch) -> Vec<Reg> {
    match arch {
        Arch::X64 => files(dream_x64::abi::PRESERVED.bits(), 16, 48),
        Arch::A64 => files(dream_a64::abi::PRESERVED.0, 32, 64),
        Arch::Rv64 => files(dream_rv64::abi::PRESERVED.0, 32, 64),
    }
}

fn stores_the_preserved(arch: Arch) -> Template {
    let into = Reg::general(if arch == Arch::Rv64 { 10 } else { 0 });
    let lost = match arch {
        Arch::X64 => files(dream_x64::abi::CALLER_SAVED.bits(), 16, 48),
        Arch::A64 => files(dream_a64::abi::CALLER_SAVED.0 | dream_a64::abi::CALLEE_SAVED_LOW_HALVES.0, 32, 64),
        Arch::Rv64 => files(dream_rv64::abi::CALLER_SAVED.0, 32, 64).into_iter().chain((0..32).map(|n| Reg { file: File::Mask, n })).collect(),
    };
    let mut t = Template {
        arch,
        touches: Touches::Everything,
        stack: 0,
        operands: vec![Operand { name: "into".into(), file: File::General, bytes: 8, reg: Some(into), input: true, output: None }],
        changes: lost.into_iter().filter(|r| *r != into).collect(),
        consts: vec![],
        text: String::new(),
    };
    let line = |(k, r): (usize, &Reg)| {
        let (name, at) = (t.shown(*r), 8 * k);
        match (arch, r.file) {
            (Arch::X64, _) => format!("mov [into + {at}], {name}"),
            (Arch::A64, File::Vector) => format!("str d{}, [into, {at}]", r.n),
            (Arch::A64, _) => format!("str {name}, [into, {at}]"),
            (Arch::Rv64, File::Vector) => format!("fsd {name}, {at}(into)"),
            (Arch::Rv64, _) => format!("sd {name}, {at}(into)"),
        }
    };
    let text = preserved(arch).iter().enumerate().map(line).collect::<Vec<_>>().join("\n");
    t.text = text;
    t
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn refuse_where_reached(&mut self, d: Diag) {
        self.errors += 1;
        self.cx.error_where_reached(d);
        self.b.trap(TrapCode::Unreachable);
    }
    pub fn is_of_another_processor(&mut self, def: DefId, does: &str) -> bool {
        let Some(arch) = self.cx.of_another_processor(def) else { return false };
        let called = &self.cx.p.defs[def];
        let what = format!("this {does} `{}`, assembly of {}, and the program is made for another processor", called.name, arch.name());
        self.refuse_where_reached(Diag::error(REFUSED, self.b.span, what).label(called.span, "the assembly").note(which_to_call(arch)));
        true
    }
    pub fn preserved_registers(&mut self, l: Lay) -> Place {
        if self.b.dead() {
            return self.dead_place(l);
        }
        let arch = match self.cx.opts.target.arch {
            Machine::X64 => Arch::X64,
            Machine::A64 => Arch::A64,
            Machine::Rv64 => Arch::Rv64,
            Machine::Wasm32 => {
                let why = "`preserved_registers` finds nothing in a program for WebAssembly: what its functions hold no other function can read";
                self.refuse_where_reached(Diag::error("E0907", self.b.span, why).note("keep a list of the objects that are in use, or search only while no function holds one"));
                return self.dead_place(l);
            }
        };
        let t = stores_the_preserved(arch);
        assert!(8 * preserved(arch).len() as u64 <= l.size, "the array of `preserved_registers` is too short");
        self.b.f.attrs.inline = Inline::Never;
        let d = self.temp(l);
        let to = self.pointer(d);
        let (zero, bytes) = (self.b.iconst(Type::I8, 0), self.b.i64(l.size as i64));
        self.b.emit(dream_ir::Inst::MemSet(to, zero, bytes, l.align.trailing_zeros() as u8));
        let sig = Sig { params: vec![dream_ir::Param::new(Type::PTR)], rets: [].into(), errs: None, conv: Conv::Dream };
        let name = Symbol::intern(&t.settled().name());
        let callee = dream_ir::Callee::Func(self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, crate::c::kept(sig)), args: &[] }).0);
        self.b.call(callee, &[to], &[]);
        Place::Mem(d)
    }
    fn refuse_machine(&mut self, span: Span, message: String, note: Option<&str>) {
        self.refuse_foreign(REFUSED, span, message, note);
    }
    pub fn refuse_foreign(&mut self, code: &'static str, span: Span, message: String, note: Option<&str>) {
        self.errors += 1;
        let d = Diag::error(code, span, message);
        self.cx.diags.lock().unwrap().push(if let Some(n) = note { d.note(n) } else { d });
        self.b.trap(TrapCode::Unreachable);
    }
    fn kind_of_operand(&self, l: Lay) -> Option<(Type, File, u8)> {
        let most = match self.cx.opts.target.arch {
            Machine::A64 => 16,
            Machine::Rv64 => 0,
            _ => 32,
        };
        if !l.ssa || l.n() != 1 {
            return None;
        }
        Some(match l.comps[0].ty {
            Type::B1 => (Type::I8, File::General, 1),
            t if t.is_ptr() => (t, File::General, 8),
            t if t.is_vector() => (t, File::Vector, u8::try_from(t.bytes()).ok().filter(|b| *b <= most && t.scalar() != Type::B1)?),
            t if t.is_gpr() => (t, File::General, u8::try_from(t.bytes()).ok().filter(|b| *b <= 8)?),
            t => (t, File::Vector, t.bytes() as u8),
        })
    }
    pub fn call_machine(&mut self, args: &[ExprId], l: Lay, dst: Option<Addr>) -> Place {
        let ExprKind::Str(text) = self.kind(args[0]) else {
            self.unsupported("assembly that is not written out");
            return self.dead_place(l);
        };
        let span = self.body().exprs[args[0]].span;
        let Some(mut t) = Template::read(text.as_str()) else {
            self.unsupported("assembly without a signature");
            return self.dead_place(l);
        };
        let mut given = vec![];
        self.given(args[1], &mut given);
        let mut consts = vec![];
        self.given(args[2], &mut consts);
        if self.b.dead() {
            return self.dead_place(l);
        }
        if !self.cx.runs(t.arch) {
            let what = format!("this is assembly of {}, and the program is made for another processor", t.arch.name());
            self.refuse_where_reached(Diag::error(REFUSED, self.b.span, what).note(which_to_call(t.arch)));
            return self.dead_place(l);
        }
        for ((name, n), (p, l)) in t.consts.iter_mut().zip(consts) {
            let v = self.read(p, l)[0];
            let Some(v) = self.b.f.as_iconst(v) else {
                self.refuse_machine(span, format!("`{name}` is not known while the program is compiled"), None);
                return self.dead_place(l);
            };
            *n = v;
        }
        let mut params = vec![];
        let mut values = vec![];
        let inputs: Vec<usize> = t.inputs().collect();
        for (&k, (p, l)) in inputs.iter().zip(given) {
            let Some((ty, file, bytes)) = self.kind_of_operand(l) else {
                let message = format!("`{}` is not one number, pointer or vector of a size that fits a register: it is `{}`", t.operands[k].name, self.cx.p.ty_str(l.ty));
                self.refuse_machine(span, message, Some("pass its address, as in `a: &T`, `mut a: T` or `a: ptr<T>`"));
                return self.dead_place(l);
            };
            (t.operands[k].file, t.operands[k].bytes) = (file, bytes);
            let v = self.read(p, l)[0];
            let v = if self.b.ty(v) == Type::B1 { self.b.cast(CastOp::Zext, Type::I8, v) } else { v };
            values.push(v);
            params.push(ty);
        }
        let outputs: Vec<usize> = t.outputs().collect();
        let parts: Vec<Lay> = match &l.kind {
            Kind::Struct(_) if l.zero() && outputs.iter().all(|k| t.operands[*k].input) => vec![],
            Kind::Struct(_) if l.zero() => vec![l],
            _ if !matches!(l.ty.kind(), TyKind::Tuple(_)) => vec![l],
            Kind::Struct(fields) => fields.iter().map(|f| f.lay).collect(),
            _ => vec![],
        };
        if t.touches == Touches::Nothing {
            for part in &parts {
                if !matches!(part.ty.kind(), TyKind::Bool | TyKind::Int(_) | TyKind::Float(_) | TyKind::Ptr(_) | TyKind::Simd(..)) {
                    let message = format!("`pure` assembly returns numbers, truth values, vectors of numbers and raw pointers: not every bit pattern is a `{}`", self.cx.p.ty_str(part.ty));
                    self.refuse_machine(span, message, Some("return a number and make the value from it"));
                    return self.dead_place(l);
                }
            }
        }
        let mut rets = vec![];
        for (&k, part) in outputs.iter().zip(&parts) {
            let Some((ty, file, bytes)) = self.kind_of_operand(part) else {
                let message = format!("`{}` is not one number, pointer or vector of a size that fits a register: it is `{}`", t.operands[k].name, self.cx.p.ty_str(part.ty));
                self.refuse_machine(span, message, None);
                return self.dead_place(l);
            };
            let o = &mut t.operands[k];
            if o.input && (o.file, o.bytes) != (file, bytes) {
                let message = format!("`{}` comes and leaves with different types", o.name);
                self.refuse_machine(span, message, None);
                return self.dead_place(l);
            }
            (o.file, o.bytes) = (file, bytes);
            rets.push(if ty == Type::I32 && self.cx.opts.target.arch == Machine::Rv64 { Type::I64 } else { ty });
        }
        for &k in outputs.iter().skip(parts.len()) {
            rets.push(params[inputs.iter().position(|i| *i == k).unwrap()]);
        }
        if let Err(e) = t.check() {
            let at = if e.at == u32::MAX { span } else { Span::new(span.lo + e.at, span.lo + e.at + 1) };
            self.refuse_machine(at, e.message, None);
            return self.dead_place(l);
        }
        if let Some((name, at)) = t.is_after_v2().filter(|_| self.cx.opts.before_avx) {
            let at = if at == u32::MAX { span } else { Span::new(span.lo + at, span.lo + at + 1) };
            let d = Diag::error(REFUSED, at, format!("`{name}` needs a processor with AVX2, and the program is made for x86-64-v2, which has none"));
            self.refuse_where_reached(d.note("write it with instructions up to SSE4.2 and call that where `before_avx()` says so, or build with `--cpu=x86-64-v3`"));
            return self.dead_place(l);
        }
        let sig = Sig { params: params.into_iter().map(dream_ir::Param::new).collect(), rets: rets.clone().into(), errs: None, conv: Conv::Dream };
        let name = Symbol::intern(&t.settled().name());
        let callee = dream_ir::Callee::Func(self.cx.inst(InstKey { def: DefId::NONE, part: Part::Import(name, crate::c::kept(sig)), args: &[] }).0);
        let r = self.b.call(callee, &values, &rets);
        let r: Vec<Value> = r
            .iter()
            .zip(&parts)
            .map(|(v, l)| {
                let is_word = l.comps[0].ty == Type::I32 && self.b.ty(*v) == Type::I64;
                if is_word { self.b.cast(CastOp::Trunc, Type::I32, *v) } else { self.narrowed(l, *v) }
            })
            .collect();
        if r.is_empty() {
            return Self::unit();
        }
        if l.ssa {
            return Place::Val(Vals::of(&r));
        }
        let at = dst.unwrap_or_else(|| self.temp(l));
        for (k, v) in r.iter().enumerate() {
            let (p, part) = self.field(Place::Mem(at), l, k as u32);
            let Place::Mem(p) = p else { unreachable!() };
            self.put(p, Place::Val(Vals::of(&[*v])), part);
        }
        Place::Mem(at)
    }
}
