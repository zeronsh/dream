use crate::cx::*;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_asm::{Arch, File, Template, Touches};
use dream_base::{Diag, Span, Symbol};
use dream_ir::*;
use dream_obj::Arch as Machine;
use dream_thir::*;

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn refuse_machine(&mut self, span: Span, message: String, note: Option<&str>) {
        self.refuse_foreign("E0908", span, message, note);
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
        let own = match self.cx.opts.target.arch {
            Machine::X64 => Some(Arch::X64),
            Machine::A64 => Some(Arch::A64),
            Machine::Rv64 => Some(Arch::Rv64),
            Machine::Wasm32 => None,
        };
        if own != Some(t.arch) {
            self.refuse_machine(self.b.span, format!("this is assembly of {}, and the program is made for another processor", t.arch.name()), Some("decide with `if on_arm()` which of two functions is called"));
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
            self.refuse_machine(at, format!("`{name}` needs a processor with AVX2, and the program is made for x86-64-v2, which has none"), Some("write it with instructions up to SSE4.2 and call that where `before_avx()` says so, or build with `--cpu=x86-64-v3`"));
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
