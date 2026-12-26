use crate::Compiler;
use crate::analyze::Kind;
use dream_ir::legalize::Source;
use dream_ir::*;
use crate::machine::*;
use crate::a64::A64;
use crate::rv64::Rv64;
use crate::x64::X64;
use dream_obj::{Arch, Code, Target};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Origin {
    Inst(InstId),
    Term(Block),
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Held {
    Const(i64),
    Reg(u8),
    Stack(i32),
    Lost,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Cause {
    Compared(Cc, [Held; 2]),
    Overflow(CkOp, [Held; 2], Held),
    Unknown,
}

#[derive(Clone, Copy, Debug)]
pub struct Trap {
    pub at: u32,
    pub code: TrapCode,
    pub cause: Cause,
    pub ty: Type,
}

#[derive(Default)]
pub struct Origins {
    pub places: Vec<(u32, Origin)>,
    pub traps: Vec<Trap>,
    next: Option<(Cause, Type)>,
    causes: Vec<(Cause, Type)>,
    raised: Vec<Option<Origin>>,
}

pub fn compile_with_origins(target: Target, m: &Module, id: FuncId, f: &Function, before_avx: bool) -> (Code, Origins) {
    match target.arch {
        Arch::X64 => compile::<X64>(m, id, f, target, before_avx),
        Arch::A64 => compile::<A64>(m, id, f, target, before_avx),
        Arch::Rv64 => compile::<Rv64>(m, id, f, target, before_avx),
        Arch::Wasm32 => unreachable!("a WebAssembly module is not written by this part of the compiler"),
    }
}

fn compile<M: Machine>(m: &Module, id: FuncId, f: &Function, target: Target, before_avx: bool) -> (Code, Origins)
where
    for<'a> Compiler<'a, M>: Backend<M>,
{
    if f.frame_never_fits() {
        return compile::<M>(m, id, &f.overflowing(), target, before_avx);
    }
    let splits = M::split(f, before_avx);
    let mut c = Compiler::<M>::new(m, id, splits.last().map_or(f, |s| &s.0));
    M::set_target(&mut c.own, &mut c.a, target, before_avx);
    c.before_avx = before_avx;
    c.tables = target.has_tables();
    c.origins = Some(Box::default());
    let code = c.run();
    let mut origins = *c.origins.take().unwrap();
    for (_, from) in splits.iter().rev() {
        for (_, origin) in &mut origins.places {
            let source = match *origin {
                Origin::Inst(i) => from.insts[i],
                Origin::Term(b) => from.terms[b],
            };
            *origin = match source {
                Source::Inst(i) => Origin::Inst(i),
                Source::Term(b) => Origin::Term(b),
            };
        }
    }
    (code, origins)
}

impl<M: Machine> Compiler<'_, M>
where
    Self: Backend<M>,
{
    #[inline]
    pub(crate) fn note_origin(&mut self, from: Origin) {
        if let Some(o) = &mut self.origins {
            o.places.push((self.a.pos(), from));
        }
    }
    fn held(&self, v: Value) -> Held {
        if let Some(c) = self.f.as_iconst(v) {
            return Held::Const(c);
        }
        let i = self.inf(v);
        match self.reg_of(v) {
            Some(r) => Held::Reg(r.n()),
            None if i.kind == Kind::Normal && i.slot != -1 && self.realign == 0 => Held::Stack(i.slot),
            None => Held::Lost,
        }
    }
    pub(crate) fn held_pair(&self, a: Value, b: Value) -> [Held; 2] {
        if self.origins.is_none() { [Held::Lost; 2] } else { [self.held(a), self.held(b)] }
    }
    pub(crate) fn note_cause(&mut self, cause: impl FnOnce() -> Cause, v: Value) {
        let ty = if self.origins.is_some() { self.inf(v).ty } else { return };
        self.origins.as_mut().unwrap().next = Some((cause(), ty));
    }
    pub(crate) fn note_condition(&mut self, c: Value) {
        if self.origins.is_none() {
            return;
        }
        if let Some(Inst::Cmp(cc, a, b)) = self.f.def_inst(c) {
            let held = self.held_pair(a, b);
            self.note_cause(|| Cause::Compared(cc, held), a);
        }
    }
    pub(crate) fn keep_cause(&mut self) {
        if let Some(o) = &mut self.origins {
            let cause = o.next.take().unwrap_or((Cause::Unknown, Type::I64));
            o.causes.resize(self.traps.len() - 1, (Cause::Unknown, Type::I64));
            o.causes.push(cause);
            o.raised.resize(self.traps.len() - 1, None);
            o.raised.push(o.places.last().map(|p| p.1));
        }
    }
    pub(crate) fn note_trap(&mut self, k: usize) {
        let at = self.a.pos();
        if let Some(o) = &mut self.origins {
            o.places.extend(o.raised.get(k).copied().flatten().map(|from| (at, from)));
        }
        if let Some(o) = &mut self.origins
            && let Some((cause, ty)) = o.causes.get(k)
        {
            o.traps.push(Trap { at, code: self.traps[k].1, cause: *cause, ty: *ty });
        }
    }
    pub(crate) fn settle_origins(&mut self, skip: u32) {
        if let Some(o) = &mut self.origins {
            o.places.iter_mut().for_each(|p| p.0 = self.a.settled(p.0, skip));
            o.traps.iter_mut().for_each(|t| t.at = self.a.settled(t.at, skip));
        }
    }
}
