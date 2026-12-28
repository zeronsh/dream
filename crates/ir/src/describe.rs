use crate::compact::are_numbered;
use crate::{BlockData, Callee, FuncId, Function, GlobalId, Inst, Module, SigId, Sym, Term, Value};
use dream_base::{FxHashMap, Hash128, Span, StrongHasher};
use std::hash::{Hash, Hasher};

#[derive(Default)]
pub struct Words(pub StrongHasher);
impl Hasher for Words {
    fn write(&mut self, bytes: &[u8]) {
        self.0.bytes(bytes);
    }
    fn write_u8(&mut self, v: u8) {
        self.0.u64(v as u64);
    }
    fn write_u16(&mut self, v: u16) {
        self.0.u64(v as u64);
    }
    fn write_u32(&mut self, v: u32) {
        self.0.u64(v as u64);
    }
    fn write_u64(&mut self, v: u64) {
        self.0.u64(v);
    }
    fn write_usize(&mut self, v: usize) {
        self.0.u64(v as u64);
    }
    fn write_isize(&mut self, v: isize) {
        self.0.u64(v as u64);
    }
    fn finish(&self) -> u64 {
        self.0.finish().0
    }
}

pub struct Numbering<T> {
    pub items: Vec<T>,
    pub index: FxHashMap<T, u32>,
    last: Option<(T, u32)>,
}
impl<T> Default for Numbering<T> {
    fn default() -> Self {
        Numbering { items: vec![], index: FxHashMap::default(), last: None }
    }
}
impl<T: Copy + Eq + Hash> Numbering<T> {
    pub fn of(&mut self, item: T) -> (u32, bool) {
        if let Some((_, n)) = self.last.filter(|l| l.0 == item) {
            return (n, false);
        }
        let next = self.items.len() as u32;
        let n = *self.index.entry(item).or_insert(next);
        if n == next {
            self.items.push(item);
        }
        self.last = Some((item, n));
        (n, n == next)
    }
}

pub struct Describe {
    pub out: Words,
    pub spans: Numbering<Span>,
    pub symbols: Numbering<Sym>,
    pub sigs: Numbering<SigId>,
}

impl Default for Describe {
    fn default() -> Describe {
        Describe { out: Words::default(), spans: Numbering::default(), symbols: Numbering::default(), sigs: Numbering::default() }
    }
}

impl Describe {
    pub fn of(f: &Function) -> Describe {
        let mut d = Describe::default();
        d.body(f);
        d
    }
    fn span(&mut self, span: Span) {
        let (n, fresh) = self.spans.of(span);
        self.out.write_u64((n as u64) << 1 | (fresh && span.is_none()) as u64);
    }
    pub fn symbol(&mut self, sym: Sym) {
        let (n, _) = self.symbols.of(sym);
        self.out.write_u32(n);
    }
    fn callee(&mut self, callee: Callee) {
        match callee {
            Callee::Func(f) => self.symbol(Sym::Func(f)),
            Callee::Indirect(v, s) => {
                self.out.write_u32(v.0);
                let (n, _) = self.sigs.of(s);
                self.out.write_u32(n);
            }
        }
    }
    fn inst(&mut self, op: Inst) {
        const PLACEHOLDER: Callee = Callee::Indirect(Value(0), SigId(0));
        match op {
            Inst::GlobalAddr(g, offset) => {
                Inst::GlobalAddr(GlobalId(0), offset).hash(&mut self.out);
                self.symbol(Sym::Global(g));
            }
            Inst::FuncAddr(f) => {
                Inst::FuncAddr(FuncId(0)).hash(&mut self.out);
                self.symbol(Sym::Func(f));
            }
            Inst::Call(callee, args) => {
                Inst::Call(PLACEHOLDER, args).hash(&mut self.out);
                self.callee(callee);
            }
            op => op.hash(&mut self.out),
        }
    }
    fn term(&mut self, term: Term) {
        match term {
            Term::Invoke { callee, args, ok, err } => {
                self.out.write_u32(u32::MAX);
                (args, ok, err).hash(&mut self.out);
                self.callee(callee);
            }
            Term::TailCall(callee, args) => {
                self.out.write_u32(u32::MAX - 1);
                args.hash(&mut self.out);
                self.callee(callee);
            }
            term => term.hash(&mut self.out),
        }
    }
    fn body(&mut self, f: &Function) {
        let Function { sig: _, attrs: _, blocks, insts, spans, values, vals, cases, consts, slots, alias } = f;
        for n in [blocks.len(), insts.len(), values.len(), cases.raw.len(), consts.len(), slots.len()] {
            self.out.write_usize(n);
        }
        let is_numbered = are_numbered(f).is_some();
        self.out.write_u8(is_numbered as u8);
        for (node, span) in insts.iter().zip(spans.iter()) {
            self.inst(node.op);
            if !is_numbered {
                self.out.write_u32(node.first.0);
            }
            self.out.write_u32(node.count);
            self.span(*span);
        }
        for BlockData { params, insts, term, term_span, cold } in blocks.iter() {
            self.out.write_u64((params.len() as u64) << 33 | (insts.len() as u64) << 1 | *cold as u64);
            if !is_numbered {
                params.iter().for_each(|v| self.out.write_u32(v.0));
                insts.iter().for_each(|i| self.out.write_u32(i.0));
            }
            self.term(*term);
            self.span(*term_span);
        }
        values.iter().for_each(|v| self.out.write_u8(v.ty.0));
        vals.raw.iter().for_each(|v| self.out.write_u32(v.0));
        cases.raw.iter().for_each(|c| c.hash(&mut self.out));
        consts.iter().for_each(|c| self.out.write(c));
        slots.iter().for_each(|s| self.out.write_u64((s.size as u64) << 9 | (s.lent as u64) << 8 | s.align_log2 as u64));
        alias.iter().for_each(|a| a.hash(&mut self.out));
    }
    pub fn told(&mut self, m: &Module, mut tell: impl FnMut(Sym, &mut Words)) {
        for (k, sym) in self.symbols.items.iter().enumerate() {
            self.out.write_u32((k as u32) << 1 | matches!(sym, Sym::Func(_)) as u32);
            tell(*sym, &mut self.out);
        }
        self.sigs.items.iter().for_each(|s| m.sigs[*s].hash(&mut self.out));
    }
    pub fn finish(&self) -> Hash128 {
        self.out.0.finish()
    }
}

pub trait Names {
    fn span(&mut self, span: Span) -> Option<Span>;
    fn func(&mut self, f: FuncId) -> Option<FuncId>;
    fn global(&mut self, g: GlobalId) -> Option<GlobalId>;
    fn sig(&mut self, s: SigId) -> Option<SigId>;
    fn callee(&mut self, callee: &mut Callee) -> Option<()> {
        match callee {
            Callee::Func(f) => *f = self.func(*f)?,
            Callee::Indirect(_, s) => *s = self.sig(*s)?,
        }
        Some(())
    }
    fn rename(&mut self, f: &mut Function) -> Option<()> {
        for node in f.insts.iter_mut() {
            match &mut node.op {
                Inst::GlobalAddr(g, _) => *g = self.global(*g)?,
                Inst::FuncAddr(f) => *f = self.func(*f)?,
                Inst::Call(callee, _) => self.callee(callee)?,
                _ => {}
            }
        }
        for span in f.spans.iter_mut() {
            *span = self.span(*span)?;
        }
        for b in f.blocks.iter_mut() {
            b.term_span = self.span(b.term_span)?;
            if let Term::Invoke { callee, .. } | Term::TailCall(callee, _) = &mut b.term {
                self.callee(callee)?;
            }
        }
        Some(())
    }
}
