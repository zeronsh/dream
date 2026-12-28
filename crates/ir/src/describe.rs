use crate::compact::are_numbered;
use crate::{BlockData, Callee, FuncAttrs, FuncDecl, FuncId, Function, Global, GlobalId, Inst, Laws, Module, SigId, Sym, Term, Value};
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
    pub fn reserve(&mut self, items: usize) {
        self.items.reserve(items);
        self.index.reserve(items);
    }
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
    fn span(&mut self, beside: u32, span: Span) {
        let (n, fresh) = self.spans.of(span);
        self.out.write_u64((beside as u64) << 32 | (n as u64) << 1 | (fresh && span.is_none()) as u64);
    }
    fn halves(&mut self, all: impl Iterator<Item = u32>) {
        let mut all = all;
        while let Some(low) = all.next() {
            self.out.write_u64((all.next().unwrap_or(0) as u64) << 32 | low as u64);
        }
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
        self.spans.reserve(insts.len() / 3);
        let is_numbered = are_numbered(f).is_some();
        self.out.write_u8(is_numbered as u8);
        for (node, span) in insts.iter().zip(spans.iter()) {
            self.inst(node.op);
            if !is_numbered {
                self.out.write_u32(node.first.0);
            }
            self.span(node.count, *span);
        }
        for BlockData { params, insts, term, term_span, cold } in blocks.iter() {
            self.out.write_u64((params.len() as u64) << 33 | (insts.len() as u64) << 1 | *cold as u64);
            if !is_numbered {
                self.halves(params.iter().map(|v| v.0));
                self.halves(insts.iter().map(|i| i.0));
            }
            self.term(*term);
            self.span(0, *term_span);
        }
        for eight in values.raw.chunks(8) {
            self.out.write_u64(eight.iter().fold(0, |w, v| w << 8 | v.ty.0 as u64));
        }
        self.out.write_usize(vals.raw.len());
        self.halves(vals.raw.iter().map(|v| v.0));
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

    pub fn of_all(m: &Module, is_asked_by_name: impl Fn(&str) -> bool) -> Describe {
        let Module { decls, bodies, globals, sigs, entry, narrow, homes, image } = m;
        let mut d = Describe::default();
        let mut laws = Numbering::default();
        for n in [decls.len(), bodies.len(), globals.len(), sigs.len()] {
            d.out.write_usize(n);
        }
        (entry, narrow, image.is_some()).hash(&mut d.out);
        homes.hash(&mut d.out);
        sigs.iter().for_each(|s| s.hash(&mut d.out));
        for (id, FuncDecl { name, sig, attrs, span: _, given }) in decls.iter_enumerated() {
            let is_made_here = bodies.get(id).is_some_and(Option::is_some);
            d.out.write_u8(is_made_here as u8);
            if !is_made_here || is_asked_by_name(name) {
                d.out.0.str(name);
            }
            sig.hash(&mut d.out);
            given.hash(&mut d.out);
            d.attributes(attrs, &mut laws);
        }
        for Global { name: _, data, zeroed, align_log2, writable, relocs } in globals.iter() {
            d.out.0.bytes(data);
            (zeroed, align_log2, writable, relocs).hash(&mut d.out);
        }
        for f in bodies.iter().flatten() {
            f.sig.hash(&mut d.out);
            d.attributes(&f.attrs, &mut laws);
            d.body(f);
        }
        for sym in std::mem::take(&mut d.symbols.items) {
            sym.hash(&mut d.out);
        }
        for sig in std::mem::take(&mut d.sigs.items) {
            d.out.write_u32(sig.0);
        }
        d
    }

    fn attributes(&mut self, a: &FuncAttrs, all: &mut Numbering<u32>) {
        let FuncAttrs { inline, insists, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near, is_told_apart, grows, align_log2, block, laws } = *a;
        let flags = [insists, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near, is_told_apart].into_iter().fold(0, |all, x| all << 1 | x as u64);
        self.out.write_u64(flags << 16 | (align_log2 as u64) << 8 | inline as u64);
        self.out.write_u32(grows);
        block.hash(&mut self.out);
        let Laws { hold, defined_alike, identity, name, undoes } = laws;
        (hold, defined_alike, identity).hash(&mut self.out);
        for of in [name, undoes] {
            let n = if of == 0 { 0 } else { all.of(of).0 + 1 };
            self.out.write_u32(n);
        }
    }
}

pub struct AsTheyAre;
impl Names for AsTheyAre {
    #[inline]
    fn span(&mut self, span: Span) -> Option<Span> {
        Some(span)
    }
    #[inline]
    fn func(&mut self, f: FuncId) -> Option<FuncId> {
        Some(f)
    }
    #[inline]
    fn global(&mut self, g: GlobalId) -> Option<GlobalId> {
        Some(g)
    }
    #[inline]
    fn sig(&mut self, s: SigId) -> Option<SigId> {
        Some(s)
    }
    #[inline]
    fn inst(&mut self, _: &mut Inst) -> Option<()> {
        Some(())
    }
    #[inline]
    fn term(&mut self, _: &mut Term) -> Option<()> {
        Some(())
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
    fn inst(&mut self, op: &mut Inst) -> Option<()> {
        match op {
            Inst::GlobalAddr(g, _) => *g = self.global(*g)?,
            Inst::FuncAddr(f) => *f = self.func(*f)?,
            Inst::Call(callee, _) => self.callee(callee)?,
            _ => {}
        }
        Some(())
    }
    fn term(&mut self, term: &mut Term) -> Option<()> {
        match term {
            Term::Invoke { callee, .. } | Term::TailCall(callee, _) => self.callee(callee),
            _ => Some(()),
        }
    }
    fn rename(&mut self, f: &mut Function) -> Option<()> {
        for node in f.insts.iter_mut() {
            self.inst(&mut node.op)?;
        }
        for span in f.spans.iter_mut() {
            *span = self.span(*span)?;
        }
        for b in f.blocks.iter_mut() {
            b.term_span = self.span(b.term_span)?;
            self.term(&mut b.term)?;
        }
        Some(())
    }
}
