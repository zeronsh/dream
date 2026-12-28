use crate::blocks::Shared;
use crate::pipeline::{Prepared, complete};
use crate::pm::{ModCx, Read};
use crate::summary::Summaries;
use crate::Opts;
use dream_base::{FxHashMap, Hash128, Span, StrongHasher};
use dream_ir::compact::{pack_as, unpack};
use dream_ir::describe::{Describe, Names, Words};
use dream_ir::*;
use std::hash::{Hash, Hasher};
use std::sync::OnceLock;

pub trait Bodies: Sync {
    fn get(&self, key: Hash128) -> Option<&[u8]>;
    fn put(&self, key: Hash128, body: &[u8]);
}

#[derive(Clone, Default)]
pub struct Table {
    pub spans: Vec<Span>,
    pub symbols: Vec<Sym>,
    pub sigs: Vec<SigId>,
}

pub struct Numbered {
    spans: FxHashMap<Span, u32>,
    symbols: FxHashMap<Sym, u32>,
    sigs: FxHashMap<SigId, u32>,
    last: (Span, Option<u32>),
}
impl Numbered {
    pub fn add(&mut self, before: &Table, t: &Table) {
        add_places(&mut self.spans, before.spans.len(), &t.spans);
        add_places(&mut self.symbols, before.symbols.len(), &t.symbols);
        add_places(&mut self.sigs, before.sigs.len(), &t.sigs);
        self.last = (Span::NONE, self.spans.get(&Span::NONE).copied());
    }
    pub fn likeness(&self, t: &Table, with_spans: bool) -> Hash128 {
        let spans: Vec<u32> = if with_spans { t.spans.iter().map(|s| self.spans[s]).collect() } else { vec![] };
        let symbols: Vec<u32> = t.symbols.iter().map(|s| self.symbols[s]).collect();
        let sigs: Vec<u32> = t.sigs.iter().map(|s| self.sigs[s]).collect();
        hash_of(&(symbols, sigs, spans))
    }
    pub fn place(&self, sym: Sym) -> Option<u32> {
        self.symbols.get(&sym).copied()
    }
}
impl Names for Numbered {
    fn span(&mut self, span: Span) -> Option<Span> {
        if self.last.0 != span {
            self.last = (span, self.spans.get(&span).copied());
        }
        self.last.1.map(|n| Span::new(n, n))
    }
    fn func(&mut self, f: FuncId) -> Option<FuncId> {
        self.symbols.get(&Sym::Func(f)).map(|n| FuncId(*n))
    }
    fn global(&mut self, g: GlobalId) -> Option<GlobalId> {
        self.symbols.get(&Sym::Global(g)).map(|n| GlobalId(*n))
    }
    fn sig(&mut self, s: SigId) -> Option<SigId> {
        self.sigs.get(&s).map(|n| SigId(*n))
    }
}

struct Named<'a>(&'a Table);
impl Names for Named<'_> {
    fn span(&mut self, span: Span) -> Option<Span> {
        self.0.spans.get(span.lo as usize).copied()
    }
    fn func(&mut self, f: FuncId) -> Option<FuncId> {
        match self.0.symbols.get(f.0 as usize)? {
            Sym::Func(f) => Some(*f),
            Sym::Global(_) => None,
        }
    }
    fn global(&mut self, g: GlobalId) -> Option<GlobalId> {
        match self.0.symbols.get(g.0 as usize)? {
            Sym::Global(g) => Some(*g),
            Sym::Func(_) => None,
        }
    }
    fn sig(&mut self, s: SigId) -> Option<SigId> {
        self.0.sigs.get(s.0 as usize).copied()
    }
}

fn add_places<T: Copy + Eq + Hash>(places: &mut FxHashMap<T, u32>, from: usize, all: &[T]) {
    all.iter().enumerate().for_each(|(k, x)| _ = places.entry(*x).or_insert((from + k) as u32));
}

impl Numbered {
    pub fn packed(&mut self, like: &Function, made: &Function) -> Option<Box<[u8]>> {
        if made.sig != like.sig || made.attrs != like.attrs {
            return None;
        }
        pack_as(made, &Sig::default(), &FuncAttrs::default(), self)
    }
}

impl Table {
    pub fn numbered(&self, with_spans: bool) -> Numbered {
        let mut places = Numbered { spans: FxHashMap::default(), symbols: FxHashMap::default(), sigs: FxHashMap::default(), last: (Span::NONE, None) };
        add_places(&mut places.symbols, 0, &self.symbols);
        add_places(&mut places.sigs, 0, &self.sigs);
        if with_spans {
            add_places(&mut places.spans, 0, &self.spans);
        }
        places.last.1 = places.spans.get(&Span::NONE).copied();
        places
    }

    pub fn unpacked(&self, like: &Function, packed: &[u8]) -> Option<Function> {
        let mut made = unpack(packed);
        Named(self).rename(&mut made)?;
        (made.sig, made.attrs) = (like.sig.clone(), like.attrs);
        Some(made)
    }
}

fn attributes(a: &FuncAttrs, out: &mut Words) {
    let FuncAttrs { inline, insists, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near, is_told_apart, grows, align_log2, block, laws: _ } = *a;
    let flags = [insists, pure_, cold, task_entry, own_stack, newer, scalar, small, export, narrow, near, is_told_apart].into_iter().fold(0, |all, x| all << 1 | x as u64);
    out.write_u64(flags << 16 | (align_log2 as u64) << 8 | inline as u64);
    out.write_u32(grows);
    block.hash(out);
}

pub fn hash_of(x: &impl Hash) -> Hash128 {
    let mut out = Words::default();
    x.hash(&mut out);
    out.0.finish()
}

pub fn cells<T>(n: usize) -> Vec<OnceLock<T>> {
    (0..n).map(|_| OnceLock::new()).collect()
}

pub struct Facts<'a> {
    pub m: &'a Module,
    way: Hash128,
    functions: Vec<OnceLock<Hash128>>,
    globals: Vec<OnceLock<Hash128>>,
}

impl<'a> Facts<'a> {
    pub fn new(m: &'a Module, opts: &Opts, stage: Stage) -> Facts<'a> {
        let mut way = StrongHasher::default();
        way.u64(stage as u64).str(&opts.cpu.name).u64((opts.cpu.arch as u64) << 3 | (opts.small as u64) << 2 | (opts.traps_return as u64) << 1 | m.narrow as u64);
        Facts { m, way: way.finish(), functions: cells(m.decls.len()), globals: cells(m.globals.len()) }
    }

    fn global(&self, g: GlobalId) -> Hash128 {
        *self.globals[g.0 as usize].get_or_init(|| {
            let (g, mut out) = (&self.m.globals[g], StrongHasher::default());
            out.u64((g.align_log2 as u64) << 1 | g.writable as u64).u64(g.zeroed).bytes(&g.data);
            out.finish()
        })
    }

    pub fn describe(&self, id: FuncId, f: &Function, also: impl Iterator<Item = FuncId>, tell: impl Fn(FuncId, &mut Words)) -> (Hash128, Table, Numbered) {
        let mut d = Describe::of(f);
        also.for_each(|g| d.symbol(Sym::Func(g)));
        let mut next = 0;
        while let Some(sym) = d.symbols.items.get(next).copied() {
            next += 1;
            let Sym::Global(g) = sym else { continue };
            let global = &self.m.globals[g];
            if !global.writable {
                d.out.write_usize(global.relocs.len());
                for (at, to, more) in &global.relocs {
                    d.out.write_u32(*at);
                    d.out.write_u64(*more as u64);
                    d.symbol(*to);
                }
            }
        }
        d.out.0.hash(self.way);
        f.sig.hash(&mut d.out);
        attributes(&f.attrs, &mut d.out);
        d.told(self.m, |sym, out| match sym {
            Sym::Func(g) => {
                out.write_u8((g == id) as u8);
                out.0.hash(*self.functions[g.0 as usize].get_or_init(|| {
                    let (d, mut out) = (&self.m.decls[g], Words::default());
                    out.0.str(&d.name);
                    d.sig.hash(&mut out);
                    attributes(&d.attrs, &mut out);
                    tell(g, &mut out);
                    out.0.finish()
                }));
            }
            Sym::Global(g) => _ = out.0.hash(self.global(g)),
        });
        let key = d.finish();
        let none = d.spans.index.get(&Span::NONE).copied();
        let places = Numbered { spans: d.spans.index, symbols: d.symbols.index, sigs: d.sigs.index, last: (Span::NONE, none) };
        (key, Table { spans: d.spans.items, symbols: d.symbols.items, sigs: d.sigs.items }, places)
    }
}

#[derive(Clone, Copy)]
pub enum Stage {
    Middle = 1,
    Last = 2,
}

pub fn bodies_of<'a>(opts: &Opts<'a>) -> Option<&'a dyn Bodies> {
    opts.bodies.filter(|_| opts.are_plain() && !opts.check_laws)
}

pub struct Stored<'a> {
    bodies: &'a dyn Bodies,
    summaries: &'a Summaries,
    shared: Shared,
    facts: Facts<'a>,
}

impl<'a> Stored<'a> {
    pub fn new(m: &'a Module, opts: &Opts<'a>, summaries: &'a Summaries, shared: Shared) -> Option<Stored<'a>> {
        Some(Stored { bodies: bodies_of(opts)?, summaries, shared, facts: Facts::new(m, opts, Stage::Last) })
    }

    fn describe(&self, id: FuncId, f: &Function, prepared: Prepared) -> (Hash128, Table, Numbered) {
        let (all, table, places) = self.facts.describe(id, f, self.shared.functions(), |g, out| self.summaries.get(g).hash(out));
        (hash_of(&(all.0, all.1, prepared as u8)), table, places)
    }

    pub fn complete(&self, cx: &ModCx, id: FuncId, f: Function, prepared: Prepared) -> Function {
        let (key, table, mut places) = self.describe(id, &f, prepared);
        if let Some(found) = self.bodies.get(key).and_then(|packed| table.unpacked(&f, packed)) {
            for sym in &table.symbols {
                cx.read(match sym {
                    Sym::Func(g) => Read::Summary(*g),
                    Sym::Global(g) => Read::Global(*g),
                });
            }
            if cx.opts.verify {
                let anew = complete(cx, id, f, prepared);
                assert!(anew == found, "{}", differs(cx.m, id, &found, &anew));
            }
            return found;
        }
        let like = Function { sig: f.sig.clone(), attrs: f.attrs, ..Function::default() };
        let made = complete(cx, id, f, prepared);
        if let Some(packed) = places.packed(&like, &made) {
            self.bodies.put(key, &packed);
        }
        made
    }
}

pub fn differs(m: &Module, id: FuncId, found: &Function, anew: &Function) -> String {
    format!("the kept body of @{} is another one than the one made anew\n{}\n{}", m.decls[id].name, print::function(Some(m), "kept", found), print::function(Some(m), "anew", anew))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::summary::Summary;
    use dream_ir::parse::parse_module;

    const SOURCE: &str = "
sig 0 (i64) -> i64
global $table align 8 x0000000000000000 reloc 0 @callee+0
global $msg align 1 x6869
func @callee(v0: i64) -> i64 {
b0:
  ret v0
}
func @other(v0: i64) -> i64 {
b0:
  ret v0
}
func @main(v0: i64) -> i64 {
b0:
  v1 = global $msg+1
  v2 = load.i8 v1 + 0 align 1
  v3 = call @callee(v0)
  v4 = global $table+0
  v5 = load.i64 v4 + 0 align 8
  v6 = call v5:sig0(v3)
  v7 = cmp.eq v3, v6
  check.bounds v7
  ret v3
}
entry @main
";

    struct Nothing;
    impl Bodies for Nothing {
        fn get(&self, _: Hash128) -> Option<&[u8]> {
            None
        }
        fn put(&self, _: Hash128, _: &[u8]) {}
    }

    fn asked(m: &Module, opts: &Opts, prepared: Prepared, tells: impl Fn(&Summaries)) -> Hash128 {
        let summaries = Summaries::of_declared(m);
        tells(&summaries);
        let opts = Opts { bodies: Some(&Nothing), print_after: None, print_func: None, skip: vec![], ..*opts };
        let main = m.find("main").unwrap();
        Stored::new(m, &opts, &summaries, Shared::find(m, m.decls.ids())).unwrap().describe(main, m.bodies[main].as_ref().unwrap(), prepared).0
    }
    fn plain(m: &Module) -> Hash128 {
        asked(m, &Opts::default(), Prepared::Not, |_| {})
    }

    #[test]
    fn a_body_is_packed_with_new_names_as_if_it_were_renamed_first() {
        let m = parse_module(&SOURCE.replacen("func @main", "func @fails(v0: i64) {\nb0:\n  v1 = funcaddr @other\n  ret\n}\nfunc @main", 1)).unwrap();
        let summaries = Summaries::of_declared(&m);
        let opts = Opts { bodies: Some(&Nothing), print_after: None, print_func: None, skip: vec![], ..Opts::default() };
        let stored = Stored::new(&m, &opts, &summaries, Shared::find(&m, m.decls.ids())).unwrap();
        for (id, f) in m.bodies.iter_enumerated().filter_map(|(id, f)| Some((id, f.as_ref()?))) {
            let (_, table, mut places) = stored.describe(id, f, Prepared::Not);
            let mut renamed = Function { sig: Sig::default(), attrs: FuncAttrs::default(), ..f.clone() };
            table.numbered(true).rename(&mut renamed).unwrap();
            let packed = places.packed(f, f).unwrap();
            assert!(packed == dream_ir::compact::pack(&renamed), "{}", m.decls[id].name);
            assert!(table.unpacked(f, &packed).unwrap() == *f, "{}", m.decls[id].name);
        }
    }

    #[test]
    fn a_question_holds_all_that_the_last_passes_read_and_no_numbers() {
        let m = parse_module(SOURCE).unwrap();
        let same = plain(&m);
        let numbered_anew = SOURCE.replacen("global", "global $first align 8 x00\nfunc @first() {\nb0:\n ret\n}\nglobal", 1);
        assert_eq!(plain(&parse_module(&numbered_anew).unwrap()), same);
        assert_eq!(plain(&parse_module(&SOURCE.replace("$msg", "$data7")).unwrap()), same);
        for (from, to) in [("$msg+1", "$msg+0"), ("x6869", "x686a"), ("$msg align 1 ", "$msg align 1 writable "), ("$msg align 1", "$msg align 2"), ("x6869", "x6869 zero 8"), ("callee", "kallee"), ("reloc 0 @callee", "reloc 0 @other"), ("reloc 0 @callee", "reloc 0 @main"), ("reloc 0 @callee+0", "reloc 0 @callee+8"), ("check.bounds", "check.panic"), ("cmp.eq", "cmp.ne"), ("ret v3\n", "ret v0\n"), ("func @callee(v0: i64)", "func @callee(v0: i64 ctx)"), ("func @main(v0: i64)", "func @main(v0: i64 ctx)"), ("sig 0 (i64)", "sig 0 (i64 ctx)")] {
            let changed = SOURCE.replace(from, to);
            assert!(changed != SOURCE, "{from}");
            assert_ne!(plain(&parse_module(&changed).unwrap()), same, "{from} -> {to}");
        }
        let changed = |change: &dyn Fn(&mut Module)| {
            let mut m = m.clone();
            change(&mut m);
            plain(&m)
        };
        let (main, callee) = (m.find("main").unwrap(), m.find("callee").unwrap());
        let attributes: [fn(&mut FuncAttrs); 13] = [
            |a| a.inline = Inline::Never,
            |a| a.pure_ = true,
            |a| a.cold = true,
            |a| a.task_entry = true,
            |a| a.own_stack = true,
            |a| a.newer = true,
            |a| a.scalar = true,
            |a| a.small = true,
            |a| a.export = true,
            |a| a.narrow = true,
            |a| a.grows = 7,
            |a| a.align_log2 = 6,
            |a| a.block = Some(BlockOp::Copy),
        ];
        for (k, a) in attributes.into_iter().enumerate() {
            assert_ne!(changed(&|m| a(&mut m.decls[callee].attrs)), same, "{k}");
            assert_ne!(changed(&|m| a(&mut m.bodies[main].as_mut().unwrap().attrs)), same, "{k}");
        }
        assert_ne!(changed(&|m| m.narrow = true), same);
        let other = m.find("other").unwrap();
        assert_ne!(changed(&|m| m.decls[other].attrs.block = Some(BlockOp::Copy)), same);
        assert_eq!(changed(&|m| m.decls[other].attrs.cold = true), same);
        let of_main: [fn(&mut Function); 4] = [
            |f| _ = f.slots.push(SlotData { size: 8, align_log2: 3, lent: false }),
            |f| f.blocks[Block(0)].cold = true,
            |f| f.spans[InstId(2)] = Span::new(3, 9),
            |f| _ = f.consts.push(vec![1u8; 16].into()),
        ];
        for (k, a) in of_main.into_iter().enumerate() {
            assert_ne!(changed(&|m| a(m.bodies[main].as_mut().unwrap())), same, "{k}");
        }
        let lent = |lent: bool| changed(&move |m| _ = m.bodies[main].as_mut().unwrap().slots.push(SlotData { size: 8, align_log2: 3, lent }));
        assert_ne!(lent(true), lent(false));
        let at = |at: u32| changed(&move |m| m.bodies[main].as_mut().unwrap().spans.iter_mut().enumerate().for_each(|(i, s)| *s = Span::new(at + i as u32, at + 9)));
        assert_eq!(at(10), at(700));
        let summaries = Summaries::of_declared(&m);
        let opts = Opts { bodies: Some(&Nothing), ..Opts::default() };
        let stored = Stored::new(&m, &opts, &summaries, Shared::find(&m, m.decls.ids())).unwrap();
        let of = |f: FuncId| stored.describe(f, m.bodies[main].as_ref().unwrap(), Prepared::Not).0;
        assert_ne!(of(callee), of(other), "a function that calls itself is another one than one that calls a function of that name");
        assert_eq!(of(main), of(other));
        assert_ne!(asked(&m, &Opts { small: true, ..Opts::default() }, Prepared::Not, |_| {}), same);
        assert_ne!(asked(&m, &Opts { traps_return: true, ..Opts::default() }, Prepared::Not, |_| {}), same);
        assert_ne!(asked(&m, &Opts { cpu: dream_cpu::Cpu::named("rv64gc").unwrap(), ..Opts::default() }, Prepared::Not, |_| {}), same);
        assert_ne!(asked(&m, &opts, Prepared::Trimmed, |_| {}), same);
        assert_ne!(asked(&m, &opts, Prepared::Told, |_| {}), asked(&m, &opts, Prepared::Trimmed, |_| {}));
        for known in [Summary { captures: 0, ..Summary::UNKNOWN }, Summary { io: false, ..Summary::UNKNOWN }, Summary { returns: false, ..Summary::UNKNOWN }] {
            assert_ne!(asked(&m, &opts, Prepared::Not, |s| s.set(callee, known.clone())), same);
        }
    }
}
