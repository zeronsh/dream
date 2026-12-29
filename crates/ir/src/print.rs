
use crate::*;
use std::fmt::{Display, Formatter, Result, Write};

impl Display for Type {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        let s = Type::NAMES.get(self.scalar().0 as usize).unwrap_or(&"?");
        if self.is_vector() { write!(f, "{s}x{}", self.lanes()) } else { f.write_str(s) }
    }
}
impl std::fmt::Debug for Type {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        Display::fmt(self, f)
    }
}

pub(crate) fn hex(b: &[u8]) -> String {
    b.iter().fold(String::with_capacity(b.len() * 2), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}
fn name(n: &str) -> String {
    if !n.is_empty() && n.bytes().all(|c| c.is_ascii_alphanumeric() || b"_.$".contains(&c)) { n.into() } else { format!("{n:?}") }
}

struct FnCtx<'a> {
    m: Option<&'a Module>,
    f: &'a Function,
}
impl FnCtx<'_> {
    fn vals(&self, l: List<Value>) -> String {
        self.f.vals[l].iter().map(|v| v.to_string()).collect::<Vec<_>>().join(", ")
    }
    fn target(&self, t: Target) -> String {
        if t.args.is_empty() { t.block.to_string() } else { format!("{}({})", t.block, self.vals(t.args)) }
    }
    fn func(&self, id: FuncId) -> String {
        self.m.map_or(format!("@{}", id.0), |m| format!("@{}", name(&m.decls[id].name)))
    }
    fn global(&self, id: GlobalId) -> String {
        self.m.map_or(format!("${}", id.0), |m| format!("${}", name(&m.globals[id].name)))
    }
    fn callee(&self, c: Callee) -> String {
        match c {
            Callee::Func(f) => self.func(f),
            Callee::Indirect(v, s) => format!("{v}:sig{}", s.0),
        }
    }
    fn mem(&self, m: Mem) -> String {
        let mut s = format!(" align {}", 1u32 << m.align_log2);
        for (bit, n) in [(Mem::VOLATILE, " volatile"), (Mem::INVARIANT, " invariant"), (Mem::DEREF, " deref"), (Mem::NONTEMPORAL, " nontemporal"), (Mem::APART, " apart"), (Mem::AHEAD, " ahead"), (Mem::HEADER, " header"), (Mem::PLAIN, " plain"), (Mem::ONCE, " once"), (Mem::ASKS, " asks")] {
            if m.has(bit) {
                s += n;
            }
        }
        if m.alias.is_some() {
            let _ = write!(s, " alias a{}", { m.alias }.0);
        }
        s
    }
    fn inst(&self, op: &Inst) -> String {
        use Inst::*;
        match *op {
            Iconst(t, v) => format!("iconst.{t} {v}"),
            Fconst(t, b) => {
                let v = if t == Type::F32 { f32::from_bits(b as u32) as f64 } else { f64::from_bits(b) };
                format!("fconst.{t} 0x{b:x} ; {v}")
            }
            Vconst(t, c) => format!("vconst.{t} x{}", hex(&self.f.consts[c])),
            GlobalAddr(g, o) => format!("global {}+{o}", self.global(g)),
            FuncAddr(g) => format!("funcaddr {}", self.func(g)),
            SlotAddr(s, o) => format!("slotaddr {s}+{o}"),
            ThreadPtr => "threadptr".into(),
            Bin(o, a, b) => format!("{o} {a}, {b}"),
            Un(o, a) => format!("{o} {a}"),
            Cast(o, t, a) => format!("{o}.{t} {a}"),
            Cmp(c, a, b) => format!("cmp.{c} {a}, {b}"),
            Fcmp(c, a, b) => format!("fcmp.{c} {a}, {b}"),
            Select(c, a, b) => format!("select {c}, {a}, {b}"),
            Fma(a, b, c) => format!("fma {a}, {b}, {c}"),
            Ck(o, a, b) => format!("ck.{o} {a}, {b}"),
            Ovf(o, a, b) => format!("ovf.{o} {a}, {b}"),
            MulWide(s, a, b) => format!("mulwide.{} {a}, {b}", if s { "s" } else { "u" }),
            Carry(subtracts, a, b, c) => format!("carry.{} {a}, {b}, {c}", if subtracts { "sub" } else { "add" }),
            Check(c, t) => format!("check.{t} {c}"),
            Assume(c) => format!("assume {c}"),
            Valid(p, n, size) => format!("valid {p}, {n} * {size}"),
            Addr { base, index, scale, disp } => {
                if index.is_none() { format!("addr {base} + {disp}") } else { format!("addr {base} + {index} * {scale} + {disp}") }
            }
            Load(t, p, o, m) => format!("load.{t} {p} + {o}{}", self.mem(m)),
            Store(v, p, o, m) => format!("store {v}, {p} + {o}{}", self.mem(m)),
            MaskLoad(t, k, p, o, m) => format!("maskload.{t} {k}, {p} + {o}{}", self.mem(m)),
            MaskStore(v, k, p, o, m) => format!("maskstore {v}, {k}, {p} + {o}{}", self.mem(m)),
            MemCopy(a, b, n, al) => format!("memcopy {a}, {b}, {n} align {}", 1 << al),
            MemMove(a, b, n, al) => format!("memmove {a}, {b}, {n} align {}", 1 << al),
            MemSet(a, b, n, al) => format!("memset {a}, {b}, {n} align {}", 1 << al),
            MemEq(a, b, n) => format!("memeq {a}, {b}, {n}"),
            MemCmp(a, b, n) => format!("memcmp {a}, {b}, {n}"),
            Call(c, a) => format!("call {}({})", self.callee(c), self.vals(a)),
            Splat(t, a) => format!("splat.{t} {a}"),
            Extract(a, l) => format!("extract {a}, {l}"),
            Insert(a, b, l) => format!("insert {a}, {b}, {l}"),
            Shuffle(a, b, c) => format!("shuffle {a}, {b}, x{}", hex(&self.f.consts[c])),
            ShuffleBytes(a, b) => format!("shufbytes {a}, {b}"),
            Reduce(o, a) => format!("reduce.{o} {a}"),
            Digest(o, a, b) => format!("digest.{o} {a}, {b}"),
            Sha(o, a, b, c) => format!("sha.{o} {a}, {b}, {c}"),
            AtomicLoad(t, p, o) => format!("aload.{t} {p} {o}"),
            AtomicStore(v, p, o) => format!("astore {v}, {p} {o}"),
            AtomicRmw(op, p, v, o) => format!("armw.{op} {p}, {v} {o}"),
            CmpXchg(p, e, n, o) => format!("cmpxchg {p}, {e}, {n} {o}"),
            Fence(o) => format!("fence {o}"),
            Syscall(a) => format!("syscall({})", self.vals(a)),
            Privileged(o, n, a, b) => format!("privileged.{o} {n}, {a}, {b}"),
            Prefetch(a) => format!("prefetch {a}"),
            CycleCount => "cyclecount".into(),
            Pause => "pause".into(),
            BlackBox(a) => format!("blackbox {a}"),
            SwitchStack { save, to, arg, block } if block.is_none() => format!("switchstack {save}, {to}, {arg}"),
            SwitchStack { save, to, arg, block } => format!("switchtask {save}, {to}, {arg}, {block}"),
            Nop => "nop".into(),
        }
    }
    fn term(&self, t: &Term) -> String {
        match *t {
            Term::None => "<unterminated>".into(),
            Term::Jump(t) => format!("jump {}", self.target(t)),
            Term::Br { cond, then, els, hint } => {
                let h = if hint == Hint::None { String::new() } else { format!(" {hint}") };
                format!("br {cond}, {}, {}{h}", self.target(then), self.target(els))
            }
            Term::Switch { val, cases, default } => {
                let c: String = self.f.cases[cases].iter().map(|(v, t)| format!("{v}: {}, ", self.target(*t))).collect();
                format!("switch {val} [{c}else {}]", self.target(default))
            }
            Term::Ret(a) if a.is_empty() => "ret".into(),
            Term::Ret(a) => format!("ret {}", self.vals(a)),
            Term::Fail(a) if a.is_empty() => "fail".into(),
            Term::Fail(a) => format!("fail {}", self.vals(a)),
            Term::Invoke { callee, args, ok, err } => {
                format!("invoke {}({}) ok {} err {}", self.callee(callee), self.vals(args), self.target(ok), self.target(err))
            }
            Term::TailCall(c, a) => format!("tailcall {}({})", self.callee(c), self.vals(a)),
            Term::Trap(c) => format!("trap.{c}"),
            Term::Unreachable => "unreachable".into(),
        }
    }
}

fn param(p: &Param) -> String {
    let mut s = p.ty.to_string();
    for (bit, n) in [(Param::NOALIAS, " noalias"), (Param::READONLY, " readonly"), (Param::NONNULL, " nonnull"), (Param::CTX, " ctx"), (Param::UNSHARED, " unshared"), (Param::ON_STACK, " onstack"), (Param::RESULT_ADDRESS, " resultaddress"), (Param::VECTOR_COUNT, " vectorcount")] {
        if p.has(bit) {
            s += n;
        }
    }
    if p.deref > 0 {
        let _ = write!(s, " deref {}", p.deref);
    }
    if p.floats > 0 {
        let _ = write!(s, " floats {}", p.floats);
    }
    if p.align_log2 > 0 {
        let _ = write!(s, " align {}", 1u32 << p.align_log2);
    }
    s
}
fn tys(t: &[Type]) -> String {
    if t.is_empty() { "()".into() } else { t.iter().map(|t| t.to_string()).collect::<Vec<_>>().join(", ") }
}
fn sig_tail(s: &Sig) -> String {
    let mut o = String::new();
    if s.conv != Conv::Dream {
        let _ = write!(o, " {}", s.conv);
    }
    if !s.rets.is_empty() {
        let _ = write!(o, " -> {}", tys(&s.rets));
    }
    if let Some(e) = &s.errs {
        let _ = write!(o, " fails {}", tys(e));
    }
    o
}
fn attrs(a: &FuncAttrs) -> String {
    let mut s = String::new();
    s += match a.inline {
        Inline::Auto => "",
        Inline::Always => " inline",
        Inline::Never => " noinline",
    };
    for (b, n) in [(a.insists, " insists"), (a.pure_, " pure"), (a.cold, " cold"), (a.task_entry, " task"), (a.own_stack, " ownstack"), (a.newer, " newer"), (a.scalar, " scalar"), (a.small, " small"), (a.export, " export"), (a.is_told_apart, " apart")] {
        if b {
            s += n;
        }
    }
    if let Some(op) = a.block {
        let _ = write!(s, " block {op}");
    }
    if a.align_log2 != 0 {
        let _ = write!(s, " align {}", 1u64 << a.align_log2);
    }
    if a.grows != 0 {
        let _ = write!(s, " grows {}", a.grows);
    }
    let l = a.laws;
    for (b, n) in Laws::NAMES {
        if l.hold & b != 0 {
            let _ = write!(s, " law {n}{}", if l.defined_alike & b != 0 { " alike" } else { "" });
            if b == Laws::UNDOES {
                let _ = write!(s, " {}", l.undoes);
            }
        }
    }
    if !l.identity.is_empty() {
        let _ = write!(s, " law identity");
        l.identity.iter().for_each(|x| _ = write!(s, " {x}"));
    }
    if l.name != 0 {
        let _ = write!(s, " law name {}", l.name);
    }
    s
}

pub fn function(m: Option<&Module>, fname: &str, f: &Function) -> String {
    let cx = FnCtx { m, f };
    let mut o = String::new();
    let ps: Vec<String> = match f.blocks.get(Function::ENTRY) {
        Some(b) => b.params.iter().zip(&f.sig.params).map(|(v, p)| format!("{v}: {}", param(p))).collect(),
        None => vec![],
    };
    let _ = writeln!(o, "func @{}({}){}{} {{", name(fname), ps.join(", "), sig_tail(&f.sig), attrs(&f.attrs));
    for (s, d) in f.slots.iter_enumerated() {
        let _ = writeln!(o, "  slot {s} {} align {}{}", d.size, 1u32 << d.align_log2, if d.lent { " lent" } else { "" });
    }
    for (a, d) in f.alias.iter_enumerated() {
        let _ = write!(o, "  alias {a} domain {}", d.domain);
        if d.class != a.0 {
            let _ = write!(o, " class {}", d.class);
        }
        if d.depth != 0 {
            let _ = write!(o, " depth {}", d.depth);
        }
        if d.owned {
            let _ = write!(o, " owned");
        }
        if d.mapped {
            let _ = write!(o, " mapped");
        }
        if d.parent.is_some() {
            let _ = write!(o, " in {}", d.parent);
        }
        o.push('\n');
    }
    for (b, d) in f.blocks.iter_enumerated() {
        let cold = if d.cold { " cold" } else { "" };
        if b == Function::ENTRY || d.params.is_empty() {
            let _ = writeln!(o, "{b}{cold}:");
        } else {
            let ps: Vec<String> = d.params.iter().map(|v| format!("{v}: {}", f.ty(*v))).collect();
            let _ = writeln!(o, "{b}({}){cold}:", ps.join(", "));
        }
        for &i in &d.insts {
            let n = &f.insts[i];
            if n.op == Inst::Nop {
                continue;
            }
            let r: Vec<String> = n.results().map(|v| v.to_string()).collect();
            let eq = if r.is_empty() { "" } else { " = " };
            let _ = writeln!(o, "  {}{eq}{}", r.join(", "), cx.inst(&n.op));
        }
        let _ = writeln!(o, "  {}", cx.term(&d.term));
    }
    o += "}\n";
    o
}

impl Display for Module {
    fn fmt(&self, o: &mut Formatter<'_>) -> Result {
        if self.narrow {
            writeln!(o, "narrow")?;
        }
        for (i, s) in self.sigs.iter_enumerated() {
            writeln!(o, "sig {} ({}){}", i.0, s.params.iter().map(param).collect::<Vec<_>>().join(", "), sig_tail(s))?;
        }
        for g in self.globals.iter() {
            write!(o, "global ${} align {}{} x{}", name(&g.name), 1u32 << g.align_log2, if g.writable { " writable" } else { "" }, hex(&g.data))?;
            if g.zeroed > 0 {
                write!(o, " zero {}", g.zeroed)?;
            }
            for (off, s, add) in &g.relocs {
                let t = match s {
                    Sym::Func(f) => format!("@{}", name(&self.decls[*f].name)),
                    Sym::Global(g) => format!("${}", name(&self.globals[*g].name)),
                };
                write!(o, " reloc {off} {t}+{add}")?;
            }
            writeln!(o)?;
        }
        for (i, b) in self.bodies.iter_enumerated() {
            let d = &self.decls[i];
            match b {
                Some(b) => write!(o, "\n{}", function(Some(self), &d.name, b))?,
                None => writeln!(o, "\ndeclare @{}({}){}{}", name(&d.name), d.sig.params.iter().map(param).collect::<Vec<_>>().join(", "), sig_tail(&d.sig), attrs(&d.attrs))?,
            }
        }
        if let Some(e) = self.entry {
            writeln!(o, "\nentry @{}", name(&self.decls[e].name))?;
        }
        Ok(())
    }
}
