
use crate::cfg::Cfg;
use crate::*;
use dream_base::BitSet;

pub fn module(m: &Module) -> Result<(), String> {
    for (id, b) in m.bodies.iter_enumerated() {
        if let Some(f) = b {
            function(m, f).map_err(|e| format!("in @{}: {e}\n{}", m.decls[id].name, print::function(Some(m), &m.decls[id].name, f)))?;
            if f.sig != m.decls[id].sig {
                return Err(format!("@{}: body and declaration signatures differ", m.decls[id].name));
            }
        }
    }
    Ok(())
}

pub const NO_ROOM_IN_A_CHAIN: &str = "a function of a chain has no context and no more parameters than every link has room for";

fn signature(s: &Sig) -> Result<(), String> {
    let wide = |t: Type| t.bytes() > Type::MAX_PASSED_BYTES;
    if s.params.iter().any(|p| wide(p.ty)) || s.rets.iter().chain(s.errs.iter().flatten()).any(|t| wide(*t)) {
        return Err(format!("a vector wider than {} bytes in a signature", Type::MAX_PASSED_BYTES));
    }
    let of_c = Param::ON_STACK | Param::RESULT_ADDRESS | Param::VECTOR_COUNT;
    if s.conv.is_own() && s.params.iter().any(|p| p.has(of_c)) {
        return Err("a place of a C convention in a signature of Dream".into());
    }
    if s.conv == Conv::Chain && (s.params.iter().any(|p| p.has(Param::CTX)) || !Conv::chains(&s.params)) {
        return Err(NO_ROOM_IN_A_CHAIN.into());
    }
    if !s.conv.is_own() && (s.errs.is_some() || s.params.iter().any(|p| p.has(Param::CTX))) {
        return Err("a C function neither fails nor has a context".into());
    }
    Ok(())
}

pub fn function(m: &Module, f: &Function) -> Result<(), String> {
    if f.blocks.is_empty() {
        return Err("no blocks".into());
    }
    let entry: Vec<Type> = f.blocks[Function::ENTRY].params.iter().map(|v| f.ty(*v)).collect();
    if entry != f.sig.params.iter().map(|p| p.ty).collect::<Vec<_>>() {
        return Err("entry block parameters do not match the signature".into());
    }
    if f.attrs.own_stack && entry != [Type::I64, Type::I64] && entry != [Type::I64, f.pointer()] {
        return Err("a function that brings its own stack takes an address and the end of the stack".into());
    }
    if f.sig.conv == Conv::Interrupt && f.answers_interrupt().is_none() {
        return Err("a function that the machine enters only calls another one with what it was given".into());
    }
    if f.attrs.block.is_some_and(|op| op.sig() != f.sig) {
        return Err("a function that stands for a block operation has other parameters or results".into());
    }
    if f.attrs.narrow != m.narrow {
        return Err("a function whose pointers have another size than those of its module".into());
    }
    let other = pointer(!m.narrow);
    if f.values.iter().any(|v| v.ty == other) || f.sig.rets.iter().chain(f.sig.errs.iter().flatten()).any(|t| *t == other) {
        return Err(format!("a value of type {other} in a module whose pointers are {}", m.pointer()));
    }
    if f.sig.params.iter().filter(|p| p.has(Param::CTX)).count() > 1 {
        return Err("more than one ctx parameter".into());
    }
    if f.alias.iter_enumerated().any(|(a, c)| c.parent.is_some() && c.parent >= a) {
        return Err("an alias class must come after its parent".into());
    }
    signature(&f.sig)?;
    if let Some(v) = f.values.iter().find(|v| v.ty.bytes() > Type::MAX_BYTES) {
        return Err(format!("a value of type {} is wider than {} bytes", v.ty, Type::MAX_BYTES));
    }
    let cfg = Cfg::compute(f);
    if !cfg.preds[Function::ENTRY].is_empty() {
        return Err("entry block has predecessors".into());
    }
    let mut pos: IndexVec<Value, (Block, u32)> = IndexVec::from_elem((Block::NONE, 0), f.values.len());
    for &b in &cfg.rpo {
        for (n, &p) in f.blocks[b].params.iter().enumerate() {
            if f.values[p].def != Def::Param(b, n as u32) {
                return Err(format!("{p}: wrong def for parameter {n} of {b}"));
            }
            pos[p] = (b, 0);
        }
        for (k, &i) in f.blocks[b].insts.iter().enumerate() {
            for (n, r) in f.insts[i].results().enumerate() {
                if f.values[r].def != Def::Inst(i, n as u32) {
                    return Err(format!("{r}: wrong def"));
                }
                if pos[r].0.is_some() {
                    return Err(format!("{r}: instruction placed twice"));
                }
                pos[r] = (b, k as u32 + 1);
            }
        }
    }
    let is_there = |v: Value, b: Block, k: u32| pos.get(v).is_some_and(|&(db, dk)| db.is_some() && if db == b { dk <= k } else { cfg.dominates(db, b) });
    let missing = |v: Value, b: Block| match pos.get(v) {
        None => format!("{v} does not exist"),
        Some((db, _)) if db.is_none() => format!("{v} is not defined in a reachable block"),
        Some(_) => format!("{v} does not dominate its use in {b}"),
    };
    for &b in &cfg.rpo {
        let bd = &f.blocks[b];
        for (k, &i) in bd.insts.iter().enumerate() {
            let mut wrong = None;
            f.operands(&f.insts[i].op, |v| {
                if wrong.is_none() && !is_there(v, b, k as u32) {
                    wrong = Some(v)
                }
            });
            if let Some(wrong) = wrong {
                return Err(missing(wrong, b));
            }
            inst(m, f, i).map_err(|e| format!("{:?} in {b}: {e}", f.insts[i].op))?;
        }
        let mut wrong = None;
        f.term_operands(&bd.term, |v| {
            if wrong.is_none() && !is_there(v, b, u32::MAX) {
                wrong = Some(v)
            }
        });
        if let Some(wrong) = wrong {
            return Err(missing(wrong, b));
        }
        term(m, f, b).map_err(|e| format!("terminator of {b}: {e}"))?;
    }
    lists_have_one_owner(f, &cfg)
}

fn lists_have_one_owner(f: &Function, cfg: &Cfg) -> Result<(), String> {
    let mut owned = BitSet::new(f.vals.raw.len());
    for &b in &cfg.rpo {
        let mut shared = false;
        let mut claim = |l: List<Value>| shared |= l.range().any(|k| !owned.insert(k));
        for &i in &f.blocks[b].insts {
            let mut op = f.insts[i].op;
            visit_direct(&mut op, |_| {}).into_iter().for_each(&mut claim);
        }
        match f.blocks[b].term {
            Term::Ret(l) | Term::Fail(l) | Term::TailCall(_, l) => claim(l),
            Term::Invoke { args, .. } => claim(args),
            _ => {}
        }
        f.successors(b, |t| claim(t.args));
        if shared {
            return Err(format!("an operand list in {b} has two owners"));
        }
    }
    Ok(())
}

#[inline(always)]
fn want(ok: bool, msg: &'static str) -> Result<(), String> {
    if ok { Ok(()) } else { refused(msg) }
}
#[cold]
fn refused(msg: &str) -> Result<(), String> {
    Err(msg.into())
}
fn call_args(m: &Module, f: &Function, c: Callee, args: List<Value>) -> Result<(), String> {
    if let Callee::Indirect(v, _) = c {
        want(f.ty(v).is_ptr(), "indirect callee is not a ptr")?;
    }
    let s = m.callee_sig(c);
    signature(s)?;
    let a = &f.vals[args];
    want(a.len() == s.params.len(), "argument count mismatch")?;
    want(a.iter().zip(&s.params).all(|(v, p)| f.ty(*v) == p.ty), "argument type mismatch")
}

fn inst(m: &Module, f: &Function, i: InstId) -> Result<(), String> {
    use Inst::*;
    let n = &f.insts[i];
    let t = |v: Value| f.ty(v);
    let ptr = |v: Value| want(t(v).is_ptr(), "address is not a ptr");
    let i64_ = |v: Value| want(t(v) == Type::I64, "expected i64");
    let same = |a: Value, b: Value| want(t(a) == t(b), "operand types differ");
    match f.result_types(&n.op) {
        Some(r) => want(r.as_slice().iter().copied().eq(n.results().map(t)), "wrong result types")?,
        None => {
            let Call(c, args) = n.op else { unreachable!() };
            let s = m.callee_sig(c);
            want(s.errs.is_none(), "fallible callee needs invoke")?;
            want(s.rets.iter().copied().eq(n.results().map(t)), "wrong call result types")?;
            call_args(m, f, c, args)?;
        }
    }
    match n.op {
        Iconst(ty, c) => {
            want(!ty.is_float() && !ty.is_vector(), "iconst type")?;
            let above = 64 - ty.scalar_bits();
            want(c == if ty == Type::B1 { c & 1 } else { c << above >> above }, "iconst is not extended from its type")
        }
        Fconst(ty, c) => {
            want(ty.is_float() && !ty.is_vector(), "fconst type")?;
            want(ty.bytes() == 8 || c >> 32 == 0, "fconst has bits above its type")
        }
        Bin(o, a, b) => {
            same(a, b)?;
            want(if o.is_float() { t(a).is_float() } else { t(a).is_int() }, "wrong operand class")
        }
        Ck(_, a, b) | Ovf(_, a, b) => {
            same(a, b)?;
            want(t(a).is_int() && !t(a).is_vector() && t(a) != Type::B1, "needs a scalar integer")
        }
        MulWide(_, a, b) => {
            i64_(a)?;
            i64_(b)
        }
        Carry(_, a, b, c) => {
            i64_(a)?;
            i64_(b)?;
            want(t(c) == Type::B1, "the carry must be b1")
        }
        Un(o, a) => {
            let fl = matches!(o, UnOp::FNeg | UnOp::FAbs | UnOp::FSqrt | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound);
            if o == UnOp::MoveMask {
                return want(t(a).is_vector(), "movemask needs a vector");
            }
            want(if fl { t(a).is_float() } else { t(a).is_int() }, "wrong operand class")
        }
        Cmp(_, a, b) => {
            same(a, b)?;
            want(!t(a).is_float(), "cmp on floats")
        }
        Fcmp(_, a, b) => {
            same(a, b)?;
            want(t(a).is_float(), "fcmp on non-floats")
        }
        Select(c, a, b) => {
            same(a, b)?;
            if t(c) == Type::B1 {
                return Ok(());
            }
            want(t(c).is_int() && t(c).lanes() == t(a).lanes() && t(c).scalar_bytes() == t(a).scalar_bytes(), "select mask shape")
        }
        Fma(a, b, c) => {
            same(a, b)?;
            same(a, c)?;
            want(t(a).is_float(), "fma on non-floats")
        }
        Cast(o, to, a) => {
            let fr = t(a);
            if o == CastOp::Bitcast {
                return want(fr.bytes() == to.bytes() && fr.scalar() != Type::B1 && to.scalar() != Type::B1, "bitcast size mismatch");
            }
            want(fr.lanes() == to.lanes(), "lane count changes")?;
            let (fb, tb) = (fr.scalar_bits(), to.scalar_bits());
            want(
                match o {
                    CastOp::Zext | CastOp::Sext => fr.is_int() && to.is_int() && fb < tb,
                    CastOp::Trunc => fr.is_int() && to.is_int() && fb > tb,
                    CastOp::Exact => fr == Type::I64 && to == Type::I32,
                    CastOp::FpToSi | CastOp::FpToUi => fr.is_float() && to.is_int(),
                    CastOp::SiToFp | CastOp::UiToFp => fr.is_int() && to.is_float(),
                    CastOp::FpExt => fr.scalar() == Type::F32 && to.scalar() == Type::F64,
                    CastOp::FpTrunc => fr.scalar() == Type::F64 && to.scalar() == Type::F32,
                    CastOp::PtrToInt => fr.is_ptr() && to == Type::I64,
                    CastOp::IntToPtr => fr == Type::I64 && to.is_ptr(),
                    CastOp::Bitcast => true,
                },
                "invalid cast",
            )
        }
        Check(c, _) | Assume(c) => want(t(c) == Type::B1, "expected b1"),
        Valid(p, n, size) => {
            ptr(p)?;
            want(size > 0, "elements without a size")?;
            i64_(n)
        }
        Addr { base, index, scale, .. } => {
            ptr(base)?;
            want(scale > 0, "zero scale")?;
            if index.is_some() { i64_(index) } else { Ok(()) }
        }
        Load(_, p, _, a) => {
            ptr(p)?;
            want(!a.has(Mem::AHEAD) || a.alias.is_none() && !a.has(Mem::INVARIANT | Mem::APART | Mem::VOLATILE), "a load made ahead claims something")?;
            want(!a.has(Mem::PLAIN) || a.reads_beyond_in_page(), "a load that says what it writes")?;
            want(!a.has(Mem::ASKS) || a.flags == Mem::IS_WRITTEN, "a load that asks what is written is that and volatile")?;
            want(a.alias.is_none() || (a.alias.0 as usize) < f.alias.len(), "unknown alias class")
        }
        Store(_, p, _, a) => {
            ptr(p)?;
            want(!a.has(Mem::ONCE | Mem::ASKS), "a store that says how it reads")?;
            want(!a.has(Mem::AHEAD), "a store made ahead")?;
            want(!a.has(Mem::HEADER), "a store that says what it reads")?;
            want(a.alias.is_none() || (a.alias.0 as usize) < f.alias.len(), "unknown alias class")
        }
        MaskLoad(_, k, p, _, a) | MaskStore(_, k, p, _, a) => {
            let ty = match n.op {
                MaskStore(v, ..) => t(v),
                _ => t(n.first),
            };
            ptr(p)?;
            want(ty.is_vector() && ty.scalar() != Type::B1, "masked access of something else than a vector of numbers")?;
            want(t(k) == ty.mask(), "access mask shape")?;
            want(!a.has(Mem::VOLATILE | Mem::ASKS), "masked access is volatile")?;
            want(!a.has(if matches!(n.op, MaskLoad(..)) { Mem::PLAIN } else { Mem::HEADER }), "a masked access that says what it does not do")?;
            want(!a.has(Mem::AHEAD) || matches!(n.op, MaskLoad(..)) && a.alias.is_none() && !a.has(Mem::INVARIANT | Mem::APART), "a masked access made ahead claims something or writes")?;
            want(a.alias.is_none() || (a.alias.0 as usize) < f.alias.len(), "unknown alias class")
        }
        MemCopy(a, b, n, _) | MemMove(a, b, n, _) | MemEq(a, b, n) | MemCmp(a, b, n) => {
            ptr(a)?;
            ptr(b)?;
            i64_(n)
        }
        MemSet(a, b, n, _) => {
            ptr(a)?;
            want(t(b) == Type::I8, "memset byte is not i8")?;
            i64_(n)
        }
        Vconst(ty, c) => want(ty.is_vector() && f.consts[c].len() == ty.bytes() as usize, "vector constant shape"),
        Splat(ty, a) => want(ty.is_vector() && ty.scalar() == t(a), "splat type"),
        Extract(a, l) => want(t(a).is_vector() && (l as u32) < t(a).lanes(), "lane out of range"),
        Insert(a, x, l) => want(t(a).is_vector() && (l as u32) < t(a).lanes() && t(x) == t(a).scalar(), "insert shape"),
        Shuffle(a, b, c) => {
            same(a, b)?;
            want(f.consts[c].len().is_power_of_two() && f.consts[c].iter().all(|l| (*l as u32) < 2 * t(a).lanes()), "shuffle mask")
        }
        ShuffleBytes(a, b) => {
            same(a, b)?;
            want(t(a).scalar() == Type::I8 && t(a).lanes() >= 16, "shufbytes needs i8x16/i8x32")
        }
        Digest(o, a, b) => want(o.takes(t(a)) && t(b) == o.second(t(a)), "digest type"),
        Sha(o, a, b, c) => {
            same(a, b)?;
            same(a, c)?;
            want(t(a) == o.words(), "sha type")
        }
        Reduce(o, a) => want(t(a).is_vector() && t(a).is_float() == matches!(o, RedOp::FAdd | RedOp::FMin | RedOp::FMax), "reduce type"),
        AtomicLoad(_, p, _) | AtomicStore(_, p, _) | AtomicRmw(_, p, ..) | Prefetch(p) => ptr(p),
        CmpXchg(p, a, b, _) => {
            ptr(p)?;
            same(a, b)
        }
        Syscall(l) => want((1..=8).contains(&l.len()) && f.vals[l].iter().all(|v| t(*v) == Type::I64 || t(*v).is_ptr()), "syscall operands"),
        Privileged(_, _, a, b) => {
            i64_(a)?;
            i64_(b)
        }
        SwitchStack { save, to, arg, block } => {
            ptr(save)?;
            ptr(to)?;
            i64_(arg)?;
            if block.is_some() { ptr(block) } else { Ok(()) }
        }
        SlotAddr(s, _) => want((s.0 as usize) < f.slots.len(), "unknown slot"),
        _ => Ok(()),
    }
}

fn term(m: &Module, f: &Function, b: Block) -> Result<(), String> {
    let target = |t: Target, lead: &[Type]| {
        want((t.block.0 as usize) < f.blocks.len(), "unknown block")?;
        let got = lead.iter().copied().chain(f.vals[t.args].iter().map(|v| f.ty(*v)));
        let ps = f.blocks[t.block].params.iter().map(|v| f.ty(*v));
        if got.clone().eq(ps.clone()) {
            Ok(())
        } else {
            Err(format!("arguments ({:?}) do not match the parameters of {} ({:?})", got.collect::<Vec<_>>(), t.block, ps.collect::<Vec<_>>()))
        }
    };
    let tys = |l: List<Value>| f.vals[l].iter().map(|v| f.ty(*v));
    match f.blocks[b].term {
        Term::None => Err("missing".into()),
        Term::Jump(t) => target(t, &[]),
        Term::Br { cond, then, els, .. } => {
            want(f.ty(cond) == Type::B1, "condition is not b1")?;
            target(then, &[])?;
            target(els, &[])
        }
        Term::Switch { val, cases, default } => {
            want(f.ty(val).is_int() && !f.ty(val).is_vector(), "switch on non-integer")?;
            for (_, t) in &f.cases[cases] {
                target(*t, &[])?;
            }
            target(default, &[])
        }
        Term::Ret(l) => want(tys(l).eq(f.sig.rets.iter().copied()), "return types do not match the signature"),
        Term::Fail(l) => match &f.sig.errs {
            Some(e) => want(tys(l).eq(e.iter().copied()), "error types do not match the signature"),
            None => Err("`fail` in an infallible function".into()),
        },
        Term::Invoke { callee, args, ok, err } => {
            call_args(m, f, callee, args)?;
            let s = m.callee_sig(callee);
            let Some(errs) = &s.errs else { return Err("invoke of an infallible callee".into()) };
            target(ok, &s.rets)?;
            target(err, errs)
        }
        Term::TailCall(c, a) => {
            call_args(m, f, c, a)?;
            let s = m.callee_sig(c);
            want(!f.attrs.own_stack, "a function that brings its own stack cannot end with a tail call")?;
            want(s.rets == f.sig.rets && s.errs == f.sig.errs && s.conv == f.sig.conv, "tail callee returns differently")
        }
        Term::Trap(_) | Term::Unreachable => Ok(()),
    }
}
