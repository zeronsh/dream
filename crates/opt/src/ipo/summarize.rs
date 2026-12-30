use super::heads;
use super::ways::{Ways, ways};
use crate::alias::{Pointers, Root};
use crate::loops::known::Known;
use crate::loops::{canon, licm::finite, scev::Scev};
use crate::pm::{Body, Noted};
use crate::summary::{Codes, Range, Summary, Touch, Within};
use dream_ir::cfg::Cfg;
use dream_ir::claims::Asked;
use dream_ir::*;

pub const MAX_INLINE_SIZE: u32 = 500;
const FEW_TURNS: u64 = 1024;

#[derive(Clone, Copy, Default, PartialEq, Hash, Debug)]
pub struct Gain {
    pub constant: u32,
    pub slot: u32,
    pub func: u32,
}

#[derive(Clone, Default, PartialEq, Hash, Debug)]
pub struct Cost {
    pub size: u32,
    pub live: usize,
    pub gains: Vec<Gain>,
    pub slot_bytes: u64,
    pub recursive: bool,
    pub head: Option<u32>,
    pub ways: Option<Ways>,
}

pub fn finish(body: &mut Body) -> (Summary, Cost) {
    body.f.compact();
    body.invalidate(crate::pm::Change::Cfg);
    let cfg = body.cfg();
    let loops = body.loops();
    let recursive = calls_itself(body);
    let ptrs = if recursive { Pointers::of_recursive(&body.f, &cfg, body.cx, body.id) } else { Pointers::compute(&body.f, &cfg, body.cx) };
    let has_loops = !loops.loops.is_empty();
    let endless = cfg.has_loops_with_several_entries();
    let mut own = Summary { io: false, reads: Touch::Nothing, writes: Touch::Nothing, fails: Codes::default(), ..Summary::UNKNOWN };
    let mut summary = summarize(body, &cfg, &ptrs, has_loops || endless, &own);
    while recursive && own != summary {
        own = summary;
        summary = summarize(body, &cfg, &ptrs, has_loops || endless, &own);
    }
    if summary.diverges && has_loops && !endless && !summary.io && summary.writes == Touch::Nothing && all_loops_end(&body.f) {
        summary = summarize(body, &cfg, &ptrs, false, &own);
    }
    summary.within = ranges(&body.f, body.id, &cfg, &ptrs);
    summary.harmless = summary.harmless && !endless && (!has_loops || soon_over(&body.f));
    let mut cost = measure(&body.f);
    cost.recursive = calls_unfinished(body);
    if cost.size <= MAX_INLINE_SIZE {
        classify(&mut body.f, &cfg, &ptrs);
    }
    (summary, cost)
}

fn touch(ptrs: &Pointers, v: Value, write: bool) -> Touch {
    match ptrs.root(v) {
        Root::Slot(_) => Touch::Nothing,
        Root::Param(k) if k < 64 => Touch::Params(1 << k),
        Root::Global(g) if !write && !ptrs.cx.m.globals[g].writable => Touch::Nothing,
        _ => Touch::Anything,
    }
}

struct Ranges<'a> {
    ptrs: &'a Pointers<'a>,
    of: Vec<Option<Range>>,
}
impl Ranges<'_> {
    fn add(&mut self, p: Value, touched: Option<Range>) {
        let Root::Param(k) = self.ptrs.root(p) else { return };
        let of = &mut self.of[k as usize];
        if touched.is_some_and(|r| r.is_empty()) {
            return;
        }
        *of = of.zip(touched.zip(self.ptrs.offset(p)).and_then(|(r, by)| r.moved(by))).map(|(a, b)| a.union(b));
    }
    fn access(&mut self, f: &Function, own: FuncId, op: &Inst) {
        let known = |n: Value| f.as_iconst(n).and_then(|n| Range::at(0, u64::try_from(n).ok()?));
        match *op {
            Inst::Load(ty, p, off, _) | Inst::MaskLoad(ty, _, p, off, _) => self.add(p, Range::at(off as i64, ty.bytes() as u64)),
            Inst::Store(v, p, off, _) | Inst::MaskStore(v, _, p, off, _) => self.add(p, Range::at(off as i64, f.ty(v).bytes() as u64)),
            Inst::MemSet(p, _, n, _) => self.add(p, known(n)),
            Inst::MemCopy(p, q, n, _) | Inst::MemMove(p, q, n, _) | Inst::MemEq(p, q, n) | Inst::MemCmp(p, q, n) => {
                self.add(p, known(n));
                self.add(q, known(n));
            }
            Inst::Call(c, args) => self.call(f, own, c, args),
            Inst::Addr { .. } | Inst::Select(..) | Inst::Cmp(..) | Inst::Prefetch(_) => {}
            _ => f.operands(op, |v| self.add(v, None)),
        }
    }
    fn call(&mut self, f: &Function, own: FuncId, c: Callee, args: dream_base::List<Value>) {
        for (k, v) in f.vals[args].iter().enumerate() {
            let touched = match c {
                Callee::Func(g) if g == own => (self.ptrs.root(*v) == Root::Param(k as u32) && self.ptrs.offset(*v) == Some(0)).then_some(Range::NOTHING),
                Callee::Func(g) => self.ptrs.cx.summary(g).touches(k),
                Callee::Indirect(..) => None,
            };
            self.add(*v, touched);
        }
    }
}

fn ranges(f: &Function, own: FuncId, cfg: &Cfg, ptrs: &Pointers) -> Within {
    let start = |(k, p): (usize, &Param)| (p.ty.is_ptr() && ptrs.stays_inside(k as u32)).then_some(Range::NOTHING);
    let mut all = Ranges { ptrs, of: f.sig.params.iter().enumerate().map(start).collect() };
    if all.of.iter().all(|r| r.is_none()) {
        return Within::ANYWHERE;
    }
    for &b in &cfg.rpo {
        f.blocks[b].insts.iter().for_each(|i| all.access(f, own, &f.insts[*i].op));
        if let Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) = f.blocks[b].term {
            all.call(f, own, callee, args);
        }
    }
    Within::new(all.of)
}

pub fn calls_itself(body: &Body) -> bool {
    let own = Callee::Func(body.id);
    body.f.blocks.iter().any(|b| {
        b.insts.iter().any(|i| matches!(body.f.insts[*i].op, Inst::Call(c, _) if c == own)) || matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if callee == own)
    })
}

fn all_loops_end(f: &Function) -> bool {
    let (mut f, mut k) = (f.clone(), Known::default());
    canon::run(&mut f, &mut k);
    let n = k.nest(&f);
    n.loops.loops.ids().all(|l| finite(&f, &n, l))
}

fn soon_over(f: &Function) -> bool {
    if f.insts.iter().any(|i| matches!(i.op, Inst::Call(..))) || f.blocks.iter().any(|b| matches!(b.term, Term::Invoke { .. } | Term::TailCall(..))) {
        return false;
    }
    let (mut f, mut k) = (f.clone(), Known::default());
    canon::run(&mut f, &mut k);
    let n = k.nest(&f);
    let turns = |l| {
        let mut s = Scev::new(&f, &n);
        s.focus(l);
        n.shape[l].as_ref()?.exits.iter().filter_map(|(b, _)| s.exit_trip(l, *b)?.known).min()
    };
    n.loops.loops.ids().try_fold(1u64, |all, l| all.checked_mul(turns(l)?.max(1))).is_some_and(|all| all <= FEW_TURNS)
}

fn summarize(body: &Body, cfg: &Cfg, ptrs: &Pointers, diverges: bool, own: &Summary) -> Summary {
    let (f, cx) = (&body.f, body.cx);
    let mut s = Summary { reads: Touch::Nothing, writes: Touch::Nothing, within: Within::ANYWHERE, captures: ptrs.captures(f), io: false, fails: Codes::default(), diverges, hints: false, returns: false, removable: false, harmless: true };
    let call = |s: &mut Summary, c: Callee, args: dream_base::List<Value>| {
        let Callee::Func(g) = c else {
            let returns = s.returns;
            *s = Summary { captures: s.captures, returns, ..Summary::UNKNOWN };
            return;
        };
        let t = if g == body.id { own } else { cx.summary(g) };
        let through = |mask: Touch, write: bool| match mask {
            Touch::Params(m) => {
                let passed = f.vals[args].iter().enumerate().filter(|(k, v)| (*k >= 64 || m >> k & 1 != 0) && f.ty(**v).is_ptr());
                passed.fold(Touch::Nothing, |t, (_, v)| t.union(touch(ptrs, *v, write)))
            }
            t => t,
        };
        s.reads = s.reads.union(through(t.reads, false));
        s.writes = s.writes.union(if cx.m.decls[g].attrs.pure_ { Touch::Nothing } else { through(t.writes, true) });
        s.io |= t.io;
        s.fails = s.fails.union(t.fails);
        s.diverges |= t.diverges;
        s.hints |= t.hints;
        s.harmless &= t.harmless;
    };
    let divides = |x: BinOp, by: Value| x.is_div() && !f.as_iconst(by).is_some_and(|k| k != 0 && (k != -1 || matches!(x, BinOp::UDiv | BinOp::URem)));
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            s.harmless &= match op {
                Inst::Bin(x, _, by) => !divides(x, by),
                Inst::Load(ty, p, off, _) => ptrs.dereferenceable(f, p, off as i64, ty.bytes() as u64),
                Inst::MaskLoad(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::Digest(..) | Inst::Sha(..) | Inst::Assume(_) | Inst::Valid(..) => false,
                _ => true,
            };
            match op {
                Inst::Load(.., m) if m.has(Mem::ONCE) => (s.io, s.reads) = (true, Touch::Anything),
                Inst::Load(_, p, _, m) if !m.has(Mem::VOLATILE) => s.reads = s.reads.union(touch(ptrs, p, false)),
                Inst::Store(_, p, _, m) if !m.has(Mem::VOLATILE) => s.writes = s.writes.union(touch(ptrs, p, true)),
                Inst::MaskLoad(_, _, p, ..) => s.reads = s.reads.union(touch(ptrs, p, false)),
                Inst::MaskStore(_, _, p, ..) => s.writes = s.writes.union(touch(ptrs, p, true)),
                Inst::MemSet(p, ..) => s.writes = s.writes.union(touch(ptrs, p, true)),
                Inst::MemCopy(d, p, ..) | Inst::MemMove(d, p, ..) => {
                    s.reads = s.reads.union(touch(ptrs, p, false));
                    s.writes = s.writes.union(touch(ptrs, d, true));
                }
                Inst::MemEq(p, q, _) | Inst::MemCmp(p, q, _) => s.reads = s.reads.union(touch(ptrs, p, false)).union(touch(ptrs, q, false)),
                Inst::Call(c, l) => call(&mut s, c, l),
                Inst::Check(_, c) => s.fails = s.fails.union(Codes::of(c)),
                Inst::Ck(..) => s.fails = s.fails.union(Codes::of(TrapCode::Overflow)),
                Inst::Assume(_) | Inst::Valid(..) => {}
                Inst::Prefetch(_) => s.hints = true,
                Inst::ThreadPtr => s.reads = Touch::Anything,
                _ if op.has_effect() => {
                    s.io = true;
                    s.reads = Touch::Anything;
                    s.writes = Touch::Anything;
                }
                _ => {}
            }
        }
        match f.blocks[b].term {
            Term::Ret(_) | Term::Fail(_) => s.returns = true,
            Term::Invoke { callee, args, .. } => call(&mut s, callee, args),
            Term::TailCall(callee, args) => {
                call(&mut s, callee, args);
                s.returns = true;
            }
            Term::Trap(c) => s.fails = s.fails.union(Codes::of(c)),
            Term::Unreachable => s.harmless = false,
            _ => {}
        }
    }
    s.removable = !s.io && !s.hints && !s.fails.some() && !s.diverges && s.returns && s.writes == Touch::Nothing;
    s.harmless &= !s.io && s.returns && s.writes == Touch::Nothing;
    s
}

pub fn weight(op: &Inst) -> u32 {
    use Inst::*;
    match op {
        Iconst(..) | Fconst(..) | Vconst(..) | GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | Nop | Assume(_) | Valid(..) => 0,
        Cast(CastOp::Trunc | CastOp::Bitcast | CastOp::PtrToInt | CastOp::IntToPtr, ..) => 0,
        Call(_, l) => 4 + l.len,
        Syscall(_) | Privileged(..) | SwitchStack { .. } => 12,
        MemCopy(..) | MemMove(..) | MemSet(..) | MemEq(..) | MemCmp(..) => 4,
        Bin(o, ..) if o.is_div() => 4,
        Check(..) | Ck(..) => 2,
        _ => 1,
    }
}

pub fn term_weight(t: &Term) -> u32 {
    match t {
        Term::Br { .. } => 2,
        Term::Switch { cases, .. } => 3 + cases.len,
        Term::Invoke { args, .. } => 6 + args.len,
        Term::TailCall(_, l) => 3 + l.len,
        _ => 0,
    }
}

fn calls_unfinished(body: &Body) -> bool {
    let Some(inliner) = body.cx.inliner else { return false };
    let unfinished = |c: Callee| {
        let Callee::Func(g) = c else { return false };
        let is_finished = inliner.finished.has(g);
        body.cx.note(Noted::Finished(g, is_finished));
        inliner.graph.defined[g.0 as usize] && !is_finished
    };
    body.f.blocks.iter().any(|b| {
        b.insts.iter().any(|i| matches!(body.f.insts[*i].op, Inst::Call(c, _) if unfinished(c))) || matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if unfinished(callee))
    })
}

fn measure(f: &Function) -> Cost {
    let asked = Asked::default();
    let claims = asked.about(f);
    let entry = &f.blocks[Function::ENTRY].params;
    let mut c = Cost { size: 0, live: claims.live(f), gains: vec![Gain::default(); entry.len()], slot_bytes: f.slots.iter().map(|s| s.size as u64).sum(), recursive: false, head: heads::size(f, &asked), ways: None };
    let mut from: Vec<u32> = vec![u32::MAX; f.values.len()];
    entry.iter().enumerate().for_each(|(k, v)| from[v.0 as usize] = k as u32);
    let mut escaped = vec![false; entry.len()];
    let mut sizes = Vec::with_capacity(f.blocks.len());
    for (b, bd) in f.blocks.iter_enumerated() {
        let mut size = 0;
        for i in claims.work(f, b) {
            let node = &f.insts[i];
            size += weight(&node.op);
            let mut gain = |v: Value, g: Gain| {
                if let Some(t) = c.gains.get_mut(from[v.0 as usize] as usize) {
                    t.constant += g.constant;
                    t.slot += g.slot;
                    t.func += g.func;
                }
            };
            match node.op {
                Inst::Cmp(_, a, b) => {
                    gain(a, Gain { constant: 3, slot: 1, func: 3 });
                    gain(b, Gain { constant: 3, slot: 1, func: 3 });
                }
                Inst::Load(_, p, ..) | Inst::MaskLoad(_, _, p, ..) | Inst::MaskStore(_, _, p, ..) => gain(p, Gain { slot: 2, ..Gain::default() }),
                Inst::Store(v, p, ..) => {
                    gain(p, Gain { slot: 2, ..Gain::default() });
                    if let Some(e) = escaped.get_mut(from[v.0 as usize] as usize) {
                        *e = true;
                    }
                }
                Inst::Addr { base, index, .. } => {
                    gain(base, Gain { slot: 1, ..Gain::default() });
                    if index.is_none() {
                        from[node.first.0 as usize] = from[base.0 as usize];
                    }
                }
                Inst::Call(callee, l) => {
                    if let Callee::Indirect(p, _) = callee {
                        gain(p, Gain { func: 25, ..Gain::default() });
                    }
                    for v in &f.vals[l] {
                        if let Some(e) = escaped.get_mut(from[v.0 as usize] as usize) {
                            *e = true;
                        }
                    }
                }
                op if op.is_pure() => f.operands(&op, |v| gain(v, Gain { constant: 1, ..Gain::default() })),
                _ => {}
            }
        }
        size += term_weight(&bd.term);
        let direct = match bd.term {
            Term::Br { cond, .. } => Some((cond, Gain { constant: 6, slot: 0, func: 0 })),
            Term::Switch { val, .. } => Some((val, Gain { constant: 10, slot: 0, func: 0 })),
            Term::Invoke { callee: Callee::Indirect(p, _), .. } | Term::TailCall(Callee::Indirect(p, _), _) => Some((p, Gain { constant: 0, slot: 0, func: 25 })),
            _ => None,
        };
        if let Some((v, g)) = direct {
            if let Some(t) = c.gains.get_mut(from[v.0 as usize] as usize) {
                t.constant += g.constant;
                t.func += g.func;
            }
        }
        let size = if bd.cold { size.div_ceil(3) } else { size };
        c.size += size;
        sizes.push(size);
    }
    c.ways = ways(f, &sizes);
    for (g, e) in c.gains.iter_mut().zip(escaped) {
        if e {
            g.slot = 0;
        }
    }
    c
}

pub fn classify(f: &mut Function, cfg: &Cfg, ptrs: &Pointers) {
    let noalias: Vec<u32> = (0..f.sig.params.len() as u32).filter(|k| f.sig.params[*k as usize].has(Param::NOALIAS)).collect();
    let settled = noalias.iter().all(|k| ptrs.stays_inside(*k));
    let (mut stores, mut frozen, mut accesses) = (false, false, 0);
    let mut apart = false;
    let is_frozen = |f: &Function, p: Value| matches!(ptrs.root(p), Root::Param(k) if f.sig.params[k as usize].has(Param::READONLY));
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            match f.insts[i].op {
                Inst::Load(_, p, _, m) | Inst::MaskLoad(_, _, p, _, m) => {
                    accesses += 1;
                    frozen |= is_frozen(f, p);
                    apart |= m.has(Mem::APART);
                }
                Inst::Store(.., m) | Inst::MaskStore(.., m) => {
                    accesses += 1;
                    stores = true;
                    apart |= m.has(Mem::APART);
                }
                _ => {}
            }
        }
    }
    if !stores || accesses < 2 || noalias.is_empty() && !frozen && !apart {
        return;
    }
    let fresh = f.alias.iter().map(|a| a.domain + 1).max().unwrap_or(0);
    let mut made: Vec<((AliasId, u32, u32, u32), AliasId)> = vec![];
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let (p, m, write) = match f.insts[i].op {
                Inst::Load(_, p, _, m) | Inst::MaskLoad(_, _, p, _, m) if !m.has(Mem::AHEAD) => (p, m, false),
                Inst::Store(_, p, _, m) | Inst::MaskStore(_, _, p, _, m) => (p, m, true),
                _ => continue,
            };
            const NONE: u32 = u32::MAX;
            let owner = match ptrs.root(p) {
                _ if noalias.is_empty() => NONE,
                Root::Param(k) if noalias.contains(&k) => k,
                Root::Unknown if !settled => NONE,
                _ => f.sig.params.len() as u32,
            };
            let access = match (write, is_frozen(f, p)) {
                _ if !frozen => NONE,
                (true, _) => 1,
                (false, true) => 0,
                (false, false) => NONE,
            };
            let side = match m.has(Mem::APART) {
                true => 0,
                false if apart && ptrs.is_context(ptrs.root(p)) => 1,
                false => NONE,
            };
            let key = (m.alias, owner, access, side);
            let id = match made.iter().find(|e| e.0 == key) {
                Some(e) => e.1,
                None => {
                    let mut id = m.alias;
                    for (domain, class) in [(fresh, owner), (fresh + 1, access), (fresh + 2, side)] {
                        if class != NONE {
                            let owned = domain == fresh && f.sig.params.get(class as usize).is_some_and(|p| !p.has(Param::READONLY));
                            id = f.alias.push(AliasClass { domain, class, depth: 0, parent: id, owned, mapped: false });
                        }
                    }
                    made.push((key, id));
                    id
                }
            };
            if let Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = &mut f.insts[i].op {
                m.alias = id;
            }
        }
    }
}
