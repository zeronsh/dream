use crate::alias::{Pointers, Root};
use crate::edit::rename;
use super::graph::{GLOBAL, Links, Order};
use crate::pm::ModCx;
use crate::summary::{Summary, Touch, Within};
use dream_base::{BitSet, FxHashMap, List, Span, par};
use dream_cpu::Arch;
use dream_ir::cfg::Cfg;
use dream_ir::claims::Claims;
use dream_ir::*;

const MAX_CELLS: usize = 4;
const MAX_CELLS_OF_CONTEXT: usize = 2;
const MAX_WHOLE: u32 = 16;
const MAX_CELLS_WITH_FLOATS: usize = 6;
const MAX_WHOLE_WITH_FLOATS: u32 = 8 * MAX_CELLS_WITH_FLOATS as u32;
const MAX_REGISTER_PARAMS: usize = 8;
const MAX_REGISTER_RETS: usize = 6;

#[derive(Clone, Copy, PartialEq, Debug)]
enum Seen {
    Never,
    Always(Inst),
    Varies,
}
impl Seen {
    fn add(&mut self, op: Option<Inst>) {
        *self = match (*self, op) {
            (Seen::Never, Some(k)) => Seen::Always(k),
            (Seen::Always(a), Some(b)) if a == b => Seen::Always(a),
            _ => Seen::Varies,
        };
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Cell {
    off: i32,
    ty: Type,
    align_log2: u8,
    written: bool,
    given: bool,
}
impl Cell {
    fn bytes(&self) -> u64 {
        bytes_at(self.off as i64, self.ty.bytes() as i64)
    }
}
fn bytes_at(at: i64, len: i64) -> u64 {
    if len <= 0 { 0 } else { (!0u64 >> (64 - len.min(64))).checked_shl(at as u32).unwrap_or(0) }
}

#[derive(Clone, PartialEq, Debug)]
enum Fate {
    Keep,
    Drop,
    Leaf(Inst),
    Cells(Vec<Cell>),
}

#[derive(Clone, PartialEq, Debug)]
enum Ret {
    Keep,
    Drop,
    Leaf(Inst),
}

#[derive(Clone, PartialEq)]
pub struct Change {
    params: Vec<Fate>,
    rets: Vec<Ret>,
    outs: Vec<(usize, Cell)>,
    sig: Sig,
}

#[derive(Clone, PartialEq)]
pub struct Scan {
    sites: Vec<(FuncId, Vec<Option<Inst>>, u64, bool)>,
    shows: Vec<u64>,
    lost: u64,
    dead: u64,
    cells: Vec<(usize, Vec<Cell>)>,
    rets: Vec<Seen>,
    tail_calls: bool,
}

fn leaf(f: &Function, v: Value) -> Option<Inst> {
    f.def_inst(v).filter(|op| matches!(op, Inst::Iconst(..) | Inst::Fconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_)))
}

pub fn scan(cx: &ModCx, id: FuncId, f: &Function) -> Scan {
    let mut used = BitSet::new(f.values.len());
    let entry = &f.blocks[Function::ENTRY].params;
    let own = |c: Callee| c == Callee::Func(id);
    let mut out = Scan { sites: vec![], shows: vec![], lost: 0, dead: 0, cells: vec![], rets: vec![Seen::Never; f.sig.rets.len()], tail_calls: false };
    let claims = if entry.is_empty() { Claims::default() } else { Claims::of(f) };
    for (b, bd) in f.blocks.iter_enumerated() {
        for i in claims.work(f, b) {
            match f.insts[i].op {
                Inst::Call(c, l) if own(c) => f.vals[l].iter().enumerate().filter(|(k, v)| entry[*k] != **v).for_each(|(_, v)| {
                    used.insert(v.0 as usize);
                }),
                Inst::FuncAddr(_) => {}
                op => f.operands(&op, |v| {
                    used.insert(v.0 as usize);
                }),
            }
        }
        f.term_operands(&bd.term, |v| {
            used.insert(v.0 as usize);
        });
        match bd.term {
            Term::Ret(l) => f.vals[l].iter().zip(&mut out.rets).for_each(|(v, s)| s.add(leaf(f, *v))),
            Term::TailCall(..) => out.tail_calls = true,
            _ => {}
        }
    }
    for (k, v) in entry.iter().enumerate().take(64) {
        out.dead |= (!used.contains(v.0 as usize) as u64) << k;
    }
    let mut site = |c: Callee, args: List<Value>, kept: u64, tail: bool| {
        if let Callee::Func(g) = c {
            let is_shown = |(k, v): (usize, &Value)| !(own(c) && entry[k] == *v) && f.ty(*v).is_ptr() && !is_in_own_slot(f, *v);
            let shown = if cx.opts.traps_return { f.vals[args].iter().enumerate().take(64).filter(|a| is_shown(*a)).fold(0, |m, (k, _)| m | 1 << k) } else { 0 };
            let args = f.vals[args].iter().enumerate().map(|(k, v)| if own(c) && entry[k] == *v { Some(Inst::Nop) } else { leaf(f, *v) });
            out.sites.push((g, args.collect(), kept, tail));
            out.shows.push(shown);
        }
    };
    for bd in f.blocks.iter() {
        for &i in &bd.insts {
            if let Inst::Call(c, l) = f.insts[i].op {
                let kept = f.insts[i].results().enumerate().fold(0u64, |m, (k, v)| m | (used.contains(v.0 as usize) as u64) << k.min(63));
                site(c, l, kept, false);
            }
        }
        match bd.term {
            Term::Invoke { callee, args, ok, .. } => {
                let kept = f.blocks[ok.block].params.iter().enumerate().fold(0u64, |m, (k, v)| m | (used.contains(v.0 as usize) as u64) << k.min(63));
                site(callee, args, kept, false);
            }
            Term::TailCall(c, l) => site(c, l, u64::MAX, true),
            _ => {}
        }
    }
    out.cells = promotable(cx, id, f);
    if cx.opts.traps_return && out.cells.iter().any(|(_, cells)| cells.iter().any(|c| c.written)) {
        out.lost = written_before_a_trap(cx, f);
    }
    out
}

fn is_in_own_slot(f: &Function, mut p: Value) -> bool {
    while let Some(Inst::Addr { base, .. }) = f.def_inst(p) {
        p = base;
    }
    matches!(f.def_inst(p), Some(Inst::SlotAddr(..)))
}

fn written_before_a_trap(cx: &ModCx, f: &Function) -> u64 {
    let cfg = Cfg::compute(f);
    let ptrs = Pointers::compute(f, &cfg, cx);
    let mut out = vec![0u64; f.blocks.len()];
    let mut lost = 0;
    loop {
        let mut changed = false;
        for &b in &cfg.rpo {
            let mut written = cfg.preds[b].iter().fold(0, |all, p| all | out[p.0 as usize]);
            for i in &f.blocks[b].insts {
                match f.insts[*i].op {
                    Inst::Store(_, p, ..) | Inst::MaskStore(_, _, p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) | Inst::MemSet(p, ..) => {
                        written |= if let Root::Param(k @ 0..64) = ptrs.root(p) { 1 << k } else { 0 };
                    }
                    Inst::Call(c, _) if cx.may_trap(c) => lost |= written,
                    op if op.may_trap() => lost |= written,
                    _ => {}
                }
            }
            match f.blocks[b].term {
                Term::Trap(_) => lost |= written,
                Term::Invoke { callee, .. } | Term::TailCall(callee, _) if cx.may_trap(callee) => lost |= written,
                _ => {}
            }
            changed |= std::mem::replace(&mut out[b.0 as usize], written) != written;
        }
        if !changed {
            return lost;
        }
    }
}

fn words(p: &Param, written: bool, uses: &[Use]) -> Option<Vec<Cell>> {
    let alone = |u: &&Use| u.ty.is_some_and(|t| t.is_float() && !t.is_vector()) && uses.iter().all(|x| if x.ty.is_some() { (x.at, x.ty) == (u.at, u.ty) || x.bytes & u.bytes == 0 } else { x.bytes & u.bytes == 0 || x.bytes & u.bytes == u.bytes });
    let mut floats: Vec<&Use> = uses.iter().filter(alone).collect();
    floats.sort_by_key(|u| u.at);
    floats.dedup_by_key(|u| u.at);
    if floats.is_empty() && p.deref > MAX_WHOLE {
        return None;
    }
    let mut floats = floats.into_iter().peekable();
    let mut cells = vec![];
    let mut off = 0;
    while off < p.deref {
        let ty = match floats.next_if(|u| u.at as u32 == off) {
            Some(u) => u.ty.unwrap(),
            None => {
                let room = floats.peek().map_or(p.deref, |u| u.at as u32) - off;
                let used = uses.iter().fold(0, |all, u| all | u.bytes) >> off;
                let most = room.ilog2().min(off.trailing_zeros()).min(3);
                Type::int_of_bytes(1 << (0..most).find(|k| used & bytes_at(1 << k, (1 << most) - (1 << k)) == 0).unwrap_or(most))
            }
        };
        let align_log2 = (p.align_log2 as u32).min(if off == 0 { 6 } else { off.trailing_zeros() }) as u8;
        let cell = Cell { off: off as i32, ty, align_log2, written, given: true };
        if uses.iter().any(|u| u.bytes & cell.bytes() != 0) {
            cells.push(cell);
        }
        off += ty.bytes();
    }
    (cells.len() <= MAX_CELLS_WITH_FLOATS).then_some(cells)
}

#[derive(Clone, Copy)]
struct Use {
    param: usize,
    bytes: u64,
    written: bool,
    at: i32,
    ty: Option<Type>,
}
fn given(f: &Function, cfg: &Cfg, uses: &[Vec<Use>], param: usize) -> u64 {
    let step = |b: Block, mut set: u64, mut read: Option<&mut u64>| {
        for u in uses[b.0 as usize].iter().filter(|u| u.param == param) {
            match (u.written, &mut read) {
                (true, _) => set |= u.bytes,
                (false, Some(read)) => **read |= u.bytes & !set,
                _ => {}
            }
        }
        set
    };
    let mut out = vec![!0u64; f.blocks.len()];
    let before = |out: &[u64], b: Block| if b == Function::ENTRY { 0 } else { cfg.preds[b].iter().fold(!0, |all, p| all & out[p.0 as usize]) };
    loop {
        let mut changed = false;
        for &b in &cfg.rpo {
            let now = step(b, before(&out, b), None);
            changed |= std::mem::replace(&mut out[b.0 as usize], now) != now;
        }
        if !changed {
            break;
        }
    }
    let mut read = 0;
    for &b in &cfg.rpo {
        step(b, before(&out, b), Some(&mut read));
        if matches!(f.blocks[b].term, Term::Ret(_) | Term::Fail(_) | Term::TailCall(..)) {
            read |= !out[b.0 as usize];
        }
    }
    read
}

fn promotable(cx: &ModCx, id: FuncId, f: &Function) -> Vec<(usize, Vec<Cell>)> {
    let wanted = |p: &Param| p.ty.is_ptr() && p.deref > 0 && p.flags & (Param::NOALIAS | Param::READONLY) != 0 && (!p.has(Param::CTX) || p.has(Param::READONLY));
    if !f.sig.params.iter().any(wanted) {
        return vec![];
    }
    let cfg = Cfg::compute(f);
    let ptrs = Pointers::compute(f, &cfg, cx);
    let mut found: Vec<Option<Vec<Cell>>> = f.sig.params.iter().map(|p| wanted(p).then(Vec::new)).collect();
    let mut whole: Vec<Option<bool>> = f.sig.params.iter().map(|p| (wanted(p) && p.deref <= MAX_WHOLE_WITH_FLOATS).then_some(false)).collect();
    let mut uses: Vec<Vec<Use>> = vec![vec![]; f.blocks.len()];
    let entry = &f.blocks[Function::ENTRY].params;
    let handed_on = |args: List<Value>| {
        let same = |(k, v): (usize, &Value)| entry[k] != *v || !f.sig.params[k].has(Param::READONLY);
        f.vals[args].iter().copied().enumerate().filter(move |(k, v)| same((*k, v))).map(|(_, v)| v)
    };
    for (bd, uses) in f.blocks.iter().zip(&mut uses) {
        for (pos, &i) in bd.insts.iter().enumerate() {
            let op = f.insts[i].op;
            let mut seen = |v: Value, access: Option<(Value, bool)>| {
                let Root::Param(k) = ptrs.root(v) else { return };
                let (k, p) = (k as usize, &f.sig.params[k as usize]);
                found[k] = None;
                let inside = access.is_some_and(|(len, written)| (!written || p.has(Param::NOALIAS)) && ptrs.offset(v).zip(f.as_iconst(len)).is_some_and(|(at, len)| at >= 0 && len >= 0 && at.checked_add(len).is_some_and(|end| end <= p.deref as i64)));
                whole[k] = whole[k].filter(|_| inside).map(|w| w || access.is_some_and(|a| a.1));
                if inside && let Some((len, written)) = access {
                    uses.push(Use { param: k, bytes: bytes_at(ptrs.offset(v).unwrap(), f.as_iconst(len).unwrap()), written, at: ptrs.offset(v).unwrap() as i32, ty: None });
                }
            };
            let (p, off, ty, m, written) = match op {
                Inst::Load(ty, p, off, m) => (p, off, ty, m, false),
                Inst::Store(v, p, off, m) => {
                    seen(v, None);
                    (p, off, f.ty(v), m, true)
                }
                Inst::Addr { .. } => continue,
                Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                    seen(s, Some((n, false)).filter(|_| !crate::held::copies_what_others_change(f, bd.insts.get(pos + 1))));
                    seen(d, Some((n, true)));
                    continue;
                }
                Inst::MemSet(d, _, n, _) => {
                    seen(d, Some((n, true)));
                    continue;
                }
                Inst::Call(Callee::Func(g), args) if g == id => {
                    handed_on(args).for_each(|v| seen(v, None));
                    continue;
                }
                _ => {
                    f.operands(&op, |v| seen(v, None));
                    continue;
                }
            };
            let ty = if ty.scalar() == Type::B1 { Type::I8.vec(ty.lanes()) } else { ty };
            let Root::Param(k) = ptrs.root(p) else { continue };
            let k = k as usize;
            let at = ptrs.offset(p).map(|o| o + off as i64);
            whole[k] = whole[k].filter(|_| at.is_some_and(|o| o >= 0 && o + ty.bytes() as i64 <= f.sig.params[k].deref as i64) && !m.has(Mem::VOLATILE | Mem::ONCE) && (!written || f.sig.params[k].has(Param::NOALIAS))).map(|w| w || written);
            if let Some(at) = at.filter(|at| *at >= 0) {
                uses.push(Use { param: k, bytes: bytes_at(at, ty.bytes() as i64), written, at: at.min(i32::MAX as i64) as i32, ty: Some(ty) });
            }
            let Some(cells) = &mut found[k] else { continue };
            let sig = &f.sig.params[k];
            let fits = ty.bytes() <= Type::MAX_PASSED_BYTES && at.is_some_and(|o| o >= 0 && o + ty.bytes() as i64 <= sig.deref as i64) && !m.has(Mem::VOLATILE | Mem::ONCE) && (!written || sig.has(Param::NOALIAS));
            let clash = |c: &Cell| at.is_some_and(|o| (c.off as i64, c.ty) != (o, ty) && o < c.off as i64 + c.ty.bytes() as i64 && (c.off as i64) < o + ty.bytes() as i64);
            if !fits || cells.iter().any(clash) {
                found[k] = None;
                continue;
            }
            let off = at.unwrap() as i32;
            if let Some(c) = cells.iter_mut().find(|c| c.off == off) {
                c.written |= written;
            } else if cells.len() < MAX_CELLS || cells.len() < MAX_CELLS_WITH_FLOATS && ty.is_float() && cells.iter().filter(|c| !c.ty.is_float()).count() < MAX_CELLS {
                let align_log2 = (sig.align_log2 as u32).min(if off == 0 { 6 } else { off.trailing_zeros() }) as u8;
                cells.push(Cell { off, ty, align_log2, written, given: true });
            } else {
                found[k] = None;
            }
        }
        let mut leaves = |v: Value| {
            if let Root::Param(k) = ptrs.root(v) {
                found[k as usize] = None;
                whole[k as usize] = None;
            }
        };
        match bd.term {
            Term::Invoke { callee: Callee::Func(g), args, ok, err } if g == id => {
                handed_on(args).for_each(&mut leaves);
                [ok, err].into_iter().for_each(|t| f.vals[t.args].iter().copied().for_each(&mut leaves));
            }
            Term::TailCall(Callee::Func(g), args) if g == id => handed_on(args).for_each(leaves),
            _ => f.term_operands(&bd.term, leaves),
        }
    }
    for (k, ((cells, whole), p)) in found.iter_mut().zip(&whole).zip(&f.sig.params).enumerate() {
        let crosses = |c: &Cell| c.ty.bytes() <= 8 && c.off as u32 / 8 != (c.off as u32 + c.ty.bytes() - 1) / 8;
        if cells.as_ref().is_none_or(|cells| cells.iter().any(crosses))
            && let Some(written) = *whole
        {
            let mut uses: Vec<Use> = uses.iter().flatten().filter(|u| u.param == k).copied().collect();
            for (at, ty) in p.known_floats() {
                let bytes = bytes_at(at as i64, ty.bytes() as i64);
                if uses.iter().any(|u| u.ty.is_none() && u.bytes & bytes == bytes) && uses.iter().all(|u| u.ty.is_none() || u.bytes & bytes == 0) {
                    uses.push(Use { param: k, bytes, written: false, at: at as i32, ty: Some(ty) });
                }
            }
            *cells = words(p, written, &uses);
        }
    }
    for (k, cells) in found.iter_mut().enumerate() {
        if let Some(cells) = cells.as_mut().filter(|cells| cells.iter().any(|c| c.written))
            && f.sig.params[k].deref <= 64
        {
            let read = given(f, &cfg, &uses, k);
            cells.iter_mut().for_each(|c| c.given = !c.written || c.bytes() & read != 0);
        }
    }
    let sorted = |mut c: Vec<Cell>| {
        c.sort_by_key(|c| c.off);
        c
    };
    found.into_iter().enumerate().filter_map(|(k, c)| c.filter(|c| !c.is_empty()).map(|c| (k, sorted(c)))).collect()
}

impl Scan {
    pub fn called(&self) -> impl Iterator<Item = FuncId> {
        self.sites.iter().map(|s| s.0)
    }
}

pub fn open<'l>(m: &Module, order: Option<&Order>, links: impl Fn(FuncId) -> Option<Links<'l>>) -> Vec<bool> {
    let mut open = vec![false; m.decls.len()];
    let mut closed: Vec<u32> = vec![];
    for (f, d) in m.decls.iter_enumerated() {
        let Some(Links { refs, calls, .. }) = links(f) else { continue };
        open[f.0 as usize] = !d.attrs.export && m.entry != Some(f) && !d.attrs.task_entry && !d.attrs.own_stack && d.attrs.block.is_none() && d.sig.conv.is_own();
        closed.extend(refs.iter().filter(|r| **r < GLOBAL));
        if d.sig.conv == Conv::Interrupt {
            closed.extend(calls);
        }
    }
    closed.into_iter().for_each(|f| open[f as usize] = false);
    let mut close = |g: &Global| {
        for (_, s, _) in &g.relocs {
            if let Sym::Func(f) = s {
                open[f.0 as usize] = false;
            }
        }
    };
    match order {
        Some(o) => o.globals.iter().for_each(|g| close(&m.globals[*g])),
        None => m.globals.iter().for_each(close),
    }
    open
}

pub fn plan<'l, 's>(m: &Module, arch: Arch, open: &[bool], scan: impl Fn(usize) -> Option<&'s Scan> + Sync, calls: impl Fn(usize) -> &'l [u32], which: &[u32]) -> Vec<Option<Change>> {
    let n = open.len();
    let all = which.len() == n;
    let mut asked = BitSet::new(n);
    which.iter().filter(|g| open[**g as usize]).for_each(|g| _ = asked.insert(*g as usize));
    let wanted = |g: usize| asked.contains(g);
    let mut args: Vec<Vec<Seen>> = vec![vec![]; n];
    which.iter().map(|g| *g as usize).filter(|g| wanted(*g)).for_each(|g| args[g] = vec![Seen::Never; m.decls.raw[g].sig.params.len()]);
    let mut kept = vec![0u64; n];
    let mut tail = vec![false; n];
    let mut called = vec![false; n];
    let mut shown = vec![0u64; n];
    let looked_into = (0..n).filter(|i| all || calls(*i).iter().any(|g| wanted(*g as usize)));
    for ((g, a, k, t), shows) in looked_into.filter_map(&scan).flat_map(|s| s.sites.iter().zip(&s.shows)) {
        let g = g.0 as usize;
        if wanted(g) {
            for (seen, op) in args[g].iter_mut().zip(a) {
                if *op != Some(Inst::Nop) {
                    seen.add(*op);
                }
            }
            kept[g] |= k;
            tail[g] |= t;
            called[g] = true;
            shown[g] |= shows;
        }
    }
    let decide = |i: usize| {
        if !open[i] || !called[i] || m.decls.raw[i].attrs.grows != 0 {
            return None;
        }
        let s = scan(i)?;
        let old = &m.decls.raw[i].sig;
        let mut params: Vec<Fate> = vec![Fate::Keep; old.params.len()];
        let mut rets: Vec<Ret> = vec![Ret::Keep; old.rets.len()];
        for (k, p) in old.params.iter().enumerate() {
            if p.has(Param::CTX) {
                continue;
            }
            if k < 64 && s.dead >> k & 1 != 0 {
                params[k] = Fate::Drop;
            } else if let Seen::Always(op) = args[i][k] {
                params[k] = Fate::Leaf(op);
            }
        }
        let fixed = tail[i] || s.tail_calls;
        if !fixed {
            for k in 0..rets.len().min(63) {
                if kept[i] >> k & 1 == 0 {
                    rets[k] = Ret::Drop;
                } else if let Seen::Always(op) = s.rets[k] {
                    rets[k] = Ret::Leaf(op);
                }
            }
        }
        let mut outs = vec![];
        let mut width = params.iter().zip(&old.params).fold([0; 2], |mut n, (fate, p)| {
            n[p.ty.is_float() as usize] += (*fate == Fate::Keep) as usize;
            n
        });
        let mut out_width = rets.iter().filter(|r| **r == Ret::Keep).count();
        for (k, cells) in s.cells.iter().filter(|_| old.conv == Conv::Dream) {
            let written = cells.iter().filter(|c| c.written).count();
            let mut wider = width;
            wider[0] -= (params[*k] == Fate::Keep) as usize;
            cells.iter().filter(|c| c.given).for_each(|c| wider[c.ty.is_float() as usize] += 1);
            if *k >= 64 && written > 0 || old.params[*k].has(Param::CTX) && cells.len() > MAX_CELLS_OF_CONTEXT || params[*k] != Fate::Keep || wider.into_iter().any(|n| n > MAX_REGISTER_PARAMS) || out_width.max(old.errs.as_ref().map_or(0, |e| e.len() + outs.len())) + written > MAX_REGISTER_RETS || written > 0 && (fixed || (s.lost & shown[i]) >> k & 1 != 0) {
                continue;
            }
            width = wider;
            out_width += written;
            outs.extend(cells.iter().filter(|c| c.written).map(|c| (*k, *c)));
            params[*k] = Fate::Cells(cells.clone());
        }
        if params.iter().all(|p| *p == Fate::Keep) && rets.iter().all(|r| *r == Ret::Keep) {
            return None;
        }
        let own = old.rets.iter().zip(&rets).any(|(ty, r)| *r == Ret::Keep && ty.is_gpr());
        if arch == Arch::X64 && !own && outs.len() > 1 && outs.iter().all(|o| o.1.ty.is_gpr()) {
            outs.rotate_right(1);
        }
        let mut sig = Sig { params: vec![], rets: vec![], errs: old.errs.clone(), conv: old.conv };
        for (p, fate) in old.params.iter().zip(&params) {
            match fate {
                Fate::Keep => sig.params.push(*p),
                Fate::Cells(c) => sig.params.extend(c.iter().filter(|c| c.given).map(|c| Param::new(c.ty))),
                Fate::Drop | Fate::Leaf(_) => {}
            }
        }
        sig.rets = old.rets.iter().zip(&rets).filter(|r| *r.1 == Ret::Keep).map(|r| *r.0).collect();
        sig.rets.extend(outs.iter().map(|o| o.1.ty));
        if let Some(e) = &mut sig.errs {
            e.extend(outs.iter().map(|o| o.1.ty));
        }
        Some(Change { params, rets, outs, sig })
    };
    par::par_map(which.len(), 16, |k| decide(which[k] as usize))
}

pub fn adjust(s: &Summary, c: &Change) -> Summary {
    let remap = |mask: u64, in_pieces: u64| {
        let (mut out, mut at) = (0u64, 0u32);
        for (k, p) in c.params.iter().enumerate() {
            match p {
                Fate::Keep => {
                    if k >= 64 || mask >> k & 1 != 0 {
                        out |= 1u64.checked_shl(at).unwrap_or(0);
                    }
                    at += 1;
                }
                Fate::Cells(c) => {
                    for _ in c.iter().filter(|c| c.given) {
                        out |= in_pieces.checked_shl(at).unwrap_or(0);
                        at += 1;
                    }
                }
                _ => {}
            }
        }
        out
    };
    let touch = |t: Touch| match t {
        Touch::Params(m) if remap(m, 0) == 0 && !c.params.iter().any(|p| matches!(p, Fate::Leaf(_))) => Touch::Nothing,
        Touch::Params(_) if c.params.iter().any(|p| matches!(p, Fate::Leaf(_))) => Touch::Anything,
        Touch::Params(m) => Touch::Params(remap(m, 0)),
        t => t,
    };
    let mut within = vec![];
    for (k, p) in c.params.iter().enumerate() {
        match p {
            Fate::Keep => within.push(s.within.of(k)),
            Fate::Cells(c) => within.extend(c.iter().filter(|c| c.given).map(|_| None)),
            Fate::Drop | Fate::Leaf(_) => {}
        }
    }
    Summary { reads: touch(s.reads), writes: touch(s.writes), within: Within::new(within), captures: remap(s.captures, 1), ..s.clone() }
}

struct Edit<'a> {
    f: &'a mut Function,
    repl: FxHashMap<Value, Value>,
    front: Vec<InstId>,
}
impl Edit<'_> {
    fn one(&mut self, op: Inst, ty: Type, span: Span, to: &mut Vec<InstId>) -> Value {
        let i = self.f.make_inst(op, &[ty], span);
        to.push(i);
        self.f.insts[i].first
    }
    fn leaf(&mut self, op: Inst) -> Value {
        let ty = match op {
            Inst::Iconst(ty, _) | Inst::Fconst(ty, _) => ty,
            _ => self.f.pointer(),
        };
        let i = self.f.make_inst(op, &[ty], Span::NONE);
        self.front.push(i);
        self.f.insts[i].first
    }
    fn zero(&mut self, ty: Type) -> Value {
        if ty.is_vector() {
            let c = self.f.consts.push(vec![0u8; ty.bytes() as usize].into());
            let i = self.f.make_inst(Inst::Vconst(ty, c), &[ty], Span::NONE);
            self.front.push(i);
            return self.f.insts[i].first;
        }
        match ty {
            Type::F32 | Type::F64 => self.leaf(Inst::Fconst(ty, 0)),
            Type::PTR | Type::PTR32 => {
                let zero = self.leaf(Inst::Iconst(Type::I64, 0));
                let i = self.f.make_inst(Inst::Cast(CastOp::IntToPtr, ty, zero), &[ty], Span::NONE);
                self.front.push(i);
                self.f.insts[i].first
            }
            _ => self.leaf(Inst::Iconst(ty, 0)),
        }
    }
    fn mem(c: &Cell) -> Mem {
        Mem { align_log2: c.align_log2, flags: 0, alias: AliasId::NONE }
    }
    fn args(&mut self, args: List<Value>, c: &Change, span: Span, out: &mut Vec<InstId>) -> List<Value> {
        let old = self.f.vals[args].to_vec();
        let mut new = vec![];
        for (v, fate) in old.into_iter().zip(&c.params) {
            match fate {
                Fate::Keep => new.push(v),
                Fate::Cells(cells) => {
                    for cell in cells.iter().filter(|c| c.given) {
                        let x = self.one(Inst::Load(cell.ty, v, cell.off, Self::mem(cell)), cell.ty, span, out);
                        new.push(x);
                    }
                }
                Fate::Drop | Fate::Leaf(_) => {}
            }
        }
        self.f.vals.extend(new)
    }
    fn write_back(&mut self, old_args: &[Value], values: &[Value], c: &Change, span: Span, out: &mut Vec<InstId>) {
        for ((k, cell), v) in c.outs.iter().zip(values) {
            let i = self.f.make_inst(Inst::Store(*v, old_args[*k], cell.off, Self::mem(cell)), &[], span);
            out.push(i);
        }
    }

    fn aligned_in_slot(&self, mut p: Value, off: i32) -> Option<u8> {
        let mut holds = off.trailing_zeros();
        while let Some(Inst::Addr { base, index, scale, disp }) = self.f.def_inst(p) {
            holds = holds.min(disp.trailing_zeros());
            if index.is_some() {
                holds = holds.min(scale.trailing_zeros());
            }
            p = base;
        }
        let Some(Inst::SlotAddr(slot, _)) = self.f.def_inst(*self.repl.get(&p)?) else { return None };
        Some(holds.min(self.f.slots[slot].align_log2 as u32) as u8)
    }

    fn own(&mut self, c: &Change) {
        let entry = Function::ENTRY;
        let old = std::mem::take(&mut self.f.blocks[entry].params);
        let mut slots: Vec<Option<Slot>> = vec![None; old.len()];
        let mut inits = vec![];
        for (k, (p, fate)) in old.into_iter().zip(&c.params).enumerate() {
            match fate {
                Fate::Keep => {
                    self.f.values[p].def = Def::Param(entry, self.f.blocks[entry].params.len() as u32);
                    self.f.blocks[entry].params.push(p);
                }
                Fate::Drop => {}
                Fate::Leaf(op) => {
                    let v = self.leaf(*op);
                    self.repl.insert(p, v);
                }
                Fate::Cells(cells) => {
                    let param = self.f.sig.params[k];
                    let slot = self.f.slots.push(SlotData { size: param.deref, align_log2: param.align_log2, lent: false });
                    slots[k] = Some(slot);
                    let at = self.leaf(Inst::SlotAddr(slot, 0));
                    self.repl.insert(p, at);
                    for cell in cells.iter().filter(|c| c.given) {
                        let v = self.f.add_param(entry, cell.ty);
                        inits.push(self.f.make_inst(Inst::Store(v, at, cell.off, Self::mem(cell)), &[], Span::NONE));
                    }
                }
            }
        }
        if slots.iter().any(|s| s.is_some()) {
            for k in self.f.insts.ids() {
                let (places, off) = match self.f.insts[k].op {
                    Inst::Load(_, p, off, _) | Inst::Store(_, p, off, _) => ([p, p], off),
                    Inst::MemCopy(d, s, ..) | Inst::MemMove(d, s, ..) => ([d, s], 0),
                    Inst::MemSet(d, ..) => ([d, d], 0),
                    _ => continue,
                };
                let holds = places.into_iter().filter_map(|p| self.aligned_in_slot(p, off)).min();
                let Some(holds) = holds else { continue };
                match &mut self.f.insts[k].op {
                    Inst::Load(.., m) => {
                        m.flags &= !Mem::INVARIANT;
                        m.align_log2 = m.align_log2.min(holds);
                    }
                    Inst::Store(.., Mem { align_log2, .. }) | Inst::MemCopy(.., align_log2) | Inst::MemMove(.., align_log2) | Inst::MemSet(.., align_log2) => *align_log2 = (*align_log2).min(holds),
                    _ => unreachable!(),
                }
            }
        }
        for b in self.f.blocks.ids() {
            let (l, failed) = match self.f.blocks[b].term {
                Term::Ret(l) => (l, false),
                Term::Fail(l) => (l, true),
                _ => continue,
            };
            let mut vals: Vec<Value> = self.f.vals[l].to_vec();
            if !failed {
                let mut k = 0;
                vals.retain(|_| {
                    k += 1;
                    c.rets[k - 1] == Ret::Keep
                });
            }
            let span = self.f.blocks[b].term_span;
            let mut out = std::mem::take(&mut self.f.blocks[b].insts);
            for (k, cell) in &c.outs {
                let at = self.one(Inst::SlotAddr(slots[*k].unwrap(), 0), self.f.pointer(), span, &mut out);
                vals.push(self.one(Inst::Load(cell.ty, at, cell.off, Self::mem(cell)), cell.ty, span, &mut out));
            }
            let l = self.f.vals.extend(vals);
            self.f.blocks[b].insts = out;
            self.f.blocks[b].term = if failed { Term::Fail(l) } else { Term::Ret(l) };
        }
        self.f.sig = c.sig.clone();
        self.front.extend(inits);
    }

    fn results(&mut self, old: &[Value], new: &[Value], c: &Change) -> Vec<Value> {
        let mut at = 0;
        let mut out = vec![];
        for (v, r) in old.iter().zip(&c.rets) {
            out.push(match r {
                Ret::Keep => {
                    at += 1;
                    new[at - 1]
                }
                Ret::Leaf(op) => self.leaf(*op),
                Ret::Drop => self.zero(self.f.ty(*v)),
            });
        }
        out
    }

    fn sites(&mut self, changes: &[Option<&Change>]) {
        for b in self.f.blocks.ids() {
            let hit = |f: &Function, i: InstId| matches!(f.insts[i].op, Inst::Call(Callee::Func(g), _) if changes[g.0 as usize].is_some());
            if self.f.blocks[b].insts.iter().any(|i| hit(self.f, *i)) {
                let insts = std::mem::take(&mut self.f.blocks[b].insts);
                let mut out = Vec::with_capacity(insts.len() + 8);
                for i in insts {
                    if !hit(self.f, i) {
                        out.push(i);
                        continue;
                    }
                    let Inst::Call(callee @ Callee::Func(g), args) = self.f.insts[i].op else { unreachable!() };
                    let c = changes[g.0 as usize].unwrap();
                    let span = self.f.spans[i];
                    let old_args = self.f.vals[args].to_vec();
                    let new_args = self.args(args, c, span, &mut out);
                    let call = self.f.make_inst(Inst::Call(callee, new_args), &c.sig.rets, span);
                    out.push(call);
                    let new: Vec<Value> = self.f.insts[call].results().collect();
                    let old: Vec<Value> = self.f.insts[i].results().collect();
                    let results = self.results(&old, &new, c);
                    self.repl.extend(old.into_iter().zip(results));
                    let kept = c.rets.iter().filter(|r| **r == Ret::Keep).count();
                    self.write_back(&old_args, &new[kept..], c, span, &mut out);
                }
                self.f.blocks[b].insts = out;
            }
            match self.f.blocks[b].term {
                Term::Invoke { callee: callee @ Callee::Func(g), args, ok, err } => {
                    let Some(c) = changes[g.0 as usize] else { continue };
                    let span = self.f.blocks[b].term_span;
                    let old_args = self.f.vals[args].to_vec();
                    let mut out = std::mem::take(&mut self.f.blocks[b].insts);
                    let args = self.args(args, c, span, &mut out);
                    self.f.blocks[b].insts = out;
                    let ok = self.landing(b, ok, c, &old_args, false);
                    let err = if c.outs.is_empty() { err } else { self.landing(b, err, c, &old_args, true) };
                    self.f.blocks[b].term = Term::Invoke { callee, args, ok, err };
                }
                Term::TailCall(callee @ Callee::Func(g), args) => {
                    let Some(c) = changes[g.0 as usize] else { continue };
                    let span = self.f.blocks[b].term_span;
                    let mut out = std::mem::take(&mut self.f.blocks[b].insts);
                    let args = self.args(args, c, span, &mut out);
                    self.f.blocks[b].insts = out;
                    self.f.blocks[b].term = Term::TailCall(callee, args);
                }
                _ => {}
            }
        }
    }

    fn landing(&mut self, from: Block, t: Target, c: &Change, old_args: &[Value], failed: bool) -> Target {
        let span = self.f.blocks[from].term_span;
        let nb = self.f.add_block();
        self.f.blocks[nb].term_span = span;
        self.f.blocks[nb].cold = self.f.blocks[t.block].cold;
        let types = if failed { c.sig.errs.clone().unwrap() } else { c.sig.rets.clone() };
        let new: Vec<Value> = types.iter().map(|ty| self.f.add_param(nb, *ty)).collect();
        let kept = new.len() - c.outs.len();
        let mut args = if failed {
            new[..kept].to_vec()
        } else {
            let old = self.f.blocks[t.block].params[..c.rets.len()].to_vec();
            self.results(&old, &new, c)
        };
        let mut out = vec![];
        self.write_back(old_args, &new[kept..], c, span, &mut out);
        self.f.blocks[nb].insts = out;
        args.extend_from_slice(&self.f.vals[t.args]);
        let args = self.f.vals.extend(args);
        self.f.blocks[nb].term = Term::Jump(Target { block: t.block, args });
        Target { block: nb, args: List::EMPTY }
    }
}

fn forget_what_is_dropped(f: &mut Function, own: Option<&Change>, changes: &[Option<&Change>]) {
    let mut gone: Vec<Value> = vec![];
    if let Some(c) = own {
        gone.extend(f.blocks[Function::ENTRY].params.iter().zip(&c.params).filter(|p| *p.1 == Fate::Drop).map(|p| *p.0));
    }
    let rets = |c: Callee| if let Callee::Func(g) = c { changes[g.0 as usize].map_or(&[][..], |c| &c.rets) } else { &[] };
    let mut drop = |values: &mut dyn Iterator<Item = Value>, c: Callee| gone.extend(values.zip(rets(c)).filter(|r| *r.1 == Ret::Drop).map(|r| r.0));
    for bd in f.blocks.iter() {
        for i in &bd.insts {
            if let Inst::Call(c, _) = f.insts[*i].op {
                drop(&mut f.insts[*i].results(), c);
            }
        }
        if let Term::Invoke { callee, ok, .. } = bd.term {
            drop(&mut f.blocks[ok.block].params.iter().copied(), callee);
        }
    }
    if !gone.is_empty() {
        Claims::about(f, &gone).forget(f);
    }
}

pub fn apply(f: &mut Function, id: FuncId, changes: &[Option<&Change>]) -> bool {
    let affected = |c: Callee| matches!(c, Callee::Func(g) if changes[g.0 as usize].is_some());
    let own = changes[id.0 as usize];
    let calls = f.blocks.iter().any(|b| {
        matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if affected(callee)) || b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(c, _) if affected(c)))
    });
    if own.is_none() && !calls {
        return false;
    }
    forget_what_is_dropped(f, own, changes);
    let mut e = Edit { f, repl: FxHashMap::default(), front: vec![] };
    if calls {
        e.sites(changes);
    }
    if let Some(c) = own {
        e.own(c);
    }
    let Edit { f, repl, mut front } = e;
    front.append(&mut f.blocks[Function::ENTRY].insts);
    f.blocks[Function::ENTRY].insts = front;
    let all: Vec<Block> = f.blocks.ids().collect();
    rename(f, &all, &repl);
    true
}

impl Change {
    pub fn sig(&self) -> &Sig {
        &self.sig
    }
    pub fn tells_itself(&self) -> bool {
        self.params.iter().any(|p| matches!(p, Fate::Leaf(_) | Fate::Cells(_)))
    }
    pub fn tells_callers(&self) -> bool {
        self.rets.iter().any(|r| matches!(r, Ret::Leaf(_)))
    }
}
