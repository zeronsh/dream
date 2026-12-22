use crate::edit::{Emitter, append_args};
use crate::pm::{Body, Change, Pass};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const PROMOTE: Pass = Pass { name: "promote", run };

const MAX_CELLS_PER_COPY: usize = 16;
const MAX_COPY: u32 = 128;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Other,
    At(Slot, i64),
    Within(Slot),
}

#[derive(Clone, Copy)]
struct Scalar {
    slot: Slot,
    lo: u32,
    ty: Type,
}
#[derive(Clone, Copy)]
struct Transfer {
    dst: Option<(Slot, u32)>,
    src: Option<(Slot, u32)>,
    len: u32,
}

#[derive(Clone, Copy, Debug)]
struct Cell {
    lo: u32,
    hi: u32,
    ty: Type,
    var: u32,
}

#[derive(Clone, Default)]
struct SlotInfo {
    blocked: bool,
    escaped: bool,
    read: bool,
    touched: bool,
    bulk: bool,
    cells: Vec<Cell>,
}

struct Promoter<'a> {
    f: &'a mut Function,
    origin: Vec<Origin>,
    slots: Vec<SlotInfo>,
    scalars: Vec<Scalar>,
    copies: Vec<Transfer>,
    var_types: Vec<Type>,
}

fn run(b: &mut Body) -> Change {
    if b.f.slots.is_empty() {
        return Change::None;
    }
    let cfg = b.cfg();
    let n = b.f.slots.len();
    let mut p = Promoter { origin: vec![Origin::Other; b.f.values.len()], slots: vec![SlotInfo::default(); n], scalars: vec![], copies: vec![], var_types: vec![], f: &mut b.f };
    p.scan(&cfg);
    if p.slots.iter().all(|s| !s.touched) {
        return Change::None;
    }
    p.partition();
    let dead_writes = p.remove_write_only(&cfg);
    if p.var_types.is_empty() {
        return Change::insts(dead_writes);
    }
    p.rewrite(&cfg);
    Change::Insts
}

impl Promoter<'_> {
    fn at(&self, v: Value) -> Origin {
        self.origin[v.0 as usize]
    }
    fn escape(&mut self, v: Value) {
        if let Origin::At(s, _) | Origin::Within(s) = self.at(v) {
            let s = &mut self.slots[s.0 as usize];
            s.escaped = true;
            s.blocked = true;
        }
    }
    fn range(&mut self, p: Value, off: i64, len: u32, read: bool) -> Option<(Slot, u32)> {
        let (s, at) = match self.at(p) {
            Origin::Other => return None,
            Origin::Within(s) => (s, None),
            Origin::At(s, o) => (s, Some(o + off)),
        };
        let size = self.f.slots[s].size as i64;
        let info = &mut self.slots[s.0 as usize];
        info.touched = true;
        info.read |= read;
        match at {
            Some(o) if o >= 0 && o + len as i64 <= size => Some((s, o as u32)),
            _ => {
                info.blocked = true;
                None
            }
        }
    }

    fn scan(&mut self, cfg: &Cfg) {
        for &b in &cfg.rpo {
            for k in 0..self.f.blocks[b].insts.len() {
                let node = self.f.insts[self.f.blocks[b].insts[k]];
                let first = node.first.0 as usize;
                match node.op {
                    Inst::SlotAddr(s, o) => self.origin[first] = Origin::At(s, o as i64),
                    Inst::Addr { base, index, disp, .. } => {
                        self.origin[first] = match self.at(base) {
                            Origin::At(s, o) if index.is_none() => Origin::At(s, o + disp as i64),
                            Origin::At(s, _) | Origin::Within(s) => Origin::Within(s),
                            Origin::Other => Origin::Other,
                        }
                    }
                    Inst::Load(_, p, _, m) if m.has(Mem::VOLATILE) => self.escape(p),
                    Inst::Store(v, p, _, m) if m.has(Mem::VOLATILE) => {
                        self.escape(p);
                        self.escape(v);
                    }
                    Inst::Load(ty, p, off, _) => {
                        if let Some((slot, lo)) = self.range(p, off as i64, ty.bytes(), true) {
                            self.scalars.push(Scalar { slot, lo, ty });
                        }
                    }
                    Inst::Store(v, p, off, _) => {
                        self.escape(v);
                        let ty = self.f.ty(v);
                        if let Some((slot, lo)) = self.range(p, off as i64, ty.bytes(), false) {
                            self.scalars.push(Scalar { slot, lo, ty });
                        }
                    }
                    Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                        let len = self.f.as_iconst(n).filter(|n| *n >= 0 && *n <= u32::MAX as i64).map(|n| n as u32);
                        let (dst, src) = (self.range(d, 0, len.unwrap_or(u32::MAX), false), self.range(s, 0, len.unwrap_or(u32::MAX), true));
                        let same = matches!((dst, src), (Some(d), Some(s)) if d.0 == s.0);
                        if same || len.is_none_or(|l| l > MAX_COPY) {
                            for (s, _) in [dst, src].into_iter().flatten() {
                                self.slots[s.0 as usize].blocked = true;
                            }
                        } else if dst.is_some() || src.is_some() {
                            self.copies.push(Transfer { dst, src, len: len.unwrap() });
                            for (s, _) in [dst, src].into_iter().flatten() {
                                self.slots[s.0 as usize].bulk = true;
                            }
                        }
                    }
                    Inst::MemSet(d, _, n, _) => {
                        let len = self.f.as_iconst(n).filter(|n| *n >= 0 && *n <= u32::MAX as i64).map_or(u32::MAX, |n| n as u32);
                        self.range(d, 0, len, false);
                        if let Origin::At(s, _) = self.at(d) {
                            self.slots[s.0 as usize].bulk = true;
                        }
                    }
                    Inst::MemEq(x, y, _) | Inst::MemCmp(x, y, _) => {
                        self.range(x, 0, u32::MAX, true);
                        self.range(y, 0, u32::MAX, true);
                    }
                    Inst::Valid(p, ..) if self.at(p) != Origin::Other => {
                        let i = self.f.blocks[b].insts[k];
                        self.f.insts[i].op = Inst::Nop;
                    }
                    op => {
                        let mut used = [Value::NONE; 8];
                        let mut n = 0;
                        self.f.operands(&op, |v| {
                            if self.at(v) != Origin::Other {
                                used[n % 8] = v;
                                n += 1;
                            }
                        });
                        if n > 8 {
                            self.slots.iter_mut().for_each(|s| {
                                s.escaped = true;
                                s.blocked = true;
                            });
                        }
                        used[..n.min(8)].iter().for_each(|v| self.escape(*v));
                    }
                }
            }
            let mut used = vec![];
            self.f.term_operands(&self.f.blocks[b].term, |v| {
                if self.at(v) != Origin::Other {
                    used.push(v);
                }
            });
            used.into_iter().for_each(|v| self.escape(v));
        }
    }

    fn partition(&mut self) {
        let mut regions: Vec<Vec<(u32, u32)>> = vec![vec![]; self.slots.len()];
        for a in &self.scalars {
            if !self.slots[a.slot.0 as usize].blocked {
                regions[a.slot.0 as usize].push((a.lo, a.lo + a.ty.bytes()));
            }
        }
        regions.iter_mut().for_each(merge_overlaps);
        loop {
            self.close_over_copies(&mut regions);
            let mut filled = false;
            for c in &self.copies {
                for (s, lo) in [c.dst, c.src].into_iter().flatten() {
                    if !self.slots[s.0 as usize].blocked {
                        filled |= fill_gaps(&mut regions[s.0 as usize], lo, lo + c.len);
                    }
                }
                if filled {
                    break;
                }
            }
            if !filled {
                break;
            }
        }
        for c in &self.copies {
            for (s, lo) in [c.dst, c.src].into_iter().flatten() {
                let hi = lo + c.len;
                let r = &regions[s.0 as usize];
                let inside = r.iter().filter(|r| r.0 < hi && r.1 > lo).count();
                if inside > MAX_CELLS_PER_COPY || r.iter().any(|r| r.0 < hi && r.1 > lo && (r.0 < lo || r.1 > hi)) {
                    self.slots[s.0 as usize].blocked = true;
                }
            }
        }
        for c in &self.copies {
            if let (Some((d, dl)), Some((s, sl))) = (c.dst, c.src) {
                let within = |x: Slot, lo: u32| regions[x.0 as usize].iter().filter(move |r| r.0 < lo + c.len && r.1 > lo).map(move |r| (r.0.wrapping_sub(lo), r.1.wrapping_sub(lo)));
                if !within(d, dl).eq(within(s, sl)) {
                    self.slots[d.0 as usize].blocked = true;
                }
            }
        }
        let mut votes: Vec<Vec<(Type, u32, bool, u32)>> = regions.iter().map(|r| vec![(Type::B1, 0, false, 0); r.len()]).collect();
        for a in &self.scalars {
            let s = a.slot.0 as usize;
            if self.slots[s].blocked {
                continue;
            }
            let k = regions[s].partition_point(|r| r.1 <= a.lo);
            let (lo, hi) = regions[s][k];
            let v = &mut votes[s][k];
            if hi - lo != a.ty.bytes() {
                v.2 = true;
                let part = a.ty.scalar_bytes();
                v.3 = if a.ty.is_vector() || v.3 != 0 && v.3 != part || (a.lo - lo) % part != 0 { u32::MAX } else { part };
            } else if v.1 == 0 {
                (v.0, v.1) = (a.ty, 1);
            } else if v.0 == Type::B1 && a.ty == Type::I8 {
                v.0 = a.ty;
            }
        }
        for s in 0..self.slots.len() {
            if self.slots[s].blocked {
                continue;
            }
            for (k, &(lo, hi)) in regions[s].iter().enumerate() {
                let (ty, exact, partial, part) = votes[s][k];
                let size = hi - lo;
                let ty = match size {
                    1 | 2 | 4 | 8 if !partial && exact > 0 => Some(ty),
                    1 | 2 | 4 | 8 => Some(Type::int_of_bytes(size)),
                    16 | 32 if !partial && exact > 0 => Some(ty),
                    16 | 32 if part == 4 || part == 8 => Some(Type::int_of_bytes(part).vec(size / part)),
                    16 | 32 if !partial => Some(Type::I64.vec(size / 8)),
                    _ => None,
                };
                let ty = ty.map(|t| if self.slots[s].bulk && t.scalar() == Type::B1 { bytes_like(t) } else { t });
                if let Some(ty) = ty {
                    self.slots[s].cells.push(Cell { lo, hi, ty, var: 0 });
                } else if self.slots[s].bulk {
                    self.slots[s].blocked = true;
                    break;
                }
            }
        }
        for s in &mut self.slots {
            if s.blocked {
                s.cells.clear();
            }
            for c in &mut s.cells {
                c.var = self.var_types.len() as u32;
                self.var_types.push(c.ty);
            }
        }
    }

    fn close_over_copies(&self, regions: &mut [Vec<(u32, u32)>]) {
        let mut rounds = 0;
        let mut changed = true;
        while changed && rounds < 16 {
            changed = false;
            rounds += 1;
            for c in &self.copies {
                let (Some((d, dl)), Some((s, sl))) = (c.dst, c.src) else { continue };
                if self.slots[d.0 as usize].blocked || self.slots[s.0 as usize].blocked {
                    continue;
                }
                for ((x, xl), (y, yl)) in [((d, dl), (s, sl)), ((s, sl), (d, dl))] {
                    let mapped: Vec<(u32, u32)> = regions[x.0 as usize].iter().filter(|r| r.0 >= xl && r.1 <= xl + c.len).map(|r| (r.0 - xl + yl, r.1 - xl + yl)).collect();
                    let to = &mut regions[y.0 as usize];
                    let missing: Vec<_> = mapped.into_iter().filter(|m| to.binary_search(m).is_err() && !to.iter().any(|r| r.0 <= m.0 && r.1 >= m.1)).collect();
                    if !missing.is_empty() {
                        to.extend(missing);
                        merge_overlaps(to);
                        changed = true;
                    }
                }
            }
        }
    }

    fn remove_write_only(&mut self, cfg: &Cfg) -> bool {
        let dead: Vec<bool> = self.slots.iter().map(|s| s.touched && !s.read && !s.escaped).collect();
        if !dead.iter().any(|d| *d) {
            return false;
        }
        let mut changed = false;
        for &b in &cfg.rpo {
            let Function { blocks, insts, .. } = &mut *self.f;
            let origin = &self.origin;
            let gone = |p: Value| matches!(origin[p.0 as usize], Origin::At(s, _) | Origin::Within(s) if dead[s.0 as usize]);
            let n = blocks[b].insts.len();
            blocks[b].insts.retain(|i| match insts[*i].op {
                Inst::Store(_, p, ..) | Inst::MemSet(p, ..) | Inst::MemCopy(p, ..) | Inst::MemMove(p, ..) => !gone(p),
                _ => true,
            });
            changed |= blocks[b].insts.len() != n;
        }
        changed
    }

    fn rewrite(&mut self, cfg: &Cfg) {
        let nb = self.f.blocks.len();
        let nv = self.var_types.len();
        let words = nv.div_ceil(64);
        let mut uses = vec![0u64; nb * words];
        let mut defs = vec![0u64; nb * words];
        let mut def_blocks: Vec<Vec<Block>> = vec![vec![]; nv];
        for &b in &cfg.rpo {
            let row = b.0 as usize * words;
            for k in 0..self.f.blocks[b].insts.len() {
                let op = self.f.insts[self.f.blocks[b].insts[k]].op;
                self.touched_cells(&op, |var, size_matches, write| {
                    let (w, bit) = (row + var as usize / 64, 1u64 << (var % 64));
                    if (!write || !size_matches) && defs[w] & bit == 0 {
                        uses[w] |= bit;
                    }
                    if write && defs[w] & bit == 0 {
                        defs[w] |= bit;
                        def_blocks[var as usize].push(b);
                    }
                });
            }
        }
        let mut live_in = uses;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in cfg.rpo.iter().rev() {
                let row = b.0 as usize * words;
                for w in 0..words {
                    let mut out = 0;
                    self.f.successors(b, |t| out |= live_in[t.block.0 as usize * words + w]);
                    let new = live_in[row + w] | out & !defs[row + w];
                    if new != live_in[row + w] {
                        live_in[row + w] = new;
                        changed = true;
                    }
                }
            }
        }
        let mut frontier: Vec<Vec<Block>> = vec![vec![]; nb];
        for &b in &cfg.rpo {
            if cfg.preds[b].len() < 2 {
                continue;
            }
            for &p in &cfg.preds[b] {
                let mut r = p;
                while r != cfg.idom[b] {
                    if frontier[r.0 as usize].last() != Some(&b) {
                        frontier[r.0 as usize].push(b);
                    }
                    r = cfg.idom[r];
                }
            }
        }
        let mut phis: Vec<Vec<(u32, Value)>> = vec![vec![]; nb];
        let mut placed = vec![u32::MAX; nb];
        for var in 0..nv {
            let mut work = std::mem::take(&mut def_blocks[var]);
            while let Some(d) = work.pop() {
                for &b in &frontier[d.0 as usize] {
                    let live = live_in[b.0 as usize * words + var / 64] >> (var % 64) & 1 != 0;
                    if placed[b.0 as usize] != var as u32 && live {
                        placed[b.0 as usize] = var as u32;
                        let v = self.f.add_param(b, self.var_types[var]);
                        phis[b.0 as usize].push((var as u32, v));
                        work.push(b);
                    }
                }
            }
        }
        let children = cfg.dom_children();
        let mut r = Renamer {
            cells: self.slots.iter().map(|s| s.cells.clone()).collect(),
            origin: std::mem::take(&mut self.origin),
            types: std::mem::take(&mut self.var_types),
            e: Emitter::new(self.f),
            repl: vec![],
            current: vec![Value::NONE; nv],
            undo: vec![],
        };
        let mut stack: Vec<(Block, usize)> = vec![(Function::ENTRY, usize::MAX)];
        while let Some((b, mark)) = stack.pop() {
            if mark != usize::MAX {
                while r.undo.len() > mark {
                    let (var, v) = r.undo.pop().unwrap();
                    r.current[var as usize] = v;
                }
                continue;
            }
            stack.push((b, r.undo.len()));
            for &(var, v) in &phis[b.0 as usize] {
                r.define(var, v);
            }
            r.block(b, &phis);
            stack.extend(children[b].iter().map(|c| (*c, usize::MAX)));
        }
        r.e.flush_leaves();
    }

    fn touched_cells(&self, op: &Inst, mut f: impl FnMut(u32, bool, bool)) {
        let mut range = |p: Value, off: i64, len: u32, write: bool| {
            if let Origin::At(s, o) = self.at(p) {
                for c in cells_in(&self.slots[s.0 as usize].cells, (o + off) as u32, len) {
                    f(c.var, c.lo as i64 >= o + off && c.hi as i64 <= o + off + len as i64, write);
                }
            }
        };
        let len = |n: Value| self.f.as_iconst(n).unwrap_or(0) as u32;
        match *op {
            Inst::Load(ty, p, off, _) => range(p, off as i64, ty.bytes(), false),
            Inst::Store(v, p, off, _) => range(p, off as i64, self.f.ty(v).bytes(), true),
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                range(s, 0, len(n), false);
                range(d, 0, len(n), true);
            }
            Inst::MemSet(d, _, n, _) => range(d, 0, len(n), true),
            _ => {}
        }
    }
}

fn bytes_like(t: Type) -> Type {
    if t.is_vector() { Type::I8.vec(t.bytes()) } else { Type::I8 }
}
fn cells_in(cells: &[Cell], lo: u32, len: u32) -> &[Cell] {
    let a = cells.partition_point(|c| c.hi <= lo);
    let b = cells.partition_point(|c| c.lo < lo.saturating_add(len));
    &cells[a..b.max(a)]
}

fn merge_overlaps(r: &mut Vec<(u32, u32)>) {
    r.sort_unstable();
    let mut n = 0;
    for k in 0..r.len() {
        if n > 0 && r[k].0 < r[n - 1].1 {
            r[n - 1].1 = r[n - 1].1.max(r[k].1);
        } else {
            r[n] = r[k];
            n += 1;
        }
    }
    r.truncate(n);
}

fn fill_gaps(r: &mut Vec<(u32, u32)>, lo: u32, hi: u32) -> bool {
    let mut gaps = vec![];
    let mut at = lo;
    let mut fill = |mut a: u32, b: u32| {
        while a < b {
            let mut n = 8;
            while a % n != 0 || a + n > b {
                n /= 2;
            }
            gaps.push((a, a + n));
            a += n;
        }
    };
    for &(a, b) in r.iter().filter(|r| r.0 < hi && r.1 > lo) {
        fill(at, a);
        at = at.max(b);
    }
    fill(at, hi);
    if gaps.is_empty() {
        return false;
    }
    r.extend(gaps);
    r.sort_unstable();
    true
}

struct Renamer<'a> {
    e: Emitter<'a>,
    cells: Vec<Vec<Cell>>,
    origin: Vec<Origin>,
    types: Vec<Type>,
    repl: Vec<Value>,
    current: Vec<Value>,
    undo: Vec<(u32, Value)>,
}

impl Renamer<'_> {
    fn define(&mut self, var: u32, v: Value) {
        self.undo.push((var, self.current[var as usize]));
        self.current[var as usize] = v;
    }
    fn value(&mut self, var: u32) -> Value {
        let v = self.current[var as usize];
        if v.is_some() {
            return v;
        }
        self.e.constant(self.types[var as usize], 0)
    }
    fn find(&self, v: Value) -> Value {
        match self.repl.get(v.0 as usize) {
            Some(r) if r.is_some() => *r,
            _ => v,
        }
    }
    fn replace(&mut self, v: Value, with: Value) {
        if v.0 as usize >= self.repl.len() {
            self.repl.resize(self.e.f.values.len(), Value::NONE);
        }
        self.repl[v.0 as usize] = with;
    }
    fn read(&mut self, c: Cell, at: u32, ty: Type) -> Value {
        let v = self.value(c.var);
        self.e.extract_bytes(v, at - c.lo, ty)
    }
    fn write(&mut self, c: Cell, at: u32, v: Value) {
        let old = if self.e.f.ty(v).bytes() == c.hi - c.lo { None } else { Some(self.value(c.var)) };
        let new = match old {
            Some(old) => self.e.insert_bytes(old, at - c.lo, v),
            None => self.e.coerce(v, c.ty),
        };
        self.define(c.var, new);
    }
    fn cells(&self, p: Value, off: i64, len: u32) -> Vec<Cell> {
        match self.origin.get(p.0 as usize) {
            Some(Origin::At(s, o)) => cells_in(&self.cells[s.0 as usize], (o + off) as u32, len).to_vec(),
            _ => vec![],
        }
    }
    fn offset(&self, p: Value) -> u32 {
        match self.origin.get(p.0 as usize) {
            Some(Origin::At(_, o)) => *o as u32,
            _ => 0,
        }
    }

    fn block(&mut self, b: Block, phis: &[Vec<(u32, Value)>]) {
        let insts = std::mem::take(&mut self.e.f.blocks[b].insts);
        self.e.out = Vec::with_capacity(insts.len());
        for i in insts {
            let repl = std::mem::take(&mut self.repl);
            self.e.f.map_operands(i, |v| match repl.get(v.0 as usize) {
                Some(r) if r.is_some() => *r,
                _ => v,
            });
            self.repl = repl;
            self.e.span = self.e.f.spans[i];
            let node = self.e.f.insts[i];
            match node.op {
                Inst::Load(ty, p, off, _) => {
                    if let [c] = self.cells(p, off as i64, ty.bytes())[..] {
                        let at = (self.offset(p) as i64 + off as i64) as u32;
                        let v = self.read(c, at, ty);
                        self.replace(node.first, v);
                        continue;
                    }
                }
                Inst::Store(v, p, off, _) => {
                    let ty = self.e.f.ty(v);
                    if let [c] = self.cells(p, off as i64, ty.bytes())[..] {
                        let at = (self.offset(p) as i64 + off as i64) as u32;
                        self.write(c, at, v);
                        continue;
                    }
                }
                Inst::MemSet(d, byte, n, _) => {
                    let len = self.e.f.as_iconst(n).unwrap_or(0) as u32;
                    let cells = self.cells(d, 0, len);
                    let base = self.offset(d);
                    for c in &cells {
                        self.fill(*c, base, len, byte);
                    }
                    if self.promoted(d) {
                        continue;
                    }
                }
                Inst::MemCopy(d, s, n, align) | Inst::MemMove(d, s, n, align) => {
                    let (pd, ps) = (self.promoted(d), self.promoted(s));
                    if pd || ps {
                        let len = self.e.f.as_iconst(n).unwrap_or(0) as u32;
                        self.copy(d, s, len, align, pd, ps);
                        continue;
                    }
                }
                _ => {}
            }
            self.e.out.push(i);
        }
        let out = std::mem::take(&mut self.e.out);
        self.e.f.blocks[b].insts = out;
        let repl = std::mem::take(&mut self.repl);
        self.e.f.map_term_operands(b, |v| match repl.get(v.0 as usize) {
            Some(r) if r.is_some() => *r,
            _ => v,
        });
        self.repl = repl;
        let mut wanted: Vec<(Block, Vec<Value>)> = vec![];
        self.e.f.successors(b, |t| {
            if !phis[t.block.0 as usize].is_empty() && !wanted.iter().any(|w| w.0 == t.block) {
                wanted.push((t.block, vec![]));
            }
        });
        if !wanted.is_empty() {
            for (s, l) in &mut wanted {
                l.extend(phis[s.0 as usize].iter().map(|p| self.value(p.0)));
            }
            append_args(self.e.f, b, |_, s| wanted.iter().find(|w| w.0 == s).map_or(vec![], |w| w.1.clone()));
        }
        debug_assert!(self.e.f.blocks[b].insts.iter().all(|i| self.find(self.e.f.insts[*i].first) == self.e.f.insts[*i].first || self.e.f.insts[*i].count == 0));
    }

    fn promoted(&self, p: Value) -> bool {
        matches!(self.origin.get(p.0 as usize), Some(Origin::At(s, _)) if !self.cells[s.0 as usize].is_empty())
    }

    fn fill(&mut self, c: Cell, base: u32, len: u32, byte: Value) {
        let (lo, hi) = (c.lo.max(base), c.hi.min(base + len));
        let mut at = lo;
        while at < hi {
            let mut n = if c.ty.is_vector() && (hi - lo) < c.hi - c.lo { c.ty.scalar_bytes() } else { 8 };
            if lo == c.lo && hi == c.hi && c.ty.is_vector() {
                let v = match self.e.f.as_iconst(byte) {
                    Some(k) => self.e.constant(Type::I8.vec(c.ty.bytes()), k as u64),
                    None => self.e.emit(Inst::Splat(Type::I8.vec(c.ty.bytes()), byte)),
                };
                return self.write(c, c.lo, v);
            }
            while (at - c.lo) % n != 0 || at + n > hi {
                n /= 2;
            }
            let ty = Type::int_of_bytes(n);
            let v = match self.e.f.as_iconst(byte) {
                Some(k) => self.e.constant(ty, (k as u64 & 0xff).wrapping_mul(0x0101_0101_0101_0101)),
                None if n == 1 => byte,
                None => {
                    let wide = self.e.emit(Inst::Cast(CastOp::Zext, ty, byte));
                    let k = self.e.constant(ty, 0x0101_0101_0101_0101);
                    self.e.emit(Inst::Bin(BinOp::Mul, wide, k))
                }
            };
            self.write(c, at, v);
            at += n;
        }
    }

    fn copy(&mut self, d: Value, s: Value, len: u32, align: u8, pd: bool, ps: bool) {
        let (db, sb) = (self.offset(d), self.offset(s));
        let shape = if ps { self.cells(s, 0, len) } else { self.cells(d, 0, len) };
        let from = if ps { sb } else { db };
        let parts: Vec<(u32, Value, bool)> = shape
            .iter()
            .map(|c| {
                let rel = c.lo - from;
                if ps {
                    let written = self.current[c.var as usize].is_some();
                    (rel, self.value(c.var), written)
                } else {
                    let known = align.min(rel.trailing_zeros().min(5) as u8);
                    let mem = Mem { align_log2: known, flags: 0, alias: AliasId::NONE };
                    (rel, self.e.emit(Inst::Load(c.ty, s, rel as i32, mem)), true)
                }
            })
            .collect();
        for (rel, v, written) in parts {
            if pd {
                let n = self.e.f.ty(v).bytes();
                if let [c] = self.cells(d, rel as i64, n)[..] {
                    self.write(c, db + rel, v);
                }
            } else if written {
                let known = align.min(rel.trailing_zeros().min(5) as u8);
                let mem = Mem { align_log2: known, flags: 0, alias: AliasId::NONE };
                self.emit_store(v, d, rel as i32, mem);
            }
        }
    }
    fn emit_store(&mut self, v: Value, p: Value, off: i32, mem: Mem) {
        let i = self.e.f.make_inst(Inst::Store(v, p, off, mem), &[], self.e.span);
        self.e.out.push(i);
    }
}

