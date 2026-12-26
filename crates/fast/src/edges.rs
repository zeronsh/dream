use crate::analyze::*;
use crate::machine::*;
use crate::regs::*;
use crate::{Compiler, NONE};
use dream_base::List;
use dream_ir::*;
use dream_obj::Label;

#[derive(Clone, Copy, Debug)]
pub struct Move {
    pub dst: u8,
    pub src: u8,
    pub ty: Type,
    pub dst_slot: i32,
    pub src_slot: i32,
    pub val: u32,
}

#[derive(Clone, Copy)]
pub struct Edge<'e, R> {
    pub to: Block,
    pub args: List<Value>,
    pub lead: &'e [R],
}
impl<R> From<Target> for Edge<'_, R> {
    fn from(t: Target) -> Self {
        Edge { to: t.block, args: t.args, lead: &[] }
    }
}

impl<M: Machine> Compiler<'_, M>
where
    Self: Backend<M>,
{
    #[inline]
    fn live_into(&self, v: u32, b: u32) -> bool {
        let i = &self.info[v as usize];
        i.def < b && i.last >= b * 2
    }
    pub fn move_from(&self, v: Value, dst: u8, dst_slot: i32) -> Move {
        let i = self.inf(v);
        let mut m = Move { dst, src: ON_STACK, ty: i.ty, dst_slot, src_slot: -1, val: v.0 };
        if let Some(r) = self.reg_of(v) {
            m.src = r.n();
        } else if i.kind == Kind::Normal {
            m.src_slot = i.slot;
        }
        m
    }

    fn record(&mut self, e: Edge<M::Reg>, b: u32) {
        let f = self.f;
        let cx = self.blocks[b as usize];
        let head = if cx.loop_ != NONE && self.loops[cx.loop_ as usize].start == b { Some(self.loops[cx.loop_ as usize]) } else { None };
        let mut s = Regs::<M::Homes>::EMPTY;
        let mut room = self.gprs | self.vectors;
        if let Some(l) = &head {
            if l.has_call {
                room &= M::CALLEE;
            }
            for &v in &l.hints[..l.hint_count as usize] {
                if let Some(r) = self.reg_of(Value(v))
                    && self.room_for(room, self.info[v as usize].ty) & bit(r) != 0
                    && !self.info[v as usize].kind.is_remat()
                {
                    s.v.set(r.n() as usize, v);
                    s.occ |= bit(r);
                }
            }
        } else {
            let mut m = self.r.occ;
            while m != 0 {
                let r = m.trailing_zeros() as usize;
                m &= m - 1;
                let v = self.r.v.get(r);
                if self.live_into(v, b) && (cx.preds == 1 || !self.info[v as usize].kind.is_remat()) {
                    s.v.set(r, v);
                    s.occ |= 1 << r;
                }
            }
        }
        s.clean = self.r.clean & s.occ;

        let params = &f.blocks[e.to].params;
        let lead = e.lead.len();
        let mut homeless = 0;
        for (k, &p) in params.iter().enumerate() {
            let i = *self.inf(p);
            if i.uses == 0 {
                continue;
            }
            let src = if k < lead { Some(e.lead[k]) } else { self.reg_of(f.vals.raw[e.args.start as usize + k - lead]) };
            let home = src.filter(|r| self.room_for(room, i.ty) & !s.occ & bit(*r) != 0 && !(i.flags & CROSSES_CALL != 0 && cx.preds > 1 && self.keep_free(s.occ, *r, i.ty)));
            let info = self.inf_mut(p);
            info.flags |= HOMED;
            match home {
                Some(r) => {
                    info.aux = r.n() as i64;
                    s.v.set(r.n() as usize, p.0);
                    s.occ |= bit(r);
                }
                None => {
                    info.aux = ON_STACK as i64;
                    homeless += 1;
                }
            }
        }
        if homeless != 0 {
            for &p in params {
                let i = *self.inf(p);
                if i.uses == 0 || i.aux != ON_STACK as i64 {
                    continue;
                }
                match self.pick_home(&s, room, i.ty, i.flags & CROSSES_CALL != 0, head.is_some()) {
                    Some(r) => {
                        self.inf_mut(p).aux = r.n() as i64;
                        s.v.set(r.n() as usize, p.0);
                        s.occ |= bit(r);
                        self.used |= bit(r);
                    }
                    None => {
                        self.slot_of(p);
                        if let Some(l) = &head {
                            let i = self.inf_mut(p);
                            i.last = i.last.max(l.end * 2 + 1);
                        }
                    }
                }
            }
        }
        if let Some(l) = &head {
            for &v in &l.hints[..l.hint_count as usize] {
                let i = self.info[v as usize];
                if i.kind != Kind::Normal || self.reg_of(Value(v)).is_some_and(|r| s.occ & bit(r) != 0 && s.v.get(r.n() as usize) == v) {
                    continue;
                }
                let Some(r) = self.pick_home(&s, room, i.ty, false, true) else { continue };
                s.v.set(r.n() as usize, v);
                s.occ |= bit(r);
                self.used |= bit(r);
                if self.reg_of(Value(v)).is_none_or(|c| self.r.clean & bit(c) != 0) {
                    s.clean |= bit(r);
                }
            }
            self.loops[cx.loop_ as usize].regs = s.occ;
        }
        self.states[b as usize] = s;
        self.blocks[b as usize].ready = true;
    }
    fn room_for(&self, room: u64, ty: Type) -> u64 {
        room & self.class_of(ty) & if room & !M::CALLEE == 0 { M::callee_saved_for(ty) } else { !0 }
    }
    fn keep_free(&self, occ: u64, r: M::Reg, ty: Type) -> bool {
        M::CALLEE & bit(r) == 0 && (self.gprs | self.vectors) & M::callee_saved_for(ty) & self.used & !occ != 0
    }
    fn pick_home(&self, s: &Regs<M::Homes>, room: u64, ty: Type, crosses: bool, spare: bool) -> Option<M::Reg> {
        let free = self.room_for(room, ty) & !s.occ;
        let keep = if !spare || room & !M::CALLEE == 0 {
            0
        } else if ty.is_gpr() {
            4
        } else {
            3
        };
        if free.count_ones() <= keep {
            return None;
        }
        let safe = if crosses { free & M::callee_saved_for(ty) } else { 0 };
        let cheap = free & !M::CALLEE;
        let order = [safe & self.used, safe, cheap & !self.r.occ & M::LATE, cheap & M::LATE, cheap, free];
        order.into_iter().find(|m| *m != 0).map(|m| M::Reg::new(m.trailing_zeros() as u8))
    }

    pub fn prepare(&mut self, e: Edge<M::Reg>) {
        let b = self.pos[e.to.0 as usize];
        let fresh = !self.blocks[b as usize].ready;
        if fresh {
            self.record(e, b);
        }
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let f = self.f;
        let params = &f.blocks[e.to].params;
        let plain = fresh && (self.blocks[b as usize].loop_ == NONE || self.loops[self.blocks[b as usize].loop_ as usize].start != b);
        if !plain {
            let s = &self.states[b as usize];
            let mut settled = 0;
            let mut m = s.occ;
            while m != 0 {
                let r = m.trailing_zeros() as u8;
                m &= m - 1;
                let v = s.v.get(r as usize);
                let i = &self.info[v as usize];
                if i.def == b {
                    continue;
                }
                match self.reg_of(Value(v)) {
                    Some(c) => {
                        if s.clean >> r & 1 == 0 || self.r.clean & bit(c) != 0 {
                            settled |= bit(c);
                        }
                        if c.n() != r {
                            moves.push(Move { dst: r, src: c.n(), ty: i.ty, dst_slot: -1, src_slot: -1, val: v });
                        }
                    }
                    None if i.slot >= 0 => moves.push(Move { dst: r, src: ON_STACK, ty: i.ty, dst_slot: -1, src_slot: i.slot, val: v }),
                    None => {}
                }
            }
            let mut m = self.r.occ & !self.r.clean & !settled;
            while m != 0 {
                let r = m.trailing_zeros() as u8;
                m &= m - 1;
                let v = self.r.v.get(r as usize);
                if self.live_into(v, b) {
                    let slot = self.slot_of(Value(v));
                    let ty = self.info[v as usize].ty;
                    moves.push(Move { dst: ON_STACK, src: r, ty, dst_slot: slot, src_slot: -1, val: v });
                }
            }
        }
        for (k, &p) in params.iter().enumerate() {
            let i = *self.inf(p);
            if i.flags & HOMED == 0 {
                continue;
            }
            let home = i.aux as u8;
            let slot = if home == ON_STACK { i.slot } else { -1 };
            let m = if k < e.lead.len() {
                Move { dst: home, src: e.lead[k].n(), ty: i.ty, dst_slot: slot, src_slot: -1, val: NONE }
            } else {
                self.move_from(f.vals.raw[e.args.start as usize + k - e.lead.len()], home, slot)
            };
            if m.dst != ON_STACK && m.src == m.dst || m.dst == ON_STACK && m.src == ON_STACK && m.src_slot == m.dst_slot {
                continue;
            }
            moves.push(m);
        }
        self.moves = moves;
    }

    pub fn run_moves(&mut self) {
        let mut moves = std::mem::take(&mut self.moves);
        let frame = M::FRAME.filter(|_| self.realign != 0).and_then(|r| moves.iter().position(|m| m.dst == r.n()).map(|k| (r, k, self.new_slot(0))));
        if let Some((_, k, slot)) = frame {
            (moves[k].dst, moves[k].dst_slot) = (ON_STACK, slot);
        }
        let to_stack = moves.iter().any(|m| m.dst == ON_STACK);
        if to_stack {
            self.stack_moves(&mut moves);
        }
        self.packs_args = false;
        let mut pending = 0u64;
        let mut src = M::NO_BYTES;
        let mut readers = M::NO_BYTES;
        let mut wide = 0u64;
        for m in &moves {
            if m.dst != ON_STACK && m.src != ON_STACK {
                pending |= 1 << m.dst;
                src.as_mut()[m.dst as usize] = m.src;
                readers.as_mut()[m.src as usize] += 1;
                if m.ty.bytes() > if M::Reg::new(m.dst).is_vec() { M::WIDE_VECTOR } else { 4 } {
                    wide |= 1 << m.dst;
                }
            }
        }
        if pending != 0 {
            self.shuffle_regs(pending, src, readers, wide);
        }
        for m in &moves {
            if m.dst != ON_STACK && m.src == ON_STACK {
                if m.src_slot >= 0 {
                    self.load_slot(M::Reg::new(m.dst), m.ty, m.src_slot);
                } else {
                    self.materialize(Value(m.val), M::Reg::new(m.dst));
                }
            }
        }
        if let Some((r, _, slot)) = frame {
            self.load_slot(r, Type::I64, slot);
            self.free_slots[0].push(slot);
        }
        moves.clear();
        self.moves = moves;
    }
    fn shuffle_regs(&mut self, mut pending: u64, src: M::Bytes, mut readers: M::Bytes, wide: u64) {
        let (src, readers) = (src.as_ref(), readers.as_mut());
        let r = |n: usize| M::Reg::new(n as u8);
        let mut scan = pending;
        while scan != 0 {
            let mut d = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            while pending >> d & 1 != 0 && readers[d] == 0 {
                let s = src[d] as usize;
                self.copy_whole(r(d), r(s), wide >> d & 1 != 0);
                pending &= !(1 << d);
                readers[s] -= 1;
                d = s;
            }
        }
        while pending != 0 {
            let first = pending.trailing_zeros() as usize;
            let spare = if r(first).is_vec() { Some(M::VEC_SCRATCH) } else { M::INT_SCRATCH };
            if let Some(t) = spare {
                self.copy_whole(t, r(first), true);
            }
            let mut d = first;
            loop {
                let s = src[d] as usize;
                pending &= !(1 << d);
                match spare {
                    Some(t) if s == first => self.copy_whole(r(d), t, true),
                    Some(_) => self.copy_whole(r(d), r(s), true),
                    None if s == first => {}
                    None => self.exchange(r(d), r(s)),
                }
                if s == first {
                    break;
                }
                d = s;
            }
        }
    }
    fn stack_moves(&mut self, moves: &mut [Move]) {
        let mut borrowed: [i32; 8] = [-1; 8];
        let mut n = 0;
        let mut written: Vec<i32> = moves.iter().filter(|m| m.dst == ON_STACK).map(|m| m.dst_slot).collect();
        written.sort_unstable();
        for m in moves.iter_mut() {
            if m.src != ON_STACK || m.src_slot < 0 || written.binary_search(&m.src_slot).is_err() {
                continue;
            }
            let t = self.new_slot(M::WIDEST_SLOT);
            self.load_slot(M::VEC_SCRATCH, vec_like(m.ty), m.src_slot);
            self.store_slot(t, vec_like(m.ty), M::VEC_SCRATCH);
            m.src_slot = t;
            if n < borrowed.len() {
                borrowed[n] = t;
                n += 1;
            }
        }
        for m in moves.iter() {
            if m.dst != ON_STACK {
                continue;
            }
            if self.packs_args {
                self.store_packed(m);
                continue;
            }
            if m.src != ON_STACK {
                self.store_slot(m.dst_slot, m.ty, M::Reg::new(m.src));
            } else if m.src_slot >= 0 {
                let ty = vec_like(m.ty);
                self.load_slot(M::VEC_SCRATCH, ty, m.src_slot);
                self.store_slot(m.dst_slot, ty, M::VEC_SCRATCH);
            } else {
                self.store_remat(m.dst_slot, Value(m.val));
            }
        }
        self.free_slots[M::WIDEST_SLOT].extend(&borrowed[..n]);
    }

    pub fn enter_block(&mut self, b: u32) {
        self.cur = b;
        self.at_block();
        self.loop_regs = 0;
        let l = self.blocks[b as usize].loop_;
        if l != NONE {
            self.loop_regs = self.loops[l as usize].regs;
        }
        if b == 0 {
            return;
        }
        debug_assert!(self.blocks[b as usize].ready, "block without a predecessor before it");
        self.r = self.states[b as usize];
        let mut m = self.r.occ;
        while m != 0 {
            let r = m.trailing_zeros() as usize;
            m &= m - 1;
            self.info[self.r.v.get(r) as usize].reg = r as u8;
        }
    }
    pub fn leave_block(&mut self) {
        let mut v = self.blocks[self.cur as usize].expire;
        while v != NONE {
            let next = self.info[v as usize].next;
            self.forget(Value(v));
            v = next;
        }
    }

    #[inline]
    pub fn block_label(&self, b: Block) -> Label {
        Label(self.first_label + self.pos[b.0 as usize])
    }
    #[inline]
    fn falls_into(&self, b: Block) -> bool {
        self.pos[b.0 as usize] == self.cur + 1
    }
    pub fn go(&mut self, e: Edge<M::Reg>) {
        self.prepare(e);
        self.run_moves();
        self.jump_to(e.to);
    }
    fn jump_to(&mut self, b: Block) {
        if !self.falls_into(b) {
            let l = self.block_label(b);
            self.a.jump(l);
        }
    }
    pub fn branch(&mut self, c: M::Cnd, then: Edge<M::Reg>, els: Edge<M::Reg>) {
        self.flags_live = true;
        self.prepare(then);
        let (tl, el) = (self.block_label(then.to), self.block_label(els.to));
        if self.moves.is_empty() {
            if self.falls_into(then.to) {
                self.prepare(els);
                if self.moves.is_empty() {
                    self.jump_unless(c, el);
                } else {
                    self.jump_if(c, tl);
                    self.run_moves();
                    self.a.jump(el);
                }
            } else {
                self.jump_if(c, tl);
                self.go(els);
            }
        } else {
            let skip = self.a.label();
            self.jump_unless(c, skip);
            self.run_moves();
            self.a.jump(tl);
            self.a.bind(skip);
            self.go(els);
        }
        self.flags_live = false;
    }
    pub fn jump_unless(&mut self, c: M::Cnd, l: Label) {
        self.jump_if(c.negate(), l);
    }

    pub fn terminator(&mut self, b: Block) {
        let f = self.f;
        let bd = &f.blocks[b];
        self.unlock();
        match bd.term {
            Term::Jump(t) => {
                self.go(t.into());
                self.release_args(t);
            }
            Term::Br { cond, then, els, .. } => {
                let c = self.condition(cond);
                match c.constant() {
                    Some(true) => {
                        self.visit_unreached(els);
                        self.go(then.into())
                    }
                    Some(false) => {
                        self.visit_unreached(then);
                        self.go(els.into())
                    }
                    None => self.branch(c, then.into(), els.into()),
                }
                self.release_args(then);
                self.release_args(els);
            }
            Term::Switch { val, cases, default } => self.switch(val, cases, default),
            Term::Ret(l) => self.ret(l, false),
            Term::Fail(l) => self.ret(l, true),
            Term::Invoke { callee, args, ok, err } => self.invoke(callee, args, ok, err),
            Term::TailCall(c, l) => self.tail_call(c, l),
            Term::Trap(c) => self.a.trap(c, bd.term_span),
            Term::Unreachable => self.a.trap(TrapCode::Unreachable, bd.term_span),
            Term::None => panic!("unterminated block in @{}", self.m.decls[self.id].name),
        }
    }
    fn visit_unreached(&mut self, t: Target) {
        self.prepare(t.into());
        self.moves.clear();
    }
    pub fn release_args(&mut self, t: Target) {
        let f = self.f;
        for v in &f.vals[t.args] {
            self.release(*v);
        }
    }
}

fn vec_like(ty: Type) -> Type {
    match ty.bytes() {
        0..=8 => Type::F64,
        9..=16 => Type::I8.vec(16),
        _ => Type::I8.vec(32),
    }
}


#[derive(Clone, Copy)]
pub enum Jump {
    Sym(FuncId),
    Register,
}
