use crate::analyze::*;
use crate::regs::*;
use crate::{Compiler, NONE};
use dream_base::List;
use dream_ir::*;
use dream_x64::abi::CALLEE_SAVED;
use dream_x64::*;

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
pub struct Edge<'e> {
    pub to: Block,
    pub args: List<Value>,
    pub lead: &'e [Reg],
}
impl From<Target> for Edge<'_> {
    fn from(t: Target) -> Self {
        Edge { to: t.block, args: t.args, lead: &[] }
    }
}

impl<'a> Compiler<'a> {
    #[inline]
    fn live_into(&self, v: u32, b: u32) -> bool {
        let i = &self.info[v as usize];
        i.def < b && i.last >= b * 2
    }
    pub fn move_from(&self, v: Value, dst: u8, dst_slot: i32) -> Move {
        let i = self.inf(v);
        let mut m = Move { dst, src: ON_STACK, ty: i.ty, dst_slot, src_slot: -1, val: v.0 };
        if let Some(r) = self.reg_of(v) {
            m.src = r.0;
        } else if i.kind == Kind::Normal {
            m.src_slot = i.slot;
        }
        m
    }

    fn record(&mut self, e: Edge, b: u32) {
        let f = self.f;
        let cx = self.blocks[b as usize];
        let head = if cx.loop_ != NONE && self.loops[cx.loop_ as usize].start == b { Some(self.loops[cx.loop_ as usize]) } else { None };
        let mut s = Regs::EMPTY;
        let mut room = self.gprs | VECS;
        if let Some(l) = &head {
            if l.has_call {
                room = self.gprs & CALLEE_SAVED.0;
            }
            for &v in &l.hints[..l.hint_count as usize] {
                if let Some(r) = self.reg_of(Value(v))
                    && room & bit(r) != 0
                    && !self.info[v as usize].kind.is_remat()
                {
                    s.v[r.0 as usize] = v;
                    s.occ |= bit(r);
                }
            }
        } else {
            let mut m = self.r.occ;
            while m != 0 {
                let r = m.trailing_zeros() as usize;
                m &= m - 1;
                let v = self.r.v[r];
                if self.live_into(v, b) && (cx.preds == 1 || !self.info[v as usize].kind.is_remat()) {
                    s.v[r] = v;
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
            let home = src.filter(|r| room & !s.occ & self.class_of(i.ty) & bit(*r) != 0 && !(i.flags & CROSSES_CALL != 0 && cx.preds > 1 && self.keep_free(s.occ, *r)));
            let info = self.inf_mut(p);
            info.flags |= HOMED;
            match home {
                Some(r) => {
                    info.aux = r.0 as i64;
                    s.v[r.0 as usize] = p.0;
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
                        self.inf_mut(p).aux = r.0 as i64;
                        s.v[r.0 as usize] = p.0;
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
                if i.kind != Kind::Normal || self.reg_of(Value(v)).is_some_and(|r| s.occ & bit(r) != 0 && s.v[r.0 as usize] == v) {
                    continue;
                }
                let Some(r) = self.pick_home(&s, room, i.ty, false, true) else { continue };
                s.v[r.0 as usize] = v;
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
    fn keep_free(&self, occ: u32, r: Reg) -> bool {
        CALLEE_SAVED.has(r) as u32 == 0 && self.gprs & CALLEE_SAVED.0 & self.used & !occ != 0
    }
    fn pick_home(&self, s: &Regs, room: u32, ty: Type, crosses: bool, spare: bool) -> Option<Reg> {
        let class = self.class_of(ty);
        let free = room & class & !s.occ;
        let keep = if !spare {
            0
        } else if room & VECS == 0 {
            0
        } else if class == self.gprs {
            4
        } else {
            3
        };
        if free.count_ones() <= keep {
            return None;
        }
        let callee = CALLEE_SAVED.0;
        let order = [if crosses { free & callee & self.used } else { 0 }, if crosses { free & callee } else { 0 }, free & !callee & !self.r.occ & !7, free & !callee & !7, free & !callee, free];
        order.into_iter().find(|m| *m != 0).map(|m| Reg(m.trailing_zeros() as u8))
    }

    pub fn prepare(&mut self, e: Edge) {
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
                let v = s.v[r as usize];
                let i = &self.info[v as usize];
                if i.def == b {
                    continue;
                }
                match self.reg_of(Value(v)) {
                    Some(c) => {
                        if s.clean >> r & 1 == 0 || self.r.clean & bit(c) != 0 {
                            settled |= bit(c);
                        }
                        if c.0 != r {
                            moves.push(Move { dst: r, src: c.0, ty: i.ty, dst_slot: -1, src_slot: -1, val: v });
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
                let v = self.r.v[r as usize];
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
                Move { dst: home, src: e.lead[k].0, ty: i.ty, dst_slot: slot, src_slot: -1, val: NONE }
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
        let to_stack = moves.iter().any(|m| m.dst == ON_STACK);
        if to_stack {
            self.stack_moves(&mut moves);
        }
        let mut pending = 0u32;
        let mut src = [0u8; 32];
        let mut readers = [0u8; 32];
        let mut wide = 0u32;
        for m in &moves {
            if m.dst != ON_STACK && m.src != ON_STACK {
                pending |= 1 << m.dst;
                src[m.dst as usize] = m.src;
                readers[m.src as usize] += 1;
                if m.ty.bytes() > if m.dst < 16 { 4 } else { 16 } {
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
                    self.load_slot(Reg(m.dst), m.ty, m.src_slot);
                } else {
                    self.materialize(Value(m.val), Reg(m.dst));
                }
            }
        }
        moves.clear();
        self.moves = moves;
    }
    fn shuffle_regs(&mut self, mut pending: u32, src: [u8; 32], mut readers: [u8; 32], wide: u32) {
        let mut scan = pending;
        while scan != 0 {
            let mut d = scan.trailing_zeros() as usize;
            scan &= scan - 1;
            while pending >> d & 1 != 0 && readers[d] == 0 {
                let s = src[d] as usize;
                self.move_reg(d, s, wide);
                pending &= !(1 << d);
                readers[s] -= 1;
                d = s;
            }
        }
        while pending != 0 {
            let first = pending.trailing_zeros() as usize;
            if first < 16 {
                let mut d = first;
                loop {
                    let s = src[d] as usize;
                    pending &= !(1 << d);
                    if s == first {
                        break;
                    }
                    self.a.xchg(Sz::Q, Reg(d as u8), Reg(s as u8));
                    d = s;
                }
            } else {
                self.a.vmov(L::Y, V15, Reg(first as u8));
                let mut d = first;
                loop {
                    let s = src[d] as usize;
                    pending &= !(1 << d);
                    if s == first {
                        self.a.vmov(L::Y, Reg(d as u8), V15);
                        break;
                    }
                    self.a.vmov(L::Y, Reg(d as u8), Reg(s as u8));
                    d = s;
                }
            }
        }
    }
    #[inline]
    fn move_reg(&mut self, d: usize, s: usize, wide: u32) {
        let (rd, rs) = (Reg(d as u8), Reg(s as u8));
        let w = wide >> d & 1 != 0;
        if d < 16 {
            self.a.mov(if w { Sz::Q } else { Sz::D }, rd, rs);
        } else {
            self.a.vmov(if w { L::Y } else { L::X }, rd, rs);
        }
    }
    fn stack_moves(&mut self, moves: &mut [Move]) {
        let mut borrowed: [i32; 8] = [-1; 8];
        let mut n = 0;
        for k in 0..moves.len() {
            let d = moves[k].dst_slot;
            if moves[k].dst != ON_STACK {
                continue;
            }
            for j in 0..moves.len() {
                if j != k && moves[j].src_slot == d && moves[j].src == ON_STACK {
                    let ty = moves[j].ty;
                    let t = self.new_slot(2);
                    self.load_slot(V15, vec_like(ty), d);
                    self.store_slot(t, vec_like(ty), V15);
                    moves[j].src_slot = t;
                    if n < borrowed.len() {
                        borrowed[n] = t;
                        n += 1;
                    }
                }
            }
        }
        for m in moves.iter() {
            if m.dst != ON_STACK {
                continue;
            }
            if m.src != ON_STACK {
                self.store_slot(m.dst_slot, m.ty, Reg(m.src));
            } else if m.src_slot >= 0 {
                let ty = vec_like(m.ty);
                self.load_slot(V15, ty, m.src_slot);
                self.store_slot(m.dst_slot, ty, V15);
            } else {
                self.store_remat(m.dst_slot, Value(m.val));
            }
        }
        self.free_slots[2].extend(&borrowed[..n]);
    }
    fn store_remat(&mut self, slot: i32, v: Value) {
        let i = *self.inf(v);
        let mem = self.frame_mem(slot);
        match i.kind {
            Kind::Iconst | Kind::Fconst => {
                let imm_pos = |c: &mut Self| {
                    if slot >= INCOMING {
                        let at = c.a.pos() - 8;
                        c.incoming.push(at);
                    }
                };
                if i.aux == i.aux as i32 as i64 {
                    self.a.mov_store_imm(Sz::Q, mem, i.aux as i32);
                    imm_pos(self);
                } else {
                    self.a.mov_store_imm(Sz::D, mem, i.aux as i32);
                    imm_pos(self);
                    self.a.mov_store_imm(Sz::D, mem.offset(4), (i.aux >> 32) as i32);
                    imm_pos(self);
                }
            }
            Kind::Vconst => {
                self.materialize(v, V15);
                self.store_slot(slot, i.ty, V15);
            }
            _ => {
                self.a.v2(vop::VMOVQ_GPR, L::X, V15, Reg::RAX);
                self.materialize(v, Reg::RAX);
                self.store_slot(slot, Type::I64, Reg::RAX);
                self.a.v_st(vop::VMOVQ_GPR_ST, L::X, Reg::RAX, V15);
            }
        }
    }

    pub fn enter_block(&mut self, b: u32) {
        self.cur = b;
        self.tested.0 = 0;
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
            self.info[self.r.v[r] as usize].reg = r as u8;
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
    pub fn go(&mut self, e: Edge) {
        self.prepare(e);
        self.run_moves();
        self.jump_to(e.to);
    }
    fn jump_to(&mut self, b: Block) {
        if !self.falls_into(b) {
            let l = self.block_label(b);
            self.a.jmp(l);
        }
    }
    pub fn branch(&mut self, c: Cnd, then: Edge, els: Edge) {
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
                    self.a.jmp(el);
                }
            } else {
                self.jump_if(c, tl);
                self.go(els);
            }
        } else {
            let skip = self.a.label();
            self.jump_unless(c, skip);
            self.run_moves();
            self.a.jmp(tl);
            self.a.bind(skip);
            self.go(els);
        }
        self.flags_live = false;
    }
    pub fn jump_if(&mut self, c: Cnd, l: Label) {
        match c {
            Cnd::One(cc) => self.a.jcc(cc, l),
            Cnd::And(x, y) => {
                let skip = self.a.label();
                self.a.jcc(x.negate(), skip);
                self.a.jcc(y, l);
                self.a.bind(skip);
            }
            Cnd::Or(x, y) => {
                self.a.jcc(x, l);
                self.a.jcc(y, l);
            }
            Cnd::Const(true) => self.a.jmp(l),
            Cnd::Const(false) => {}
        }
    }
    pub fn jump_unless(&mut self, c: Cnd, l: Label) {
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
                match c {
                    Cnd::Const(true) => {
                        self.visit_unreached(els);
                        self.go(then.into())
                    }
                    Cnd::Const(false) => {
                        self.visit_unreached(then);
                        self.go(els.into())
                    }
                    c => self.branch(c, then.into(), els.into()),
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

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cnd {
    One(Cond),
    And(Cond, Cond),
    Or(Cond, Cond),
    Const(bool),
}
impl Cnd {
    pub fn negate(self) -> Cnd {
        match self {
            Cnd::One(c) => Cnd::One(c.negate()),
            Cnd::And(a, b) => Cnd::Or(a.negate(), b.negate()),
            Cnd::Or(a, b) => Cnd::And(a.negate(), b.negate()),
            Cnd::Const(b) => Cnd::Const(!b),
        }
    }
}
