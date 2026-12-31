use crate::call::Operand;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_ir::{BinOp, CastOp, Cc, Global, Hint, Inst, Mem, Order, TrapCode, Type, Value};
use dream_thir::Intrinsic as I;
use dream_obj::Arch;
use dream_thir::*;

const REACH_WORD: i32 = 131088;
const REACHES_BITS: i64 = 5;
const REACH_BITS: i64 = 17;
const SPREAD: i64 = 0x9e37_79b9_7f4a_7c15u64 as i64;
const TABLE_BYTES: u64 = (REACH_WORD as u64 + (1 << REACHES_BITS)) * 8;
const FIRST_ADDRESS: i64 = 4096;
const PIECE_BITS: i64 = 16;
const MOST_PARTS: usize = 4;
const BYTES_NOT_TO_READ: i64 = 0x0505_0505_0505_0505;
pub const COVER_TABLE: &str = "std.fuzz.table";
pub const COVER_BYTES: u64 = 64;
pub const ORDER_TABLE: &str = "std.orders.table";
const POWERS_BYTES: u64 = 1334 * 8;
const LAST_CHAR: i64 = 0x10_ffff;

pub enum OwnAlloc {
    Nothing,
    Hands { size: Value, align: Value, zeroed: bool },
    Grows { old: Value, new: Value, align: Value, sum: Value },
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn is_watched(&self) -> bool {
        self.cx.opts.watched && !self.b.dead() && self.cx.p.is_trusted(self.frames[self.fr].def)
    }
    pub fn watch_table(&mut self) -> Value {
        if !self.cx.opts.watched {
            return self.b.iconst(self.b.pointer(), 0);
        }
        let g = self.cx.global(Global { name: "std.watch.table".into(), zeroed: TABLE_BYTES, align_log2: 4, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(g, 0))
    }

    pub fn cover_table(&mut self) -> Value {
        if self.cx.opts.points.is_some() {
            return self.points_table();
        }
        if !self.cx.opts.covered {
            return self.b.iconst(self.b.pointer(), 0);
        }
        let g = self.cx.global(Global { name: COVER_TABLE.into(), zeroed: COVER_BYTES, align_log2: 6, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(g, 0))
    }

    pub fn powers_table(&mut self) -> Value {
        let g = self.cx.global(Global { name: "std.float.powers".into(), zeroed: POWERS_BYTES, align_log2: 4, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(g, 0))
    }

    pub fn order_table(&mut self) -> Value {
        if !self.cx.opts.ordered {
            return self.b.iconst(self.b.pointer(), 0);
        }
        let g = self.cx.global(Global { name: ORDER_TABLE.into(), zeroed: COVER_BYTES, align_log2: 6, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(g, 0))
    }

    fn asks(&mut self, what: DefId, args: &[Value]) {
        if self.b.dead() {
            return;
        }
        let word = self.lay(Ty::USIZE);
        let ops = args
            .iter()
            .map(|v| {
                let v = if self.b.ty(*v).is_ptr() { self.b.number_of(*v) } else { *v };
                Operand { place: Place::Val(Vals::of(&[v])), lay: word, mode: Mode::Read }
            })
            .collect();
        let bool_ = self.lay(Ty::BOOL);
        let answer = self.call_def(what, &[], ops, bool_, None, 0);
        let fine = self.read(answer, bool_)[0];
        let (goes_on, stops) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(stops);
        self.b.branch(fine, goes_on, stops, Hint::Likely);
        self.b.seal(stops);
        self.b.trap(TrapCode::Panic);
        self.b.seal(goes_on);
    }
    fn asks_in_place(&mut self, what: DefId, p: Value, l: Lay, args: &[Value]) {
        let target = self.cx.opts.target;
        let mut parts = vec![];
        let mut at = 0;
        for bytes in [8, 4, 2, 1] {
            while l.size as i64 - at >= bytes && parts.len() <= MOST_PARTS {
                parts.push((at as i32, bytes));
                at += bytes;
            }
        }
        let is_whole = l.align as u64 == l.size as u64;
        let reaches = matches!(target.arch, Arch::X64 | Arch::A64) || is_whole && target.arch == Arch::Rv64;
        if self.b.dead() || !self.is_in_a_loop() || !self.cx.opts.inline || !reaches || target.is_narrow() || target.is_bare() || parts.is_empty() || parts.len() > MOST_PARTS {
            return self.asks(what, args);
        }
        let (fine, asked, known, other) = (self.b.join(0), self.b.join(0), self.b.join(0), self.b.join(0));
        self.b.set_cold(asked);
        self.b.set_cold(other);
        let at = self.b.number_of(p);
        let low = (l.align > 1).then(|| {
            let below = self.b.size(l.align as i64 - 1);
            self.b.bin(BinOp::And, at, below)
        });
        let shift = self.b.size(PIECE_BITS - 4);
        let place = self.b.bin(BinOp::LShr, at, shift);
        let places = self.b.size(0xffff0);
        let place = self.b.bin(BinOp::And, place, places);
        let table = self.watch_table();
        let place = self.b.addr(table, place, 1, 0);
        let key = self.b.ins(Inst::AtomicLoad(Type::I64, place, Order::Acquire));
        let within = self.b.bin(BinOp::Sub, at, key);
        let is_it = if is_whole {
            let piece = self.b.size(-1 << PIECE_BITS);
            self.b.cmp(Cc::Uge, within, piece)
        } else {
            let (piece, last) = (self.b.size(1 << PIECE_BITS), self.b.size((1 << PIECE_BITS) - l.size as i64));
            let within = self.b.bin(BinOp::Add, within, piece);
            self.b.cmp(Cc::Ule, within, last)
        };
        self.b.branch(is_it, known, other, Hint::Likely);
        self.b.seal(other);
        let wrong = low.map_or(key, |low| self.b.bin(BinOp::Or, key, low));
        let (none, first) = (self.b.size(0), self.b.size(FIRST_ADDRESS));
        let is_unmarked = self.b.cmp(Cc::Eq, wrong, none);
        let is_memory = self.b.cmp(Cc::Uge, at, first);
        let mut is_fine = self.b.bin(BinOp::And, is_unmarked, is_memory);
        if !is_whole {
            let (within, last) = (self.b.size((1 << PIECE_BITS) - 1), self.b.size((1 << PIECE_BITS) - l.size as i64));
            let within = self.b.bin(BinOp::And, at, within);
            let is_inside = self.b.cmp(Cc::Ule, within, last);
            is_fine = self.b.bin(BinOp::And, is_fine, is_inside);
        }
        self.b.branch(is_fine, fine, asked, Hint::Likely);
        self.b.seal(known);
        let place = self.b.addr(place, Value::NONE, 1, 8);
        let states = self.b.ins(Inst::AtomicLoad(Type::PTR, place, Order::Acquire));
        let states = self.b.addr(states, within, 1, 0);
        let mut found = Value::NONE;
        for (off, bytes) in parts {
            let ty = Type::int_of_bytes(bytes as u32);
            let one = self.b.load(ty, states, off, Mem::align(bytes.min(l.align as i64) as u32));
            let one = if bytes == 8 { one } else { self.b.cast(CastOp::Zext, Type::I64, one) };
            found = if found.is_none() { one } else { self.b.bin(BinOp::Or, found, one) };
        }
        let not = self.b.size(if l.size <= 4 { BYTES_NOT_TO_READ >> 32 } else { BYTES_NOT_TO_READ });
        let mut wrong = self.b.bin(BinOp::And, found, not);
        if let Some(low) = low {
            wrong = self.b.bin(BinOp::Or, wrong, low);
        }
        let none = self.b.size(0);
        let is_fine = self.b.cmp(Cc::Eq, wrong, none);
        self.b.branch(is_fine, fine, asked, Hint::Likely);
        self.b.seal(asked);
        self.asks(what, args);
        self.b.goto(fine, &[]);
        self.b.seal(fine);
    }
    fn asks_how_far(&mut self, p: Value, bytes: Value) {
        let what = self.cx.lang.watch_within;
        let target = self.cx.opts.target;
        if self.b.dead() || !self.is_in_a_loop() || !self.cx.opts.inline || target.is_narrow() || target.is_bare() {
            return self.asks(what, &[p, bytes]);
        }
        let (fine, asked) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(asked);
        let at = self.b.number_of(p);
        let (spread, shift, reach_bits, most) = (self.b.size(SPREAD), self.b.size(64 - REACHES_BITS), self.b.size(REACH_BITS), self.b.size(1 << REACH_BITS));
        let place = self.b.bin(BinOp::Mul, at, spread);
        let place = self.b.bin(BinOp::LShr, place, shift);
        let table = self.watch_table();
        let place = self.b.addr(table, place, 8, REACH_WORD * 8);
        let word = self.b.ins(Inst::AtomicLoad(Type::I64, place, Order::Acquire));
        let start = self.b.bin(BinOp::Shl, at, reach_bits);
        let known = self.b.bin(BinOp::Sub, word, start);
        let is_known = self.b.cmp(Cc::Ult, known, most);
        let is_inside = self.b.cmp(Cc::Ule, bytes, known);
        let is_fine = self.b.bin(BinOp::And, is_known, is_inside);
        self.b.branch(is_fine, fine, asked, Hint::Likely);
        self.b.seal(asked);
        self.asks(what, &[p, bytes]);
        self.b.goto(fine, &[]);
        self.b.seal(fine);
    }
    fn many(&mut self, l: Lay, count: Value) -> Value {
        let size = self.b.size(l.size as i64);
        self.b.bin(BinOp::Mul, size, count)
    }
    pub fn watch_reads(&mut self, p: Value, t: Ty, count: Option<Value>) {
        if !self.is_watched() {
            return;
        }
        let l = self.solid_lay(t);
        let what = self.cx.lang.watch_reads;
        let (one, align) = (count.is_none(), self.b.size(l.align as i64));
        let count = count.unwrap_or_else(|| self.b.size(1));
        let bytes = self.many(l, count);
        if one { self.asks_in_place(what, p, l, &[p, bytes, align]) } else { self.asks(what, &[p, bytes, align]) }
    }
    fn may_show_raw_memory(&mut self, local: LocalId) -> bool {
        let (def, b) = (self.frames[self.fr].def, self.body());
        let is_made_by_a_call = |mut e: ExprId| {
            while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
                e = x;
            }
            matches!(b.exprs[e].kind, ExprKind::Call { .. } | ExprKind::Intrinsic { op: Intrinsic::SliceFromRaw | Intrinsic::MutSliceFromRaw | Intrinsic::PtrPeek, .. })
        };
        let found = self.raw_views.entry(def).or_insert_with(|| {
            let bound = |s: &Stmt| match s.kind {
                StmtKind::Let { pat, init, .. } if init.is_some() && is_made_by_a_call(init) => if let PatKind::Bind { local, .. } = b.pats[pat].kind { Some(local) } else { None },
                _ => None,
            };
            b.stmts.raw.iter().filter_map(bound).collect()
        });
        found.contains(&local)
    }
    pub fn watch_a_view(&mut self, local: LocalId, p: Place, l: Lay) {
        if !self.is_watched() || !self.may_show_raw_memory(local) {
            return;
        }
        let is_lent = matches!(self.body().locals[local].kind, LocalKind::Borrow | LocalKind::MutBorrow);
        let (at, bytes) = match l.ty.kind() {
            TyKind::Str | TyKind::Slice(_) => {
                let of = if let TyKind::Slice(t) = l.ty.kind() { t } else { Ty::U8 };
                let v = self.read(p, l);
                let of = self.solid_lay(of);
                (v[0], self.many(of, v[1]))
            }
            TyKind::View(_) | TyKind::MutRef(_) => {
                let (Place::Mem(a), l) = self.through_to(p, l, None) else { return };
                (self.pointer(a), self.b.size(l.size as i64))
            }
            _ => {
                let Place::Mem(a) = p else { return };
                if !is_lent || l.size == 0 {
                    return;
                }
                (self.pointer(a), self.b.size(l.size as i64))
            }
        };
        self.asks_how_far(at, bytes);
    }
    fn most_of(&self, t: Ty, l: Lay) -> Option<i64> {
        match (t.kind(), &l.kind) {
            (TyKind::Bool, _) => Some(1),
            (TyKind::Char, _) => Some(LAST_CHAR),
            (_, Kind::Enum { variants, tag: Tag::Direct { .. }, .. }) if l.size <= 4 && l.n() == 1 => Some(variants.len() as i64 - 1),
            _ => None,
        }
    }
    pub fn watch_value(&mut self, p: Value, t: Ty) {
        self.watch_reads(p, t, None);
        if !self.is_watched() {
            return;
        }
        let l = self.solid_lay(t);
        if let Some(most) = self.most_of(t, l) {
            let (size, most) = (self.b.size(l.size as i64), self.b.size(most));
            self.asks(self.cx.lang.watch_below, &[p, size, most]);
        }
    }
    pub fn watch_writes(&mut self, p: Value, t: Ty, count: Option<Value>) {
        if !self.is_watched() {
            return;
        }
        let l = self.solid_lay(t);
        let what = self.cx.lang.watch_writes;
        let (one, align) = (count.is_none(), self.b.size(l.align as i64));
        let count = count.unwrap_or_else(|| self.b.size(1));
        let bytes = self.many(l, count);
        if one { self.asks_in_place(what, p, l, &[p, bytes, align]) } else { self.asks(what, &[p, bytes, align]) }
    }

    pub fn watch_operation(&mut self, op: I, t: Ty, targs: Tys, v: &[Value]) {
        if !self.is_watched() {
            return;
        }
        match op {
            I::PtrAdd => {
                let l = self.solid_lay(t);
                let bytes = self.many(l, v[1]);
                self.asks_how_far(v[0], bytes);
            }
            I::PtrCast => {
                let align = self.solid_lay(targs[1]).align;
                if align > self.solid_lay(t).align {
                    let align = self.b.size(align as i64);
                    self.asks(self.cx.lang.watch_aligned, &[v[0], align]);
                }
            }
            I::PtrCopy | I::PtrMove => {
                let l = self.solid_lay(t);
                if op == I::PtrCopy {
                    let bytes = self.many(l, v[2]);
                    self.asks(self.cx.lang.watch_apart, &[v[0], v[1], bytes]);
                }
                self.watch_reads(v[1], t, Some(v[2]));
                self.watch_writes(v[0], t, Some(v[2]));
            }
            I::PtrSet => self.watch_writes(v[0], Ty::U8, Some(v[2])),
            I::PtrEqBytes | I::PtrCmpBytes => v[..2].iter().for_each(|p| self.watch_reads(*p, Ty::U8, Some(v[2]))),
            I::SliceFromRaw | I::MutSliceFromRaw => {
                self.watch_reads(v[0], t, Some(v[1]));
                let l = self.solid_lay(t);
                if let Some(most) = self.most_of(t, l) {
                    let (size, most) = (self.b.size(l.size as i64), self.b.size(most));
                    self.asks(self.cx.lang.watch_each_below, &[v[0], v[1], size, most]);
                }
            }
            I::SimdLoad | I::SimdStore => {
                let TyKind::ConstInt(lanes) = targs[1].kind() else { return };
                let lanes = self.b.size(lanes as i64);
                if op == I::SimdLoad { self.watch_reads(v[0], t, Some(lanes)) } else { self.watch_writes(v[0], t, Some(lanes)) }
            }
            I::AtomicStore | I::AtomicPut | I::AtomicPublish | I::VolatileStore => self.watch_writes(v[0], t, None),
            I::AtomicLoad | I::AtomicPeek | I::AtomicObserve | I::AtomicTally | I::AtomicAdd | I::AtomicSub | I::AtomicAnd | I::AtomicOr | I::AtomicXchg | I::AtomicCas | I::AtomicChange | I::AtomicReplace | I::VolatileLoad | I::IsWritten => self.watch_reads(v[0], t, None),
            _ => {}
        }
    }

    pub fn watched_allocation(&mut self, service: Ty, method: DefId, ops: Vec<Operand>, l: Lay, dst: Option<Addr>) -> Result<Place, Vec<Operand>> {
        let (lang, p) = (&self.cx.lang, self.cx.p);
        let caller = self.frames[self.fr].def;
        let is_watched = if self.cx.opts.watches_all { self.cx.opts.watched && !self.b.dead() && p.module_of(caller) != p.module_of(lang.watch_alloc) } else { self.is_watched() };
        if !is_watched || !matches!(service.kind(), TyKind::Service(d, _) if d == lang.alloc) || !self.env_type(service).is_some_and(|r| self.cx.is_arena(r) || self.cx.is_a_heap(r) || r == self.cx.elsewhere_record()) {
            return Err(ops);
        }
        let twin = match (p.defs[method].name.as_str(), p.is_trusted(caller)) {
            ("alloc", true) => lang.watch_alloc,
            ("alloc", false) => lang.watch_alloc_written,
            ("grow", true) => lang.watch_grow,
            ("grow", false) => lang.watch_grow_written,
            ("free", _) => lang.watch_free,
            _ => return Err(ops),
        };
        let owned = lang.watch_owned;
        if ![lang.watch_alloc, lang.watch_alloc_written].contains(&twin) {
            let (p, size) = (self.read(ops[0].place.clone(), ops[0].lay)[0], self.read(ops[1].place.clone(), ops[1].lay)[0]);
            self.asks(owned, &[p, size]);
        }
        Ok(self.call_def(twin, &[], ops, l, dst, 0))
    }
    fn is_within_an_own_alloc(&self) -> bool {
        let (p, alloc) = (self.cx.p, self.cx.lang.alloc);
        let caller = self.frames[self.fr].def;
        let makes_an_alloc = |i: &Impl| matches!(i.of, ImplOf::Service(d, _) if d == alloc);
        let around = p.impls.get(&p.defs[caller].parent);
        let is_lent_one = p.fns.get(&caller).is_some_and(|s| s.needs.iter().any(|n| matches!(n.kind(), TyKind::Service(d, _) if d == alloc)));
        let module = p.module_of(caller);
        around.is_some_and(makes_an_alloc) || (is_lent_one || around.is_some()) && p.impls.iter().any(|(d, i)| makes_an_alloc(i) && p.module_of(*d) == module && (is_lent_one || around.is_some_and(|a| a.ty == i.ty)))
    }
    fn number_given(&mut self, o: &Operand) -> Value {
        let v = self.read(o.place.clone(), o.lay)[0];
        if self.b.ty(v).is_ptr() { self.b.number_of(v) } else { v }
    }
    pub fn before_own_alloc(&mut self, service: Ty, handler: Ty, method: DefId, ops: &[Operand]) -> OwnAlloc {
        let p = self.cx.p;
        let is_own = self.cx.opts.watched && !self.b.dead() && matches!(service.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc) && matches!(handler.kind(), TyKind::Adt(d, _) if !p.is_std(d));
        let name = p.defs[method].name;
        if !is_own || !["alloc", "alloc_zeroed", "grow", "free"].contains(&name.as_str()) || self.is_within_an_own_alloc() {
            return OwnAlloc::Nothing;
        }
        let given: Vec<Value> = ops.iter().map(|o| self.number_given(o)).collect();
        if ops.len() == 2 {
            return OwnAlloc::Hands { size: given[0], align: given[1], zeroed: name.as_str() == "alloc_zeroed" };
        }
        self.asks(self.cx.lang.watch_given_up, &given[..2]);
        if ops.len() < 4 || self.b.dead() {
            return OwnAlloc::Nothing;
        }
        let word = self.lay(Ty::USIZE);
        let known = given[..2].iter().map(|v| Operand { place: Place::Val(Vals::of(&[*v])), lay: word, mode: Mode::Read }).collect();
        let sum = self.call_def(self.cx.lang.watch_sum, &[], known, word, None, 0);
        OwnAlloc::Grows { old: given[1], new: given[2], align: given[3], sum: self.read(sum, word)[0] }
    }
    pub fn after_own_alloc(&mut self, what: OwnAlloc, r: Place, l: Lay) -> Place {
        if self.b.dead() || matches!(what, OwnAlloc::Nothing) {
            return r;
        }
        let at = self.read(r.clone(), l)[0];
        let at = self.b.number_of(at);
        let lang = &self.cx.lang;
        let handed = if self.cx.p.is_trusted(self.frames[self.fr].def) { lang.watch_handed } else { lang.watch_handed_written };
        let (carried, zeros) = (lang.watch_carried, lang.watch_zeros);
        match what {
            OwnAlloc::Nothing => {}
            OwnAlloc::Hands { size, align, zeroed } => {
                self.asks(handed, &[at, size, align]);
                if zeroed {
                    self.asks(zeros, &[at, size]);
                }
            }
            OwnAlloc::Grows { old, new, align, sum } => {
                self.asks(handed, &[at, new, align]);
                self.asks(carried, &[at, old, sum]);
            }
        }
        r
    }
}
