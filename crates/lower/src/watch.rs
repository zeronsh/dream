use crate::call::Operand;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_ir::{BinOp, Global, Hint, Inst, TrapCode, Value};
use dream_thir::Intrinsic as I;
use dream_thir::*;

const TABLE_BYTES: u64 = 65536 * 16 + 16;
pub const COVER_TABLE: &str = "std.fuzz.table";
pub const COVER_BYTES: u64 = 64;
pub const ORDER_TABLE: &str = "std.orders.table";
const POWERS_BYTES: u64 = 1334 * 8;
const LAST_CHAR: i64 = 0x10_ffff;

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
    fn many(&mut self, l: Lay, count: Value) -> Value {
        let size = self.b.size(l.size as i64);
        self.b.bin(BinOp::Mul, size, count)
    }
    pub fn watch_reads(&mut self, p: Value, t: Ty, count: Option<Value>) {
        if !self.is_watched() {
            return;
        }
        let l = self.solid_lay(t);
        let count = count.unwrap_or_else(|| self.b.size(1));
        let (bytes, align) = (self.many(l, count), self.b.size(l.align as i64));
        self.asks(self.cx.lang.watch_reads, &[p, bytes, align]);
    }
    pub fn watch_value(&mut self, p: Value, t: Ty) {
        self.watch_reads(p, t, None);
        let l = self.solid_lay(t);
        let most = match (t.kind(), &l.kind) {
            _ if !self.is_watched() => None,
            (TyKind::Bool, _) => Some(1),
            (TyKind::Char, _) => Some(LAST_CHAR),
            (_, Kind::Enum { variants, tag: Tag::Direct { .. }, .. }) if l.size <= 4 && l.n() == 1 => Some(variants.len() as i64 - 1),
            _ => None,
        };
        if let Some(most) = most {
            let (size, most) = (self.b.size(l.size as i64), self.b.size(most));
            self.asks(self.cx.lang.watch_below, &[p, size, most]);
        }
    }
    pub fn watch_writes(&mut self, p: Value, t: Ty, count: Option<Value>) {
        if !self.is_watched() {
            return;
        }
        let l = self.solid_lay(t);
        let count = count.unwrap_or_else(|| self.b.size(1));
        let (bytes, align) = (self.many(l, count), self.b.size(l.align as i64));
        self.asks(self.cx.lang.watch_writes, &[p, bytes, align]);
    }

    pub fn watch_operation(&mut self, op: I, t: Ty, targs: Tys, v: &[Value]) {
        if !self.is_watched() {
            return;
        }
        match op {
            I::PtrAdd => {
                let l = self.solid_lay(t);
                let bytes = self.many(l, v[1]);
                self.asks(self.cx.lang.watch_within, &[v[0], bytes]);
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
            I::SliceFromRaw | I::MutSliceFromRaw => self.watch_reads(v[0], t, Some(v[1])),
            I::SimdLoad | I::SimdStore => {
                let TyKind::ConstInt(lanes) = targs[1].kind() else { return };
                let lanes = self.b.size(lanes as i64);
                if op == I::SimdLoad { self.watch_reads(v[0], t, Some(lanes)) } else { self.watch_writes(v[0], t, Some(lanes)) }
            }
            I::AtomicStore | I::AtomicPut | I::AtomicPublish | I::VolatileStore => self.watch_writes(v[0], t, None),
            I::AtomicLoad | I::AtomicPeek | I::AtomicObserve | I::AtomicTally | I::AtomicAdd | I::AtomicSub | I::AtomicAnd | I::AtomicOr | I::AtomicXchg | I::AtomicCas | I::AtomicChange | I::AtomicReplace | I::VolatileLoad => self.watch_reads(v[0], t, None),
            _ => {}
        }
    }

    pub fn watched_allocation(&mut self, service: Ty, method: DefId, ops: Vec<Operand>, l: Lay, dst: Option<Addr>) -> Result<Place, Vec<Operand>> {
        let (lang, p) = (&self.cx.lang, self.cx.p);
        let caller = self.frames[self.fr].def;
        let is_watched = if self.cx.opts.watches_all { self.cx.opts.watched && !self.b.dead() && p.module_of(caller) != p.module_of(lang.watch_alloc) } else { self.is_watched() };
        if !is_watched || !matches!(service.kind(), TyKind::Service(d, _) if d == lang.alloc) || !self.env_type(service).is_some_and(|r| self.cx.is_arena(r) || self.cx.is_heap(r)) {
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
}
