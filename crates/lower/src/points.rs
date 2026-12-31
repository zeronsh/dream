use crate::fx::*;
use crate::ssa::JoinId;
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::{BinOp, CastOp, Cc, Global, Hint, Inst, Mem, Order, Type, Value};
use dream_thir::*;
use std::sync::atomic::{AtomicBool, Ordering};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Event {
    Step,
    Runs,
    True,
    False,
    Checked(u8),
    Met,
    Assumed,
}

#[derive(Debug)]
pub struct Point {
    pub def: DefId,
    pub event: Event,
    pub span: Span,
    pub in_code: AtomicBool,
}

#[derive(Default, Debug)]
pub struct Points {
    pub list: Vec<Point>,
    of: FxHashMap<(DefId, u32, Event), u32>,
    measured: FxHashSet<DefId>,
}

impl Points {
    pub fn add(&mut self, def: DefId, at: u32, event: Event, span: Span) -> usize {
        self.measured.insert(def);
        let new = self.list.len() as u32;
        let n = *self.of.entry((def, at, event)).or_insert(new);
        if n == new {
            self.list.push(Point { def, event, span, in_code: AtomicBool::new(false) });
        }
        n as usize
    }
    pub fn bytes(&self) -> usize {
        self.list.len().max(1)
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    #[inline]
    fn point(&self, at: u32, event: Event) -> Option<u32> {
        self.cx.opts.points?.of.get(&(self.frames[self.fr].def, at, event)).copied()
    }
    pub fn points_table(&mut self) -> Value {
        let g = self.cx.global(Global { name: "std.rt.points".into(), zeroed: 8, align_log2: 3, writable: true, ..Global::default() });
        self.b.ins(Inst::GlobalAddr(g, 0))
    }
    #[inline]
    pub fn reach(&mut self, at: u32, event: Event) {
        if self.cx.opts.points.is_some() {
            self.reach_point(at, event);
        }
    }
    fn reach_point(&mut self, at: u32, event: Event) {
        let Some(n) = self.point(at, event).filter(|_| !self.b.dead()) else { return };
        let points = self.cx.opts.points.unwrap();
        points.list[n as usize].in_code.store(true, Ordering::Relaxed);
        let place = self.points_table();
        let all = self.b.ins(Inst::Load(Type::PTR, place, 0, Mem::natural(Type::PTR)));
        let word = self.b.cast(CastOp::PtrToInt, Type::I64, all);
        let zero = self.b.i64(0);
        let is_shared = self.b.cmp(Cc::Ne, word, zero);
        let (asks, first, goes_on) = (self.b.join(0), self.b.join(0), self.b.join(0));
        self.b.set_cold(first);
        self.b.branch(is_shared, asks, goes_on, Hint::Likely);
        self.b.seal(asks);
        let at = self.b.i64(n as i64);
        let at = self.b.bin(BinOp::Add, word, at);
        let at = self.b.cast(CastOp::IntToPtr, Type::PTR, at);
        let seen = self.b.ins(Inst::AtomicLoad(Type::I8, at, Order::Relaxed));
        let zero = self.b.iconst(Type::I8, 0);
        let is_new = self.b.cmp(Cc::Eq, seen, zero);
        self.b.branch(is_new, first, goes_on, Hint::Unlikely);
        self.b.seal(first);
        let one = self.b.iconst(Type::I8, 1);
        self.b.emit(Inst::AtomicStore(one, at, Order::Relaxed));
        self.b.goto(goes_on, &[]);
        self.b.seal(goes_on);
    }
    pub fn keeps_ways_of(&self, e: ExprId) -> bool {
        self.cx.opts.points.is_some_and(|p| p.measured.contains(&self.frames[self.fr].def)) && crate::scan::asks_a_local(self.body(), e)
    }
    pub fn reach_way(&mut self, e: ExprId, holds: bool, to: JoinId) -> JoinId {
        let event = if holds { Event::True } else { Event::False };
        if self.point(e.0, event).is_none() { to } else { self.b.join(0) }
    }
    pub fn pass_way(&mut self, e: ExprId, holds: bool, way: JoinId, to: JoinId) {
        if way != to {
            self.b.seal(way);
            self.reach(e.0, if holds { Event::True } else { Event::False });
            self.b.goto(to, &[]);
        }
    }
}
