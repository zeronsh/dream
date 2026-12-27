use crate::call::Operand;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_base::{List, Symbol};
use dream_ir::{BinOp as B, Cc, Inst, Mem, Type, Value};
use dream_thir::*;

const WRITE_WORD: i32 = 1;
const OTHER_WORD: i32 = 6;
const ROOM_FOR_TEXTS: i64 = 4 << 20;
const LEFT_OVER: i64 = 128 << 10;
const INLINE_LITERAL: usize = 32;
const INLINE_LITERAL_IN_WASM: usize = 8;
const LONGEST_DECIMAL: usize = 21;
const LONGEST_INT: usize = 80;
const MOST_PADDING: u64 = 64;
const LONGEST_FLOAT: usize = 400;
const FEW_BYTES: usize = 4;
const KIND_SHIFT: u32 = 26;
const KIND: u64 = 0xff << KIND_SHIFT;
const ONLY_WHERE: u64 = 0x1f_ffff | 3 << 21 | KIND | 0xffff << 34;

pub struct Writer {
    thread: Value,
    at: Option<Value>,
    dirty: bool,
    covered: bool,
    unchecked: bool,
    by_calls: bool,
}

enum Piece {
    Text(Symbol),
    Value { op: Operand, spec: Option<u64> },
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    fn thread_word(&mut self, w: i32) -> Value {
        let t = self.b.ins(Inst::ThreadPtr);
        let word = self.b.word();
        self.b.load(word, t, self.b.word_at(w), Mem::natural(word))
    }
    fn set_thread_word(&mut self, w: i32, v: Value) {
        if !self.b.dead() {
            let t = self.b.ins(Inst::ThreadPtr);
            self.b.store(v, t, self.b.word_at(w), Mem::natural(self.b.word()));
        }
    }
    pub fn release_scratch(&mut self, start: Value) {
        self.set_thread_word(OTHER_WORD, start);
    }
    pub fn scratch_mark(&mut self) -> Value {
        self.thread_word(OTHER_WORD)
    }
    pub fn uses_scratch(&self, e: ExprId) -> bool {
        self.frames[self.fr].info.scratch.contains(e.0 as usize)
    }
    pub fn with_scratch(&mut self, e: ExprId, f: impl FnOnce(&mut Self) -> Place) -> Place {
        if self.b.dead() || !self.uses_scratch(e) {
            return f(self);
        }
        let start = self.thread_word(OTHER_WORD);
        let apart = self.texts_apart(e);
        self.push_scope(Scope::Scratch { start, apart });
        let r = f(self);
        self.scopes.pop();
        self.end_texts(start, apart);
        r
    }
    pub fn texts_apart(&mut self, e: ExprId) -> Option<Addr> {
        if self.b.dead() || !self.lends_texts(e) {
            return None;
        }
        let record = self.memory_of_texts(Addr::ptr(Value::NONE)).ty;
        let rl = self.lay(record);
        let at = self.temp(rl).kept();
        let (hl, off) = (rl.fields()[0].lay, rl.fields()[0].off);
        let out = self.frames[self.fr].out;
        let made = self.call_def(self.cx.lang.fmt_texts, &[], vec![], hl, Some(at.add(off)), out);
        if !self.b.dead() {
            self.put(at.add(off), made, hl);
        }
        Some(at)
    }
    pub fn end_texts(&mut self, start: Value, apart: Option<Addr>) {
        if let Some(at) = apart
            && !self.b.dead()
        {
            let node = self.memory_of_texts(at);
            self.release_handler(Ty::tuple(&[node.service, node.ty]), at);
        }
        self.release_scratch(start);
    }
    fn memory_of_texts(&self, at: Addr) -> EnvNode {
        let lang = &self.cx.lang;
        let service = Ty::new(TyKind::Service(lang.alloc, &[]));
        let ty = self.cx.handler_type(service, Ty::adt(lang.arena, &[]), &|_| None);
        EnvNode { service, ty, addr: Some(at), parent: NO_ENV, by: Provider::Caller }
    }

    fn pieces(&mut self, parts: List<InterpPart>) -> Vec<Piece> {
        let parts = &self.body().interp[parts];
        let mut ops = vec![];
        order::parts(parts, &mut |_, _, x| ops.push(self.argument(x, Mode::Read)));
        let mut ops = ops.into_iter();
        parts
            .iter()
            .map(|p| match *p {
                InterpPart::Lit(s) => Piece::Text(s),
                InterpPart::Expr { spec, .. } => {
                    let bits = if spec == dream_base::sym::EMPTY { None } else { Some(format_spec(spec.as_str()).unwrap_or(0)) };
                    Piece::Value { op: ops.next().unwrap(), spec: bits }
                }
            })
            .collect()
    }
    pub fn append_parts(&mut self, parts: List<InterpPart>) {
        let pieces = self.pieces(parts);
        self.append(pieces, false);
    }
    fn append(&mut self, pieces: Vec<Piece>, has_room: bool) {
        if self.b.dead() {
            return;
        }
        let mut w = self.writer();
        let checks_ahead = self.cx.opts.target.is_wasm() && !has_room && !w.by_calls;
        let mut covered = 0;
        for (i, p) in pieces.iter().enumerate() {
            if checks_ahead && i >= covered {
                covered = i + self.check_ahead(&mut w, &pieces[i..]);
            }
            w.covered = has_room || i < covered;
            match *p {
                Piece::Text(s) => self.write_literal(&mut w, s.as_str().as_bytes()),
                Piece::Value { op, spec } => self.write_value(&mut w, op, spec),
            }
            if self.b.dead() {
                return;
            }
        }
        self.flush(&mut w);
    }
    fn check_ahead(&mut self, w: &mut Writer, pieces: &[Piece]) -> usize {
        let bounded: Vec<i64> = pieces.iter().map_while(|p| self.most_bytes(p)).collect();
        let texts: Vec<Value> = pieces[..bounded.len()].iter().filter_map(|p| self.count_of_text(p)).collect();
        let known: i64 = bounded.iter().sum();
        if known == 0 && texts.is_empty() {
            return bounded.len();
        }
        let at = self.position(w);
        let mut more = self.b.i64(known);
        for n in texts {
            let n = self.b.wide(n);
            more = self.b.bin(B::Add, more, n);
        }
        self.check_room(at, Some(more));
        bounded.len()
    }
    fn most_bytes(&mut self, p: &Piece) -> Option<i64> {
        let most = match *p {
            Piece::Text(s) => Some(s.as_str().len()),
            Piece::Value { op, spec } => {
                let l = self.through(op.place, op.lay).1;
                let longest = self.longest_of(l.ty, spec);
                longest.or_else(|| (spec.is_none() && matches!(l.ty.kind(), TyKind::Float(_))).then_some(LONGEST_FLOAT))
            }
        };
        most.map(|n| n as i64)
    }
    fn count_of_text(&mut self, p: &Piece) -> Option<Value> {
        let Piece::Value { op, spec: None } = *p else { return None };
        let (p, l) = self.through(op.place, op.lay);
        if l.ty == Ty::STR {
            return Some(self.read(p, l)[1]);
        }
        self.is_string(l.ty).then(|| {
            let (p, l) = self.field(p, l, 0);
            self.elements(p, l).1
        })
    }
    pub fn room_for(&mut self, parts: List<InterpPart>) -> Option<usize> {
        let parts = &self.body().interp[parts];
        if parts.iter().all(|p| matches!(p, InterpPart::Lit(_))) {
            return None;
        }
        parts.iter().try_fold(0, |room, p| {
            Some(room + match *p {
                InterpPart::Lit(s) => s.as_str().len(),
                InterpPart::Expr { value, spec, .. } => self.longest_text(value, spec)?,
            })
        })
    }
    fn longest_text(&mut self, value: ExprId, spec: Symbol) -> Option<usize> {
        let mut ty = self.lay_of(value).ty;
        while let TyKind::View(t) = ty.kind() {
            ty = t;
        }
        let spec = if spec == dream_base::sym::EMPTY { None } else { Some(format_spec(spec.as_str())?) };
        self.longest_of(ty, spec)
    }
    fn longest_of(&self, ty: Ty, spec: Option<u64>) -> Option<usize> {
        match ty.kind() {
            TyKind::Int(_) => {
                let width = spec.map_or(0, |s| s >> 34 & 0xffff);
                (width <= MOST_PADDING).then_some(if spec.is_none() { LONGEST_DECIMAL } else { LONGEST_INT + width as usize * 4 })
            }
            TyKind::Bool if spec.is_none() => Some("false".len()),
            TyKind::Char if spec.is_none() => Some(4),
            TyKind::Str if spec.is_none() => Some(0),
            _ if spec.is_none() && self.is_string(ty) => Some(0),
            _ => None,
        }
    }
    pub fn append_to(&mut self, text: Operand, parts: List<InterpPart>, room: usize) {
        let mut pieces = self.pieces(parts);
        if self.b.dead() {
            return;
        }
        let mut texts = vec![];
        for p in &mut pieces {
            if let Piece::Value { op, .. } = p {
                let is_text = self.hold(op);
                if is_text && let Place::Val(v) = &op.place {
                    texts.push((v[0], v[1]));
                }
            }
        }
        let mut room = self.b.size(room as i64);
        for (_, n) in &texts {
            room = self.b.bin(B::Add, room, *n);
        }
        let (place, lay) = self.field(text.place, text.lay, 0);
        let bytes = Operand { place, lay, mode: Mode::Mut };
        let (count, unit) = (self.lay(Ty::USIZE), self.lay(Ty::UNIT));
        let number = |v| Operand { place: Place::Val(Vals::of(&[v])), lay: count, mode: Mode::Read };
        let out = self.frames[self.fr].out;
        let (before, len, _) = self.elements(place, lay);
        let outer = self.call_def(self.cx.lang.fmt_begin_in, &[], vec![bytes, number(room)], count, None, out);
        if self.b.dead() {
            return;
        }
        let outer = self.read(outer, count)[0];
        let after = self.elements(place, lay).0;
        for p in &mut pieces {
            if let Piece::Value { op, .. } = p
                && op.lay.ty == Ty::STR
                && let Place::Val(v) = &op.place
            {
                let (at, n) = (v[0], v[1]);
                let (from, to) = (self.b.number_of(before), self.b.number_of(at));
                let from_start = self.b.bin(B::Sub, to, from);
                let own = self.b.cmp(Cc::Ult, from_start, len);
                let moved = self.b.addr(after, from_start, 1, 0);
                op.place = Place::Val(Vals::of(&[self.b.select(own, moved, at), n]));
            }
        }
        self.append(pieces, true);
        self.call_def(self.cx.lang.fmt_end_in, &[], vec![bytes, number(outer)], unit, None, out);
    }
    fn hold(&mut self, op: &mut Operand) -> bool {
        let (p, l) = self.through(op.place, op.lay);
        let is_text = l.ty == Ty::STR || self.is_string(l.ty);
        let (vals, lay) = if self.is_string(l.ty) {
            let (p, l) = self.field(p, l, 0);
            let (at, n, _) = self.elements(p, l);
            (Vals::of(&[at, n]), self.lay(Ty::STR))
        } else {
            (self.read(p, l), l)
        };
        *op = Operand { place: Place::Val(vals), lay, mode: Mode::Read };
        is_text
    }
    pub fn writer(&mut self) -> Writer {
        let thread = self.b.ins(Inst::ThreadPtr);
        let by_calls = self.cx.opts.target.is_wasm() && self.abi.attrs.small;
        Writer { thread, at: None, dirty: false, covered: false, unchecked: false, by_calls }
    }
    pub fn flush(&mut self, w: &mut Writer) {
        if let Some(at) = w.at.take()
            && w.dirty
            && !self.b.dead()
        {
            if w.unchecked {
                self.check_room(at, None);
            }
            let n = self.b.number_of(at);
            self.b.store(n, w.thread, self.b.word_at(WRITE_WORD), Mem::natural(self.b.word()));
        }
        (w.dirty, w.unchecked) = (false, false);
    }
    fn check_room(&mut self, at: Value, more: Option<Value>) {
        if !self.cx.opts.target.is_wasm() {
            return;
        }
        let wide = Type::I64;
        let at = self.b.number_of(at);
        let mask = self.b.size(ROOM_FOR_TEXTS - 1);
        let into = self.b.bin(B::And, at, mask);
        let (into, most) = (self.b.wide(into), self.b.iconst(wide, ROOM_FOR_TEXTS - LEFT_OVER));
        let end = more.map_or(into, |more| self.b.bin(B::Add, into, more));
        let is_far = self.b.cmp(Cc::Ugt, end, most);
        let (far, on) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(far);
        self.b.branch(is_far, far, on, dream_ir::Hint::Unlikely);
        self.b.seal(far);
        let more = more.unwrap_or_else(|| self.b.i64(0));
        let ops = [(at, Ty::USIZE), (more, Ty::U64)].map(|(v, ty)| Operand { place: Place::Val(Vals::of(&[v])), lay: self.lay(ty), mode: Mode::Read }).to_vec();
        let unit = self.lay(Ty::UNIT);
        self.call_def(self.cx.lang.fmt_check_room, &[], ops, unit, None, 0);
        self.b.goto(on, &[]);
        self.b.seal(on);
    }
    fn position(&mut self, w: &mut Writer) -> Value {
        if let Some(at) = w.at {
            return at;
        }
        let n = self.b.load(self.b.pointer(), w.thread, self.b.word_at(WRITE_WORD), Mem::natural(self.b.word()));
        w.at = Some(n);
        n
    }
    pub fn write_literal(&mut self, w: &mut Writer, s: &[u8]) {
        if s.is_empty() || self.b.dead() {
            return;
        }
        if w.by_calls {
            return self.append_by_call(s);
        }
        let at = self.position(w);
        let is_wasm = self.cx.opts.target.is_wasm();
        if s.len() > if is_wasm { INLINE_LITERAL_IN_WASM } else { INLINE_LITERAL } {
            let n = self.b.i64(s.len() as i64);
            if s.len() > INLINE_LITERAL && !w.covered {
                self.check_room(at, Some(n));
            }
            let v = self.bytes_value(s);
            self.b.emit(Inst::MemCopy(at, v[0], n, 0));
        } else {
            let mut k = 0;
            while k < s.len() {
                let mut n = [8, 4, 2, 1].into_iter().find(|n| k + n <= s.len()).unwrap();
                if is_wasm && s.len() == 7 && k == 4 {
                    (k, n) = (3, 4);
                }
                let mut x = [0; 8];
                x[..n].copy_from_slice(&s[k..k + n]);
                let ty = Type::int_of_bytes(n as u32);
                let c = self.b.iconst(ty, i64::from_le_bytes(x));
                self.b.store(c, at, k as i32, Mem::align(1));
                k += n;
            }
        }
        w.at = Some(self.b.addr(at, Value::NONE, 1, s.len() as i32));
        w.dirty = true;
        w.unchecked |= !w.covered;
    }
    fn append_by_call(&mut self, s: &[u8]) {
        if s.len() <= FEW_BYTES && !s.contains(&0) {
            let mut x = [0; 4];
            x[..s.len()].copy_from_slice(s);
            let x = self.b.iconst(Type::I32, i32::from_le_bytes(x) as i64);
            self.call_append(self.cx.lang.fmt_append_few, Vals::of(&[x]), Ty::U32);
        } else {
            let v = self.bytes_value(s);
            self.call_append(self.cx.lang.fmt_append, v, Ty::STR);
        }
    }
    fn call_append(&mut self, def: DefId, v: Vals, ty: Ty) {
        let op = Operand { place: Place::Val(v), lay: self.lay(ty), mode: Mode::Read };
        let unit = self.lay(Ty::UNIT);
        self.call_def(def, &[], vec![op], unit, None, 0);
    }
    fn write_bytes(&mut self, w: &mut Writer, p: Value, n: Value) {
        if self.b.dead() {
            return;
        }
        if w.by_calls {
            let v = self.pair(p, n);
            return self.call_append(self.cx.lang.fmt_append, v, Ty::STR);
        }
        let at = self.position(w);
        let n = self.b.wide(n);
        if !w.covered {
            self.check_room(at, Some(n));
        }
        self.b.emit(Inst::MemCopy(at, p, n, 0));
        w.at = Some(self.b.addr(at, n, 1, 0));
        w.dirty = true;
        w.unchecked |= !w.covered;
    }

    fn is_string(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Adt(d, _) if d == self.cx.lang.string)
    }
    fn write_value(&mut self, w: &mut Writer, op: Operand, spec: Option<u64>) {
        let (p, l) = self.through(op.place, op.lay);
        if spec.is_none() {
            if l.ty == Ty::STR {
                let v = self.read(p, l);
                return self.write_bytes(w, v[0], v[1]);
            }
            if self.is_string(l.ty) {
                let (p, l) = self.field(p, l, 0);
                let (a, n, _) = self.elements(p, l);
                return self.write_bytes(w, a, n);
            }
        }
        let debug = spec.is_some_and(|s| s >> KIND_SHIFT & 0xff == b'?' as u64);
        let plain = spec.is_none_or(|s| s & !(0xff << KIND_SHIFT) == ' ' as u64) && (debug || spec.is_none());
        self.show(w, p, l, debug, if plain { None } else { spec });
    }

    fn method_of(&self, trait_: DefId, name: &str) -> Option<DefId> {
        self.cx.p.traits.get(&trait_)?.methods.iter().find(|m| m.0.as_str() == name).map(|m| m.1)
    }
    pub fn find_method(&self, trait_: DefId, name: &str, t: Ty) -> Option<(DefId, Tys)> {
        let m = self.method_of(trait_, name)?;
        let args = intern_tys(&[t]);
        if dream_sema::any::dispatches(self.cx.p, m, args) {
            return Some((m, args));
        }
        dream_sema::resolve::find_impl(self.cx.p, trait_, t, &[])?;
        self.resolve_trait(m, intern_tys(&[t]))
    }
    pub fn show(&mut self, w: &mut Writer, p: Place, l: Lay, debug: bool, spec: Option<u64>) {
        let (display, dbg) = (self.cx.lang.display, self.cx.lang.debug);
        let found = match (debug, spec) {
            (false, None) => self.find_method(display, "fmt", l.ty).or_else(|| self.find_method(dbg, "debug", l.ty)),
            (false, Some(_)) => self.find_method(display, "fmt_with", l.ty),
            (true, None) => self.find_method(dbg, "debug", l.ty),
            (true, Some(s)) if matches!(l.ty.kind(), TyKind::Int(_) | TyKind::Float(_)) => return self.show(w, p, l, false, Some(s)),
            (true, Some(s)) if s & !ONLY_WHERE == 0 => return self.show_padded(w, p, l, s),
            (true, Some(_)) => None,
        };
        let unit = self.lay(Ty::UNIT);
        let Some((def, args)) = found else {
            if spec.is_some() {
                return self.unsupported("this way to show a value of this type");
            }
            return self.show_structure(w, p, l, debug);
        };
        self.flush(w);
        let fmt = self.lay(Ty::adt(self.cx.lang.fmt, &[]));
        let mut ops = vec![Operand { place: p, lay: l, mode: Mode::Read }, Operand { place: Self::unit(), lay: fmt, mode: Mode::Mut }];
        if let Some(s) = spec {
            let v = self.b.i64(s as i64);
            let sl = self.lay(Ty::adt(self.cx.lang.spec, &[]));
            ops.push(Operand { place: Place::Val(Vals::of(&[v])), lay: sl, mode: Mode::Read });
        }
        let out = self.frames[self.fr].out;
        self.call_def(def, args, ops, unit, None, out);
    }
    fn show_padded(&mut self, w: &mut Writer, p: Place, l: Lay, spec: u64) {
        self.flush(w);
        let start = self.thread_word(WRITE_WORD);
        self.show(w, p, l, true, None);
        self.flush(w);
        let (unit, fmt, count, how) = (self.lay(Ty::UNIT), self.lay(Ty::adt(self.cx.lang.fmt, &[])), self.lay(Ty::USIZE), self.lay(Ty::adt(self.cx.lang.spec, &[])));
        let spec = self.b.i64(spec as i64);
        let ops = vec![
            Operand { place: Self::unit(), lay: fmt, mode: Mode::Mut },
            Operand { place: Place::Val(Vals::of(&[start])), lay: count, mode: Mode::Read },
            Operand { place: Place::Val(Vals::of(&[spec])), lay: how, mode: Mode::Read },
        ];
        let out = self.frames[self.fr].out;
        self.call_def(self.cx.lang.fmt_pad_left, &[], ops, unit, None, out);
    }
    fn show_structure(&mut self, w: &mut Writer, p: Place, l: Lay, debug: bool) {
        let program = self.cx.p;
        match l.ty.kind() {
            TyKind::Adt(d, _) => {
                let adt = &program.adts[&d];
                if !adt.is_enum {
                    return self.show_fields(w, &adt.variants[0], |s, i| s.field(p, l, i));
                }
                let p = self.settle(p, l);
                let end = self.b.join(0);
                self.flush(w);
                let joins: Vec<(u32, JoinId)> = (0..adt.variants.len() as u32).map(|i| (i, self.b.join(0))).collect();
                self.switch_variant(p, l, &joins, None);
                for (i, j) in joins {
                    self.b.seal(j);
                    if self.b.dead() {
                        continue;
                    }
                    let mut inner = self.writer();
                    self.show_fields(&mut inner, &adt.variants[i as usize], |s, k| s.variant_field(p, l, i, k));
                    self.flush(&mut inner);
                    self.b.goto(end, &[]);
                }
                self.b.seal(end);
                *w = self.writer();
            }
            TyKind::Tuple(ts) => {
                self.write_literal(w, b"(");
                for i in 0..ts.len() as u32 {
                    if i > 0 {
                        self.write_literal(w, b", ");
                    }
                    let (q, ql) = self.field(p, l, i);
                    self.show(w, q, ql, true, None);
                }
                self.write_literal(w, if ts.len() == 1 { b",)" } else { b")" });
            }
            TyKind::ErrorSet(ts) => {
                self.flush(w);
                let end = self.b.join(0);
                let joins: Vec<(u32, JoinId)> = (0..ts.len() as u32).map(|i| (i, self.b.join(0))).collect();
                self.switch_variant(p, l, &joins, None);
                for (i, j) in joins {
                    self.b.seal(j);
                    if self.b.dead() {
                        continue;
                    }
                    let (q, ql) = self.variant_field(p, l, i, 0);
                    let mut inner = self.writer();
                    self.show(&mut inner, q, ql, debug, None);
                    self.flush(&mut inner);
                    self.b.goto(end, &[]);
                }
                self.b.seal(end);
                *w = self.writer();
            }
            _ => self.unsupported(&format!("text for a value of type `{}`", program.ty_str(l.ty))),
        }
    }
    fn show_fields(&mut self, w: &mut Writer, v: &'a Variant, mut get: impl FnMut(&mut Self, u32) -> (Place, Lay)) {
        self.write_literal(w, v.name.as_str().as_bytes());
        let real: Vec<_> = v.fields.iter().enumerate().filter(|f| !self.cx.is_ghost(f.1.ty)).collect();
        if real.is_empty() {
            return;
        }
        self.write_literal(w, if v.tuple { b"(" } else { b" { " });
        for (nth, (i, f)) in real.into_iter().enumerate() {
            if nth > 0 {
                self.write_literal(w, b", ");
            }
            if !v.tuple {
                self.write_literal(w, f.name.as_str().as_bytes());
                self.write_literal(w, b": ");
            }
            let (q, ql) = get(self, i as u32);
            let (q, ql) = self.through(q, ql);
            self.show(w, q, ql, true, None);
        }
        self.write_literal(w, if v.tuple { b")" } else { b" }" });
    }

    fn begin_text(&mut self) -> Value {
        let start = self.thread_word(OTHER_WORD);
        let outer = self.thread_word(WRITE_WORD);
        self.set_thread_word(OTHER_WORD, outer);
        self.set_thread_word(WRITE_WORD, start);
        start
    }
    fn end_text(&mut self, start: Value) -> Vals {
        if self.b.dead() {
            return Vals::dead(2);
        }
        let end = self.thread_word(WRITE_WORD);
        let outer = self.thread_word(OTHER_WORD);
        self.set_thread_word(WRITE_WORD, outer);
        self.set_thread_word(OTHER_WORD, end);
        let p = self.b.pointer_at(start);
        let n = self.b.bin(B::Sub, end, start);
        self.pair(p, n)
    }
    pub fn interp(&mut self, parts: List<InterpPart>, scratch: bool, l: Lay, dst: Option<Addr>) -> Place {
        let literal = match self.body().interp[parts] {
            [] => Some(""),
            [InterpPart::Lit(s)] => Some(s.as_str()),
            _ => None,
        };
        if scratch && let Some(s) = literal {
            return Place::Val(self.str_value(s));
        }
        let pieces = self.pieces(parts);
        if self.b.dead() {
            return self.dead_place(l);
        }
        let start = self.begin_text();
        self.append(pieces, false);
        let apart = self.scopes.iter().rev().find_map(|s| if let Scope::Scratch { apart, .. } = s { Some(*apart) } else { None }).flatten();
        if scratch && apart.is_none() {
            return Place::Val(self.end_text(start));
        }
        if self.b.dead() {
            return self.dead_place(l);
        }
        let p = self.b.pointer_at(start);
        let pl = self.lay(Ty::ptr(Ty::U8));
        let sl = self.lay(Ty::adt(self.cx.lang.string, &[]));
        let out = self.frames[self.fr].out;
        let op = Operand { place: Place::Val(Vals::of(&[p])), lay: pl, mode: Mode::Read };
        let is_whole = !scratch && l.ty == sl.ty;
        let to = if is_whole { dst } else { None };
        let s = match apart.filter(|_| scratch) {
            Some(at) => self.call_with(self.cx.lang.fmt_to_string, &[], vec![op], vec![self.memory_of_texts(at)], sl, to, out),
            None => self.call_def(self.cx.lang.fmt_to_string, &[], vec![op], sl, to, out),
        };
        if is_whole {
            return s;
        }
        let (b, bl) = self.field(s, sl, 0);
        let (a, n, _) = self.elements(b, bl);
        Place::Val(self.pair(a, n))
    }

    pub fn expect(&mut self, e: ExprId, span: dream_base::Span) {
        if let ExprKind::Logic(LogicOp::And, a, b) = self.kind(e) {
            self.expect(a, span);
            return if self.b.dead() { () } else { self.expect(b, span) };
        }
        let loose = self.loose.len();
        let sides = self.sides(e);
        if self.b.dead() {
            return self.loose.truncate(loose);
        }
        let (ok, bad) = (self.b.join(0), self.b.join(0));
        self.b.set_cold(bad);
        match &sides {
            Some((a, b, op)) => {
                let c = match *op {
                    Side::Primitive(op) => self.compare(op, a.place, a.lay, b.place, b.lay),
                    Side::Method { def, args, negate } => {
                        let bl = self.lay(Ty::BOOL);
                        let out = self.frames[self.fr].out;
                        let r = self.call_def(def, args, vec![*a, *b], bl, None, out);
                        let v = self.read(r, bl)[0];
                        if negate { self.b.not(v) } else { v }
                    }
                    Side::Structural { op, negate } => {
                        let v = self.compare(op, a.place, a.lay, b.place, b.lay);
                        if negate { self.b.not(v) } else { v }
                    }
                };
                self.b.branch(c, ok, bad, dream_ir::Hint::Likely);
            }
            None => self.cond(e, ok, bad),
        }
        self.b.seal(bad);
        if !self.b.dead() {
            let mark = self.thread_word(OTHER_WORD);
            let source = self.cx.sources;
            let s = self.body().exprs[e].span;
            let mut args = vec![self.str_value(source.text(s))];
            let (a, b) = match sides {
                Some((a, b, _)) => (self.shown(a), self.shown(b)),
                None => (self.str_value(""), self.str_value("")),
            };
            args.extend([a, b]);
            let place = self.cx.place_of(span);
            args.push(self.str_value(&place));
            let sl = self.lay(Ty::STR);
            let ops = args.iter().map(|v| Operand { place: Place::Val(*v), lay: sl, mode: Mode::Read }).collect();
            let unit = self.lay(Ty::UNIT);
            let out = self.frames[self.fr].out;
            self.call_def(self.cx.lang.expect_failed, &[], ops, unit, None, out);
            self.release_scratch(mark);
            let ret = self.frames[self.fr].ret;
            let Scope::Body { lay, .. } = self.scopes[ret] else { unreachable!() };
            if lay.zero() {
                self.exit(Exit::Return(ret), &[]);
            } else {
                self.b.trap(dream_ir::TrapCode::Expect);
            }
        }
        self.b.seal(ok);
        while self.loose.len() > loose {
            let x = self.loose.pop().unwrap();
            self.run_action(x.frame, x.env, x.action);
        }
    }
    fn shown(&mut self, o: Operand) -> Vals {
        let (p, l) = self.through(o.place, o.lay);
        let known = matches!(l.ty.kind(), TyKind::Adt(..) | TyKind::Tuple(_)) || self.find_method(self.cx.lang.debug, "debug", l.ty).is_some();
        if !known {
            return self.str_value("");
        }
        let start = self.begin_text();
        let mut w = self.writer();
        self.show(&mut w, p, l, true, None);
        self.flush(&mut w);
        self.end_text(start)
    }
    fn sides(&mut self, e: ExprId) -> Option<(Operand, Operand, Side)> {
        match self.kind(e) {
            ExprKind::Binary(op @ (BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), _, a, b) => {
                let (x, y) = self.both(a, b);
                Some((x, y, Side::Primitive(op)))
            }
            ExprKind::Unary(UnOp::Not, _, x) => {
                let (a, b, s) = self.equality(x)?;
                Some((a, b, s.negated()))
            }
            _ => self.equality(e),
        }
    }
    fn equality(&mut self, e: ExprId) -> Option<(Operand, Operand, Side)> {
        let ExprKind::Call { callee, args, .. } = self.kind(e) else { return None };
        let eq = self.cx.lang.eq;
        let (method, targs) = match callee {
            Callee::Trait { method, args, .. } | Callee::Fn { def: method, args } => (method, self.mono_list(args)),
            _ => return None,
        };
        let name = self.cx.p.defs[method].name;
        let parent = self.cx.p.defs[method].parent;
        let of_eq = parent == eq || self.cx.p.impls.get(&parent).is_some_and(|i| matches!(i.of, ImplOf::Trait(t) if t.def == eq));
        if !of_eq || !matches!(name.as_str(), "eq" | "ne") {
            return None;
        }
        let [a, b] = self.body().args[args] else { return None };
        let (x, y) = self.both(a.value, b.value);
        let side = match if parent == eq { self.resolve_trait(method, targs) } else { Some((method, targs)) } {
            Some((def, args)) => Side::Method { def, args, negate: false },
            None => Side::Structural { op: BinOp::Eq, negate: name.as_str() == "ne" },
        };
        Some((x, y, side))
    }
    fn both(&mut self, a: ExprId, b: ExprId) -> (Operand, Operand) {
        (self.argument(a, Mode::Read), self.argument(b, Mode::Read))
    }
}

#[derive(Clone, Copy)]
enum Side {
    Primitive(BinOp),
    Method { def: DefId, args: Tys, negate: bool },
    Structural { op: BinOp, negate: bool },
}
impl Side {
    fn negated(self) -> Side {
        match self {
            Side::Primitive(op) => Side::Structural { op, negate: true },
            Side::Method { def, args, negate } => Side::Method { def, args, negate: !negate },
            Side::Structural { op, negate } => Side::Structural { op, negate: !negate },
        }
    }
}
