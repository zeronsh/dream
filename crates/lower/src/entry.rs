use crate::homes::Mark;
use crate::abi::Pass;
use crate::call::Operand;
use crate::consts::WHOLE;
use crate::cx::*;
use crate::fx::*;
use crate::homes::Record;
use crate::layout::*;
use crate::ssa::*;
use crate::told::apart;
use dream_base::{Diag, FxHashMap, IndexVec};
use dream_ir::{BlockOp, FuncDecl, FuncId, Function, Mem, Sig, Sym, Type};
use dream_obj::{AT_LOAD, AT_UNLOAD, Form, Os, OwnPlace, WORDS_OF_LIBC_ON_FREEBSD};
use dream_thir::reads::{Reads, replay, separately};
use dream_thir::*;

pub struct Compiled {
    pub f: Function,
    pub sigs: Vec<Sig>,
    pub uses: Vec<Sym>,
    pub reads: Reads,
    pub record: Option<Box<Record>>,
    pub warnings: Vec<dream_base::Diag>,
}

pub fn compile(cx: &Cx, cache: &mut Cache, key: InstKey) -> Compiled {
    let ((mut c, reads), warnings) = apart(|| separately(|| translate(cx, cache, key)));
    if !cx.opts.card {
        c.f.choose_in_loops(|_| true);
    }
    if c.f.passes_wide(dream_ir::Type::MAX_PASSED_BYTES) {
        c.f = c.f.passed_in_halves(dream_ir::Type::MAX_PASSED_BYTES);
        c.sigs = c.sigs.iter().map(|s| s.passed_in_halves(dream_ir::Type::MAX_PASSED_BYTES)).collect();
        c.record = None;
    }
    let mut uses = match key.part {
        Part::Exports => vec![],
        _ if cx.opts.only_uses => std::mem::take(&mut c.uses),
        _ => crate::uses_of(&c.f),
    };
    let mut also = |def: DefId, part: Part| uses.push(Sym::Func(cx.inst(InstKey { def, part, args: &[] }).0));
    if key.part == Part::Exports || key.part == Part::Entry && cx.opts.target.is_wasm() {
        cx.exports().for_each(|(def, _)| also(def, Part::Called));
    }
    if key.part == Part::Exports && cx.opts.asks_ready.is_some() {
        also(DefId::NONE, Part::Ready);
    }
    if cx.opts.shared_blocks && matches!(key.part, Part::Entry | Part::TestEntry | Part::Exports) {
        BlockOp::ALL.iter().for_each(|op| also(DefId::NONE, Part::Block(*op)));
    }
    if matches!(key.part, Part::Exports | Part::Entry | Part::TestEntry) && cx.opts.target.is_wasm() {
        uses.push(dream_ir::Sym::Func(cx.inst(InstKey { def: cx.lang.rt_trapped, part: Part::Fn, args: &[] }).0));
    }
    if key.part == Part::TestEntry && cx.opts.target.is_wasm() {
        uses.push(dream_ir::Sym::Func(cx.inst(InstKey { def: DefId::NONE, part: Part::TestsPlace, args: &[] }).0));
    }
    if matches!(key.part, Part::Entry | Part::TestEntry) && cx.built_for.os == Os::FreeBsd && cx.built_for.form == Form::Hosted {
        uses.extend(WORDS_OF_LIBC_ON_FREEBSD.map(|symbol| {
            let name = OwnPlace { symbol, ..OwnPlace::default() }.name("libc");
            dream_ir::Sym::Global(cx.global(dream_ir::Global { name, zeroed: 8, align_log2: 3, writable: true, ..Default::default() }))
        }));
    }
    if key.part == Part::Exports {
        for (moment, section) in [(Moment::Loaded, AT_LOAD), (Moment::Unloaded, AT_UNLOAD)] {
            let known = |def: DefId| cx.built_for.os.has_elf_programs() || !cx.p.is_std(def);
            let called = cx.p.of_c().filter(|(def, s)| matches!(s.c, Some(CFn::Called { moment: m, .. }) if m == moment) && known(*def)).map(|f| f.0);
            let mut called: Vec<DefId> = called.collect();
            if called.is_empty() {
                continue;
            }
            called.sort();
            let relocs: Vec<_> = called.iter().enumerate().map(|(i, def)| (i as u32 * 8, dream_ir::Sym::Func(cx.inst(InstKey { def: *def, part: Part::Called, args: &[] }).0), 0)).collect();
            let name = OwnPlace { section, ..OwnPlace::default() }.name("called");
            uses.push(dream_ir::Sym::Global(cx.global(dream_ir::Global { name, data: vec![0; 8 * called.len()], align_log2: 3, writable: true, relocs, ..Default::default() })));
        }
        uses.extend(cx.places().map(|(def, _)| dream_ir::Sym::Func(cx.inst(InstKey { def, part: Part::Fn, args: &[] }).0)));
    }
    Compiled { reads, uses, warnings, ..c }
}

fn made_before(cx: &Cx, f: &Function, sigs: &[Sig]) -> Compiled {
    let (f, sigs, uses) = if cx.opts.only_uses { (Function::default(), vec![], crate::uses_of(f)) } else { (f.clone(), sigs.to_vec(), vec![]) };
    Compiled { f, sigs, uses, reads: Reads::default(), record: None, warnings: vec![] }
}

fn translate(cx: &Cx, cache: &mut Cache, key: InstKey) -> Compiled {
    if let Part::Block(op) = key.part {
        return made_before(cx, &op.function(), &[]);
    }
    if key.part == Part::Early {
        let card = cx.cards.lock().unwrap().get(&key.def).cloned().flatten().unwrap();
        replay(&card.reads);
        return made_before(cx, card.early.as_ref().unwrap(), &[]);
    }
    let iterator = || Ty::new(TyKind::Opaque(key.def, key.args));
    if key.part == Part::State || key.part == Part::Next && !cx.is_boxed(iterator()) {
        let m = cx.machine(iterator());
        return made_before(cx, &m.f, &m.sigs);
    }
    lower_body(cx, cache, key, false).or_else(|| lower_body(cx, cache, key, true)).unwrap()
}

fn lower_body(cx: &Cx, cache: &mut Cache, key: InstKey, in_memory: bool) -> Option<Compiled> {
    let abi = cx.inst(key).1;
    if abi.attrs.align_log2 > 0 && cx.opts.target.is_wasm() {
        let name = &cx.p.defs[key.def].name;
        let d = Diag::warning("W0529", cx.p.defs[key.def].span, format!("`@align` on `{name}` means nothing in WebAssembly"));
        crate::told::tell(d.note("where the code of a function lies is up to the engine that runs the module"));
    }
    let mut fx = Fx::new(cx, cache, abi);
    fx.in_memory = in_memory;
    fx.is_apart = matches!(key.part, Part::Closure(_) | Part::OwnedCode(_) | Part::Held { .. });
    if cx.opts.record {
        fx.b.sites = Some(Default::default());
    }
    fx.b.span = cx.placed(cx.p.defs.get(key.def).map_or(dream_base::Span::NONE, |d| d.span));
    fx.whole = (!abi.ret_words.is_empty()).then(|| fx.temp(abi.ret).kept());
    let dst = abi.ret_ptr.map(|i| Addr::ptr(fx.b.param(i as usize))).or(fx.whole);
    fx.push_scope(Scope::Body { join: None, dst, lay: abi.ret });
    match key.part {
        Part::Fn | Part::Handed if cx.dispatches(&key) => fx.dispatch(key),
        Part::Fn | Part::Lent | Part::Chained => fx.function(key),
        Part::Named => fx.b.trap(dream_ir::TrapCode::Unreachable),
        Part::Behind => fx.adapter(key),
        Part::Closure(id) => fx.closure(key, id, Captures::Given),
        Part::OwnedCode(id) => fx.closure(key, id, Captures::Behind),
        Part::Interrupt { closure, line } => fx.interrupt_entry(key, closure, line),
        Part::Interrupted { closure, line } => fx.interrupted(key, closure, line),
        Part::Ended { closure, gets_code } => fx.ended(key, closure, gets_code),
        Part::Held { id, given } => fx.held(key, id, given as usize),
        Part::ItemCode => fx.item_code(key),
        Part::Entry => fx.program_entry(Some(key.def)),
        Part::TestEntry => fx.program_entry(None),
        Part::TestTable => fx.test_table(),
        Part::SomeTests(group) => {
            let i = fx.b.param(fx.abi.params[0].at as usize);
            fx.some_tests(i, &cx.some_tests(group));
        }
        Part::TestsPlace => fx.tests_place(),
        Part::Attaches(for_this_call, _) => fx.attaches(for_this_call),
        Part::Ready => fx.tells_ready(),
        Part::Called | Part::Rescued | Part::Served { .. } => fx.called_from_c(key),
        Part::Exports => fx.b.ret(&[]),
        Part::Away(name, sig) | Part::AwayOnStack(name, sig) => fx.call_away(name, sig),
        Part::Through(name, sig) => fx.call_through(name, sig),
        Part::ConstEval(k) => fx.const_eval(key, k),
        Part::Next => fx.boxed_next(key),
        Part::State | Part::Extern(..) | Part::Import(..) | Part::Handed | Part::Block(_) | Part::Early => unreachable!(),
    }
    if fx.starts_over {
        return None;
    }
    fx.tell_kept_texts();
    let mut record = fx.record();
    let Fx { b, sigs, .. } = fx;
    let (f, forward) = b.take();
    if cx.opts.only_uses {
        let uses = crate::finish::uses(&f, &forward);
        crate::ssa::use_again(f);
        return Some(Compiled { f: Function::default(), sigs: vec![], uses, reads: Reads::default(), record: None, warnings: vec![] });
    }
    let choices = (cx.opts.choices && record.is_none()).then_some(crate::choose::Choices { sources: cx.sources });
    let f = crate::finish::finish_with(f, &forward, &mut [], &mut vec![], choices, record.as_deref_mut());
    Some(Compiled { f, sigs, uses: vec![], reads: Reads::default(), record, warnings: vec![] })
}

#[derive(Clone, Copy, PartialEq)]
enum Captures {
    Given,
    Behind,
    Held,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn incoming(&mut self, i: usize, pinned: bool) -> Place {
        let p = self.abi.params[i];
        let at = p.at as usize;
        match p.pass {
            Pass::Pointer => Place::Mem(Addr::ptr(self.b.param(at))),
            Pass::Value => Place::Val((0..p.lay.n()).map(|k| self.b.param(at + k)).collect()),
            Pass::InOut => {
                let v: Vals = (0..p.lay.n()).map(|k| self.b.param(at + k)).collect();
                let place = if pinned {
                    let t = self.temp(p.lay).kept();
                    self.store_all(t, p.lay, &v);
                    Place::Mem(t)
                } else {
                    self.new_vars(p.lay, &v)
                };
                self.outs.push(Bind { place, lay: p.lay });
                place
            }
        }
    }
    pub fn handler_params(&mut self) -> u32 {
        self.handler_params_by(|_| Provider::Caller)
    }
    fn handler_params_by(&mut self, by: impl Fn(usize) -> Provider) -> u32 {
        let mut env = NO_ENV;
        for (k, h) in self.abi.handlers.iter().enumerate() {
            let addr = h.at.map(|i| Addr::ptr(self.b.param(i as usize)));
            env = self.env_push_by(by(k), env, h.service, h.ty, addr);
        }
        env
    }
    fn function(&mut self, key: InstKey) {
        let left_out = self.cx.leaves_out(&key);
        let env = self.handler_params();
        if self.cx.bodies.body(key.def).is_none() {
            let path = self.cx.p.path(key.def);
            if ["std.macros.", "std.package."].iter().any(|m| path.starts_with(m)) {
                self.errors += 1;
                self.cx.error("E0900", self.cx.p.defs[key.def].span, format!("`{path}` runs only in a macro and in what a macro calls: constants and `comptime` know no tokens and no code"));
                return self.b.trap(dream_ir::TrapCode::Unreachable);
            }
            return self.unsupported(&format!("calling `{path}`, which has no checked body,"));
        }
        let frame = self.new_frame(key.def, key.args, env, 0, 0);
        self.go(frame);
        if key.part == Part::Lent {
            self.frames[frame].ends = crate::parts::ends(self.body());
        }
        self.active.push(key.def);
        let body = self.body();
        self.b.make_room(body.exprs.len());
        let compares_whole = self.cx.p.impls.get(&self.cx.p.defs[key.def].parent).is_some_and(|i| matches!(i.of, ImplOf::Trait(t) if t.def == self.cx.lang.eq));
        let before = self.b.f.insts.len();
        self.marked(Mark::Enters, |s| {
            for (i, l) in body.params.iter().enumerate() {
                let pinned = s.frames[s.fr].info.pinned.contains(l.0 as usize);
                let place = s.incoming(i, pinned);
                let p = s.abi.params[i];
                if compares_whole && let (Pass::Pointer, Place::Mem(at)) = (p.pass, &place) {
                    s.assume_whole(*at, p.lay);
                }
                if s.frames[s.fr].info.loops > 0 && matches!(p.pass, Pass::Value) && matches!(p.lay.ty.kind(), TyKind::Slice(_) | TyKind::Str) {
                    let (ptr, n, el) = s.elements(place.clone(), p.lay);
                    s.assume_mapped(ptr, n, el);
                }
                s.declare(*l, place, p.lay, p.mode == Mode::Move);
            }
        });
        self.keep_entry(before);
        if left_out {
            return self.return_place(Self::unit());
        }
        self.claim_all(&body.requires);
        let Scope::Body { dst, .. } = self.scopes[0] else { unreachable!() };
        let r = self.eval_body(dst);
        self.return_place(r);
    }
    fn closure(&mut self, key: InstKey, id: u32, captures: Captures) {
        self.closure_part(key.def, id, key.args, key.args, NO_ENV, captures);
    }
    fn held(&mut self, key: InstKey, id: u32, given: usize) {
        let own = intern_tys(&key.args[..key.args.len() - given]);
        let declared = &self.cx.bodies.body(key.def).unwrap().closures[ClosureId(id)].given;
        let env = self.handler_params_by(|k| declared.get(k).map_or(Provider::Other, |g| Provider::Handler(g.1)));
        let all = intern_tys(&key.args[..own.len() + declared.len()]);
        self.closure_part(key.def, id, all, own, env, Captures::Held);
    }
    fn closure_part(&mut self, def: DefId, id: u32, all: Tys, own: Tys, given: u32, captures: Captures) {
        let frame = self.part_frame(def, all);
        self.frames[frame].is_lent |= captures == Captures::Held && self.envs.get(given as usize).is_some_and(|n| n.ty == self.cx.lent_record()) && !self.cx.has_its_own_alloc(def);
        self.visits.iter_mut().for_each(|v| v.callback = true);
        self.go(frame);
        self.frames[frame].env = given;
        let env = self.incoming(0, false);
        let el = self.lay(Ty::new(TyKind::Closure(def, id, own)));
        let env = match env {
            Place::Val(v) if captures == Captures::Held && self.cx.lies_in_place(el.ty) => self.opened_in_place(v[0]),
            Place::Val(v) if captures != Captures::Given => Place::Mem(Addr::ptr(v[0])),
            p => p,
        };
        self.open_closure(def, id, own, env, el);
        let c = &self.body().closures[ClosureId(id)];
        let ops: Vec<Operand> = (1..self.abi.params.len())
            .map(|i| {
                let pinned = self.frames[self.fr].info.pinned.contains(c.params[i - 1].local.0 as usize);
                Operand { place: self.incoming(i, pinned), lay: self.abi.params[i].lay, mode: self.abi.params[i].mode }
            })
            .collect();
        self.closure_params(c, &ops);
        let Scope::Body { dst, .. } = self.scopes[0] else { unreachable!() };
        self.follow_what_it_changes(ClosureId(id));
        let r = self.with_scratch(c.body, |s| s.eval_closure_apart(ClosureId(id), dst));
        self.return_place(r);
    }
    fn interrupt_entry(&mut self, key: InstKey, closure: u32, line: u32) {
        let mut given: Vec<dream_ir::Value> = (0..self.abi.params.len()).map(|i| self.b.param(i)).collect();
        if self.never_returns(key, closure) {
            let (f, _) = self.cx.inst(InstKey { part: Part::Ended { closure, gets_code: given.len() > 1 }, ..key });
            given.push(self.b.i64(line as i64));
            self.b.call(dream_ir::Callee::Func(f), &given, &[]);
            return self.b.term(dream_ir::Term::Unreachable);
        }
        let (f, _) = self.cx.inst(InstKey { part: Part::Interrupted { closure, line }, ..key });
        self.b.call(dream_ir::Callee::Func(f), &given, &[]);
        self.b.ret(&[]);
    }
    fn never_returns(&self, key: InstKey, closure: u32) -> bool {
        let c = &self.cx.bodies.body(key.def).unwrap().closures[ClosureId(closure)];
        self.cx.mono_in_closure(key.def, closure, c.ret, key.args) == Ty::NEVER
    }
    fn ended(&mut self, key: InstKey, closure: u32, gets_code: bool) {
        let block = self.b.ins(dream_ir::Inst::ThreadPtr);
        let line = 1 + gets_code as usize;
        for (i, from) in [Some(line), Some(0), gets_code.then_some(1)].into_iter().enumerate() {
            if let Some(from) = from {
                let given = self.b.param(from);
                self.b.store(given, block, self.b.word_at((dream_ir::INTERRUPT_WORDS + i) as i32), Mem::natural(Type::I64));
            }
        }
        let (f, _) = self.cx.inst(InstKey { part: Part::OwnedCode(closure), ..key });
        self.b.call(dream_ir::Callee::Func(f), &[block], &[]);
        self.b.term(dream_ir::Term::Unreachable);
    }
    fn interrupted(&mut self, key: InstKey, closure: u32, line: u32) {
        let block = self.b.ins(dream_ir::Inst::ThreadPtr);
        let word = Mem::natural(Type::I64);
        let number = self.b.i64(line as i64);
        self.b.store(number, block, self.b.word_at(dream_ir::INTERRUPT_WORDS as i32), word);
        for i in 0..self.abi.params.len() {
            let given = self.b.param(i);
            self.b.store(given, block, self.b.word_at((dream_ir::INTERRUPT_WORDS + 1 + i) as i32), word);
        }
        let table = self.b.load(Type::PTR, block, self.b.word_at(dream_ir::HANDLERS_WORD as i32), Mem::natural(Type::PTR));
        let env = self.b.load(Type::PTR, table, line as i32 * 8, Mem::natural(Type::PTR));
        let (f, _) = self.cx.inst(InstKey { part: Part::OwnedCode(closure), ..key });
        self.b.call(dream_ir::Callee::Func(f), &[env], &[]);
        self.b.ret(&[]);
    }
    fn item_code(&mut self, key: InstKey) {
        self.bare_frame(key.def);
        let ops: Vec<Operand> = (1..self.abi.params.len()).map(|i| Operand { place: self.incoming(i, false), lay: self.abi.params[i].lay, mode: self.abi.params[i].mode }).collect();
        let Scope::Body { dst, lay, .. } = self.scopes[0] else { unreachable!() };
        let lent = self.abi.handlers.first().map(|h| (h.service, h.ty, h.at));
        let lends = match lent.filter(|_| self.cx.lets_go(key.def, key.args)) {
            Some((service, ty, at)) => crate::lent::Lends::Of(self.env_push(NO_ENV, service, ty, at.map(|i| Addr::ptr(self.b.param(i as usize))))),
            None => crate::lent::Lends::Nothing,
        };
        let r = self.call_def_with(key.def, key.args, ops, lends, lay, dst, 0);
        self.return_place(r);
    }
    fn const_eval(&mut self, key: InstKey, k: u32) {
        self.keeps_homes = false;
        let to = self.abi.params[0].at as usize;
        let to = Addr::ptr(self.b.param(to));
        let frame = self.part_frame(key.def, key.args);
        self.go(frame);
        self.root_handler(Ty::new(TyKind::Service(self.cx.lang.alloc, &[])));
        let e = if k == WHOLE { self.body().value.0 } else { ExprId(k) };
        self.eval_into(e, to);
        self.b.ret(&[]);
    }

    pub fn root_handler(&mut self, service: Ty) {
        let mut e = self.frames[self.fr].env;
        while e != NO_ENV {
            if self.envs[e as usize].service == service {
                return;
            }
            e = self.envs[e as usize].parent;
        }
        let TyKind::Service(d, _) = service.kind() else { unreachable!() };
        let Some(im) = self.cx.p.services.get(&d).and_then(|s| s.root_handler) else {
            return self.unsupported(&format!("a default handler for `{}`", self.cx.p.ty_str(service)));
        };
        let is_of_main = d == self.cx.lang.alloc && self.gives_back_by_itself();
        self.start_handler(service, if is_of_main { Ty::adt(self.cx.lang.heap, &[]) } else { self.cx.p.impls[&im].ty });
    }
    fn gives_back_by_itself(&self) -> bool {
        self.cx.opts.heap == OwnHeap::Always && self.enters_the_program
    }
    fn start_handler(&mut self, service: Ty, h: Ty) {
        for n in self.cx.handler_needs(service, h) {
            self.root_handler(n);
        }
        let record = self.cx.handler_type(service, h, &|n| self.env_type(n));
        let addr = self.make_record(service, record, |s, at| s.default_value(h, at));
        self.frames[self.fr].env = self.env_push(self.frames[self.fr].env, service, record, addr);
    }
    pub fn default_value(&mut self, h: Ty, at: Option<Addr>) {
        let l = self.lay(h);
        let TyKind::Adt(d, args) = h.kind() else { panic!("a handler must be a struct") };
        let adt = &self.cx.p.adts[&d];
        for (i, f) in adt.variants[0].fields.iter().enumerate() {
            let fl = l.fields()[i].lay;
            let Some(thunk) = f.default else {
                return self.unsupported(&format!("the default handler `{}`, whose field `{}` has no default value,", self.cx.p.ty_str(h), f.name));
            };
            let to = at.map(|a| a.add(l.fields()[i].off));
            let out = self.frames[self.fr].out;
            let r = self.call_def(thunk, args, vec![], fl, to.filter(|_| !fl.ssa), out);
            if let Some(t) = to {
                self.put(t, r, fl);
            }
        }
    }

    fn call_guarded(&mut self, key: DefId, ops: Vec<Operand>, report: impl FnOnce(&mut Self, Place, Lay)) {
        let needs = self.cx.needs(key, &[]);
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        if self.cx.p.fns.get(&key).is_some_and(|s| s.shared.contains(&alloc)) {
            let lang = &self.cx.lang;
            self.start_handler(alloc, Ty::adt(if self.gives_back_by_itself() { lang.shared_heap } else { lang.shared_arena }, &[]));
        }
        for n in &needs {
            self.root_handler(*n);
        }
        let env: Vec<EnvNode> = needs.iter().map(|n| self.env_find(*n)).collect();
        let args = self.full_args(&[], &env);
        let errs = Ty::error_set(&crate::abi::fn_errors(self.cx, key, args));
        let el = self.lay(errs);
        let after = self.b.join(0);
        let dst = self.error_dst(el, None);
        let join = self.b.join(Self::merge_args(el));
        self.b.set_cold(join);
        self.push_scope(Scope::Catch { join, set: errs, lay: el, dst, next: 0 });
        let scope = self.scopes.len() - 1;
        let unit = self.lay(Ty::UNIT);
        self.call_inst(self.cx.whole(key, args), &ops, &env, unit, None, scope);
        self.scopes.pop();
        self.b.goto(after, &[]);
        let v = self.b.seal(join);
        if !self.b.dead() {
            report(self, dst.map_or(Place::Val(v), Place::Mem), el);
            self.b.goto(after, &[]);
        }
        self.b.seal(after);
    }
    fn report_error(&mut self, p: Place, l: Lay) {
        let lang = self.cx.lang;
        self.report_error_by([lang.fail_display, lang.fail_debug, lang.fail_name], p, l);
    }
    pub fn report_error_by(&mut self, [by_display, by_debug, by_name]: [DefId; 3], p: Place, l: Lay) {
        let TyKind::ErrorSet(ts) = l.ty.kind() else { unreachable!() };
        let end = self.b.join(0);
        let joins: Vec<(u32, JoinId)> = (0..ts.len() as u32).map(|i| (i, self.b.join(0))).collect();
        self.switch_variant(p, l, &joins, None);
        let unit = self.lay(Ty::UNIT);
        for (i, j) in joins {
            self.b.seal(j);
            if self.b.dead() {
                continue;
            }
            let (q, ql) = self.variant_field(p, l, i, 0);
            let q = if ql.ssa { Place::Val(self.read(q, ql)) } else { q };
            let lang = self.cx.lang;
            let shown = self.find_method(lang.display, "fmt", ql.ty).map(|_| by_display).or_else(|| self.find_method(lang.debug, "debug", ql.ty).map(|_| by_debug));
            match shown {
                Some(f) => {
                    self.call_def(f, intern_tys(&[ql.ty]), vec![Operand { place: q, lay: ql, mode: Mode::Read }], unit, None, 0);
                }
                None => {
                    let name = self.str_value(&self.cx.p.ty_str(ql.ty));
                    let sl = self.lay(Ty::STR);
                    self.call_def(by_name, &[], vec![Operand { place: Place::Val(name), lay: sl, mode: Mode::Read }], unit, None, 0);
                }
            }
            self.b.goto(end, &[]);
        }
        self.b.seal(end);
    }

    pub fn bare_frame(&mut self, def: DefId) {
        let frame = self.new_frame(def, &[], NO_ENV, 0, 0);
        self.go(frame);
    }
    fn program_entry(&mut self, main: Option<DefId>) {
        let lang = self.cx.lang;
        let never = self.lay(Ty::NEVER);
        let Some(main) = main else { return self.tests_entry(never) };
        self.enters_the_program = true;
        self.bare_frame(main);
        self.tell_of_libraries();
        if self.cx.opts.target.is_bare() {
            self.begin_without_system(main);
        }
        let mut ops = vec![];
        let strs = self.lay(Ty::slice(Ty::STR));
        if !self.cx.p.sig(main).params.is_empty() {
            let r = self.call_def(lang.rt_args, &[], vec![], strs, None, 0);
            ops.push(Operand { place: Place::Val(self.read(r, strs)), lay: strs, mode: Mode::Read });
        }
        let depth = self.scopes.len();
        let zero = self.b.iconst(Type::I32, 0);
        let code = self.b.new_var(Type::I32, zero);
        self.call_guarded(main, ops, |s, p, l| {
            s.report_error(p, l);
            let one = s.b.iconst(Type::I32, 1);
            s.b.set(code, one);
        });
        if !self.b.dead() {
            self.ends_program = !self.cx.opts.target.is_wasm() && !self.cx.opts.leaks;
            self.close_scopes(depth);
            let c = self.b.get(code);
            let il = self.lay(Ty::I32);
            self.call_def(lang.rt_exit, &[], vec![Operand { place: Place::Val(Vals::of(&[c])), lay: il, mode: Mode::Read }], never, None, 0);
            self.b.unreachable();
        } else {
            self.forget_scopes(depth);
        }
    }
    fn tell_of_libraries(&mut self) {
        let os = self.cx.built_for.os;
        if self.cx.built_for.form == Form::Hosted && (os.is_apple() || matches!(os, Os::Linux | Os::Android)) {
            let unit = self.lay(Ty::UNIT);
            self.call_def(self.cx.lang.tell_of_libraries, &[], vec![], unit, None, 0);
        }
    }
    fn begin_without_system(&mut self, main: DefId) {
        let Some(image) = self.cx.p.image(main) else {
            let msg = "a program without a system says how its image looks: `const IMAGE: Image = Image { .. }` stands beside `main`";
            self.cx.diags.lock().unwrap().push(dream_base::Diag::error("E0910", self.cx.p.defs[main].span, msg).note("`Image` comes from `std.bare`; its field `panic` is the function that ends the program when it fails"));
            return;
        };
        let l = self.lay(self.cx.p.consts[&image]);
        let place = self.constant(image, &[], l);
        let (word, unit) = (self.lay(Ty::USIZE), self.lay(Ty::UNIT));
        let at = self.b.param(0);
        let at = self.b.number_of(at);
        let ops = vec![Operand { place: Place::Val(Vals::of(&[at])), lay: word, mode: Mode::Read }, Operand { place, lay: l, mode: Mode::Read }];
        self.call_def(self.cx.lang.bare_begin, &[], ops, unit, None, 0);
    }
    fn tests_entry(&mut self, never: Lay) {
        self.bare_frame(self.cx.lang.run_tests);
        self.tell_of_libraries();
        let sl = self.lay(Ty::STR);
        let tests = self.cx.tests();
        let word = self.cx.word() as usize;
        let mut g = dream_ir::Global { data: vec![0; 2 * word * tests.len()], align_log2: word.trailing_zeros() as u8, ..Default::default() };
        for (i, t) in tests.iter().enumerate() {
            let name = self.cx.name_of_test(*t);
            if name.is_empty() {
                g.data[2 * word * i] = 1;
            } else {
                g.relocs.push(((2 * word * i) as u32, Sym::Global(self.cx.bytes_global(name.as_bytes())), 0));
            }
            g.data[(2 * i + 1) * word..][..word].copy_from_slice(&(name.len() as u64).to_le_bytes()[..word]);
        }
        let ptr = if tests.is_empty() { self.dangling(sl) } else { self.pointer(Addr::global(self.cx.global(g))) };
        let n = self.b.size(tests.len() as i64);
        let table = Ty::new(TyKind::Closure(DefId::NONE, TEST_TABLE, &[]));
        let (names, tl) = (self.lay(Ty::slice(Ty::STR)), self.lay(table));
        let ops = vec![Operand { place: Place::Val(self.pair(ptr, n)), lay: names, mode: Mode::Read }, Operand { place: Self::unit(), lay: tl, mode: Mode::Read }];
        self.call_def(self.cx.lang.run_tests, intern_tys(&[table]), ops, never, None, 0);
        self.b.unreachable();
    }
    fn tests_place(&mut self) {
        let l = self.lay(Ty::USIZE);
        let place = self.call_def(self.cx.lang.tests_place, &[], vec![], l, None, 0);
        let at = self.read(place, l);
        self.b.ret(&at.to_vec());
    }
    fn is_refused(&self, test: DefId) -> Option<String> {
        let lacks = self.cx.opts.target.lacks();
        let p = self.cx.p;
        p.sig(test).needs.iter().find_map(|n| {
            let TyKind::Service(s, _) = n.kind() else { return None };
            let why = p.why_missing(s, lacks, self.cx.opts.target.os.name())?;
            Some(format!("it needs `{}`: {why}", p.defs[s].name))
        })
    }
    fn test_table(&mut self) {
        let i = self.b.param(self.abi.params[0].at as usize);
        let mut groups: Vec<(u32, Vec<DefId>)> = self.cx.groups_of_tests().zip(0..).map(|(tests, group)| (group, tests)).filter(|(_, tests)| !tests.is_empty()).collect();
        if groups.len() < 2 {
            return self.some_tests(i, &groups.pop().unwrap_or_default().1);
        }
        let mut before = 0;
        let begin_of = |(group, tests): &(u32, Vec<DefId>)| {
            before += tests.len() as i64;
            (*group, before - tests.len() as i64)
        };
        let begins: Vec<(u32, i64)> = groups.iter().map(begin_of).collect();
        self.one_of_the_groups(i, &begins);
        self.b.ret(&[]);
    }
    fn one_of_the_groups(&mut self, i: dream_ir::Value, begins: &[(u32, i64)]) {
        let (unit, word) = (self.lay(Ty::UNIT), self.lay(Ty::USIZE));
        if let [(group, begin)] = *begins {
            let begin = self.b.size(begin);
            let at = self.b.bin(dream_ir::BinOp::Sub, i, begin);
            let at = Operand { place: Place::Val(Vals::of(&[at])), lay: word, mode: Mode::Read };
            self.call_inst(InstKey { def: DefId::NONE, part: Part::SomeTests(group), args: &[] }, &[at], &[], unit, None, 0);
            return;
        }
        let (low, high) = begins.split_at(begins.len() / 2);
        let begin = self.b.size(high[0].1);
        let is_low = self.b.cmp(dream_ir::Cc::Ult, i, begin);
        let (below, above, end) = (self.b.join(0), self.b.join(0), self.b.join(0));
        self.b.branch(is_low, below, above, dream_ir::Hint::None);
        for (join, half) in [(below, low), (above, high)] {
            self.b.seal(join);
            self.one_of_the_groups(i, half);
            self.b.goto(end, &[]);
        }
        self.b.seal(end);
    }
    fn some_tests(&mut self, i: dream_ir::Value, tests: &[DefId]) {
        if tests.is_empty() {
            return self.b.ret(&[]);
        }
        let end = self.b.join(0);
        let joins: Vec<(i64, JoinId)> = (0..tests.len()).map(|k| (k as i64, self.b.join(0))).collect();
        self.b.switch(i, &joins, Some(end));
        for ((_, j), t) in joins.into_iter().zip(tests) {
            self.b.seal(j);
            if self.b.dead() {
                continue;
            }
            if let Some(why) = self.is_refused(*t) {
                let (sl, unit) = (self.lay(Ty::STR), self.lay(Ty::UNIT));
                let why = self.str_value(&why);
                self.call_def(self.cx.lang.refuse_test, &[], vec![Operand { place: Place::Val(why), lay: sl, mode: Mode::Read }], unit, None, 0);
                self.b.goto(end, &[]);
                continue;
            }
            self.bare_frame(*t);
            let depth = self.scopes.len();
            self.call_guarded(*t, vec![], |s, p, l| {
                s.report_error(p, l);
                let span = s.cx.p.defs[*t].span;
                let place = s.cx.place_of(span);
                let args = ["the test to end without an error", "", "", &place].map(|x| s.str_value(x));
                let sl = s.lay(Ty::STR);
                let ops = args.iter().map(|v| Operand { place: Place::Val(*v), lay: sl, mode: Mode::Read }).collect();
                let unit = s.lay(Ty::UNIT);
                s.call_def(s.cx.lang.expect_failed, &[], ops, unit, None, 0);
            });
            if self.b.dead() {
                self.forget_scopes(depth);
            } else {
                self.close_scopes(depth);
            }
            self.b.goto(end, &[]);
        }
        self.b.seal(end);
        self.b.ret(&[]);
    }
}

pub fn repeated(decls: &IndexVec<FuncId, FuncDecl>) -> Vec<(FuncId, u32)> {
    let mut seen: FxHashMap<&str, u32> = FxHashMap::with_capacity_and_hasher(decls.len(), Default::default());
    let counted = decls.iter_enumerated().map(|(f, d)| {
        let n = seen.entry(&d.name).or_insert(0);
        *n += 1;
        (f, *n)
    });
    counted.filter(|c| c.1 > 1).collect()
}
pub fn number(seen: &mut FxHashMap<String, u32>, mut name: String) -> String {
    let n = seen.entry(name.clone()).or_insert(0);
    *n += 1;
    if *n > 1 {
        name += &format!("#{n}");
    }
    name
}
