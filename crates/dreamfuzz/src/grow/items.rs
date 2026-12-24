use super::Grow;
use super::expr::{node, std};
use super::scope::{Bind, Frame, Path, State, Step};
use crate::helpers::{MADE, WRITTEN, known};
use crate::model::tree::*;

impl Grow {
    pub fn items(&mut self) {
        self.f.effects.alloc = true;
        self.f.budget = 1 << 20;
        for _ in 0..self.d.between(2, 5) {
            let t = self.type_def();
            self.p.types.push(t);
        }
        self.errors = (0..self.p.types.len()).filter(|t| self.p.types[*t].generics == 0 && self.p.shown(&Ty::Named(*t, vec![])) && !self.p.views(&Ty::Named(*t, vec![])) && self.p.copies(&Ty::Named(*t, vec![]))).collect();
        for _ in 0..self.d.below(3) {
            self.const_def();
        }
        for h in 0..*WRITTEN {
            if self.d.chance(14) {
                self.p.helpers.push(h);
            }
        }
        if self.d.chance(16) {
            let lawful = self.d.between(*WRITTEN, known() - 1);
            self.p.helpers.push(lawful);
        }
        if self.d.chance(20) {
            let vectors = known() + self.d.below(MADE);
            self.p.helpers.push(vectors);
        }
        if self.d.chance(20) {
            let grid = known() + MADE + self.d.below(MADE);
            self.p.helpers.push(grid);
        }
        if self.d.chance(20) {
            let records = known() + 2 * MADE + self.d.below(MADE);
            self.p.helpers.push(records);
        }
        for _ in 0..self.d.below(4) {
            self.operator_def();
        }
        for t in 0..self.d.below(3) {
            self.trait_def(t);
        }
        for _ in 0..self.d.below(3) {
            self.conversion();
        }
        for _ in 0..self.d.below(3) {
            self.service_def();
        }
        let n = self.d.between(2, 6);
        for i in 0..n {
            let f = match self.d.below(6) {
                0 => self.generator(i),
                1 => self.recursion(i),
                _ => self.function(i),
            };
            self.p.functions.push(f);
        }
        for _ in 0..self.d.below(3) {
            self.const_by_call();
        }
        let main = self.main_function();
        self.p.main = self.p.functions.len();
        self.p.functions.push(main);
    }

    pub fn loops(&mut self) {
        for _ in 0..self.d.between(4, 9) {
            let kind = if self.d.chance(60) { 3 } else { 4 };
            let made = known() + kind * MADE + self.d.below(MADE);
            self.p.helpers.push(made);
        }
        let main = self.main_function();
        self.p.functions.push(main);
    }

    fn field_ty(&mut self, generics: usize) -> Ty {
        if generics > 0 && self.d.chance(50) {
            return Ty::Param(self.d.below(generics));
        }
        if self.d.chance(8) { Ty::Str } else { self.any_ty(2, false) }
    }

    fn type_def(&mut self) -> TypeDef {
        let generics = if self.d.chance(25) { self.d.between(1, 2) } else { 0 };
        let body = if self.d.chance(55) {
            let n = self.d.between(1, 5);
            let fields = (0..n).map(|_| {
                let ty = self.field_ty(generics);
                let plain = matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Char | Ty::Str);
                let default = if plain && self.d.chance(20) { Some(self.leaf(&ty, true)) } else { None };
                Field { ty, default }
            });
            Body::Struct(fields.collect())
        } else {
            let n = self.d.between(1, 5);
            let variants = (0..n).map(|_| {
                let shape = self.d.pick(&[Shape::Unit, Shape::Tuple, Shape::Record]);
                let fields = if shape == Shape::Unit { 0 } else { self.d.between(1, 3) };
                Variant { shape, fields: (0..fields).map(|_| self.field_ty(generics)).collect() }
            });
            Body::Enum(variants.collect())
        };
        let parts: Vec<&Ty> = match &body {
            Body::Struct(fields) => fields.iter().map(|f| &f.ty).collect(),
            Body::Enum(variants) => variants.iter().flat_map(|v| &v.fields).collect(),
        };
        let args = vec![Ty::I64; generics];
        let ordered = parts.iter().all(|t| self.p.ordered(&t.substitute(&args)));
        TypeDef { generics, body, ordered }
    }

    fn const_def(&mut self) {
        self.f = Frame { budget: 30, calm: 1, block: 1, ..Frame::default() };
        let ty = self.plain_ty();
        let value = self.own(&ty, true, 3);
        self.add_const(ty, value);
    }

    fn add_const(&mut self, ty: Ty, value: Expr) {
        self.p.consts.push(ConstDef { ty, value, locals: self.f.locals.len(), comptime: self.d.chance(50) });
        let mut check = crate::model::eval::Eval::new(&self.p, 20_000);
        if check.constants().is_err() {
            self.p.consts.pop();
        }
    }

    fn const_by_call(&mut self) {
        let pure = |f: &Function| !f.yields && !f.method && f.generics.is_empty() && !f.effects.out && !f.effects.io && f.effects.services.is_empty() && f.effects.fails.is_none();
        let takes = |f: &Function| f.params.iter().all(|p| p.mode != Mode::Mut && !matches!(p.ty, Ty::Callback(..)));
        let all: Vec<usize> = (0..self.p.functions.len()).filter(|f| { let f = &self.p.functions[*f]; pure(f) && takes(f) && f.ret != Ty::Unit && self.p.shown(&f.ret) }).collect();
        let Some(f) = self.d.maybe(&all) else { return };
        self.f = Frame { budget: 30, calm: 1, block: 1, ..Frame::default() };
        let (params, ret) = { let f = &self.p.functions[f]; (f.params.iter().map(|p| (p.mode, p.ty.clone())).collect(), f.ret.clone()) };
        if let Some(e) = self.invoke((Callee::Function(f, vec![]), params, ret.clone(), None), &ret, true, 2) {
            self.add_const(ret, e);
        }
    }

    fn simple_params(&mut self, most: usize) -> Vec<Ty> {
        let n = self.d.below(most + 1);
        (0..n).map(|_| self.any_ty(1, false)).collect()
    }

    fn enter(&mut self, effects: Effects, bounds: Vec<Bounds>, budget: usize) {
        self.f = Frame { effects, bounds, budget, functions: self.p.functions.len(), operators: self.p.operators.len(), traits: self.p.traits.len(), ..Frame::default() };
    }

    fn param(&mut self, ty: &Ty, mode: Mode) -> ParamDef {
        let l = self.declare(ty, if mode == Mode::Mut { Bind::Var } else { Bind::View }, vec![]);
        self.f.locals[l].owned = mode == Mode::Move || mode != Mode::Mut && self.p.copies(ty);
        ParamDef { local: l, mode, ty: ty.clone() }
    }

    fn finish(&mut self, ret: &Ty, n: usize, d: usize) -> Block {
        self.f.ret = Some(ret.clone());
        self.scoped(|g| {
            let mut stmts = vec![];
            if g.d.chance(15) {
                stmts.extend(g.defer());
            }
            g.stmts(&mut stmts, n, d);
            if *ret == Ty::Unit {
                return Block { stmts, tail: None };
            }
            let e = g.own(ret, true, d);
            let e = g.outliving(e, ret);
            Block { stmts, tail: Some(Box::new(g.promised(e))) }
        })
    }

    fn done(&mut self, params: Vec<ParamDef>, ret: Ty, body: Block, method: bool) -> Function {
        let f = std::mem::take(&mut self.f);
        let attribute = if self.d.chance(25) { Some(self.d.pick(&["inline", "noinline", "cold"])) } else { None };
        Function { generics: f.bounds, params, ret, yields: f.yields.is_some(), effects: f.effects, locals: f.locals.len(), body, attribute: if method { None } else { attribute }, method, requires: None, ensures: None }
    }

    fn effects(&mut self) -> Effects {
        let mut services: Vec<usize> = (0..self.p.services.len()).filter(|_| self.d.chance(30)).collect();
        services.dedup();
        Effects { alloc: self.d.chance(70), out: self.d.chance(35), io: self.d.chance(25), services, fails: if self.d.chance(35) { self.any_error() } else { None } }
    }

    fn trait_def(&mut self, t: usize) {
        let mut methods: Vec<TraitMethod> = vec![];
        self.p.traits.push(TraitDef { methods: vec![] });
        for m in 0..self.d.between(1, 3) {
            self.f = Frame::default();
            let params = self.simple_params(2);
            let ret = self.plain_ty();
            let default = if self.d.chance(40) { Some(self.method_body(t, m, Ty::This, &params, &ret, true)) } else { None };
            methods.push(TraitMethod { params, ret, default });
            let one = TraitMethod { params: methods[m].params.clone(), ret: methods[m].ret.clone(), default: None };
            self.p.traits[t].methods.push(one);
        }
        self.p.traits[t].methods = methods;
        let mut types: Vec<Ty> = vec![Ty::I64, Ty::Int(IntTy::U8), Ty::Bool];
        types.extend((0..self.p.types.len()).filter(|t| self.p.types[*t].generics == 0).map(|t| Ty::Named(t, vec![])));
        for ty in types {
            if !self.d.chance(55) {
                continue;
            }
            let mut bodies = vec![];
            for m in 0..self.p.traits[t].methods.len() {
                let (params, ret, optional) = {
                    let m = &self.p.traits[t].methods[m];
                    (m.params.clone(), m.ret.clone(), m.default.is_some())
                };
                bodies.push(if optional && self.d.chance(60) { None } else { Some(self.method_body(t, m, ty.clone(), &params, &ret, false)) });
            }
            self.p.impls.push(ImplDef { of: t, ty, methods: bodies });
        }
    }

    fn method_body(&mut self, t: usize, m: usize, this: Ty, params: &[Ty], ret: &Ty, default: bool) -> Function {
        self.enter(Effects::default(), vec![], 25);
        self.f.traits = t;
        self.f.own_methods = if default { m } else { 0 };
        let mut all = vec![self.param(&this, Mode::Read)];
        all.extend(params.iter().map(|p| self.param(p, Mode::Read)).collect::<Vec<_>>());
        let n = self.d.below(3);
        let body = self.finish(ret, n, 2);
        self.done(all, ret.clone(), body, true)
    }

    fn operator_def(&mut self) {
        let types: Vec<Ty> = (0..self.p.types.len()).filter(|t| self.p.types[*t].generics == 0).map(|t| Ty::Named(t, vec![])).collect();
        let Some(left) = self.d.maybe(&types) else { return };
        let right = match self.d.below(3) {
            0 => self.scalar(),
            1 => self.d.pick(&types),
            _ => left.clone(),
        };
        let assigns = self.d.chance(40);
        let op = self.d.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul]);
        if !self.p.copies(&left) || self.p.views(&left) || self.p.views(&right) || self.p.operators.iter().any(|o| (o.op, o.assigns, &o.left) == (op, assigns, &left)) {
            return;
        }
        self.enter(Effects::default(), vec![], 25);
        let params = vec![self.param(&left, if assigns { Mode::Mut } else { Mode::Read }), self.param(&right, Mode::Read)];
        let ret = if assigns { Ty::Unit } else { left.clone() };
        let n = self.d.between(assigns as usize, 3);
        let body = self.finish(&ret, n, 2);
        let body = self.done(params, ret, body, true);
        self.p.operators.push(OperatorDef { op, assigns, left, right, body });
    }

    fn service_def(&mut self) {
        let s = self.p.services.len();
        let mut methods = vec![];
        for _ in 0..self.d.between(1, 3) {
            self.f = Frame { effects: Effects { alloc: true, ..Effects::default() }, ..Frame::default() };
            let ret = if self.d.chance(30) { Ty::Unit } else { self.any_ty(1, false) };
            let alloc = !self.p.copies(&ret) || self.d.chance(20);
            methods.push(ServiceMethod { params: self.simple_params(2), ret, alloc, fails: if self.d.chance(30) { self.any_error() } else { None } });
        }
        self.p.services.push(ServiceDef { methods });
        for _ in 0..self.d.between(1, 2) {
            let h = self.p.handlers.len();
            self.f = Frame { effects: Effects { alloc: true, ..Effects::default() }, ..Frame::default() };
            let n = self.d.between(1, 3);
            let fields: Vec<Ty> = (0..n).map(|_| self.any_ty(1, false)).collect();
            let borrows = if self.d.chance(35) { Some(self.d.pick(&[Ty::I64, Ty::U32, Ty::U64.vec(), Ty::Text])) } else { None };
            let services: Vec<usize> = (0..s).filter(|_| self.d.chance(35)).collect();
            let effects = Effects { alloc: true, out: self.d.chance(40), io: false, services, fails: None };
            let mut state: Vec<(usize, Ty)> = fields.iter().cloned().enumerate().collect();
            state.extend(borrows.iter().map(|t| (fields.len(), t.clone())));
            let mut bodies = vec![];
            for m in 0..self.p.services[s].methods.len() {
                let (params, ret, fails, caller_alloc) = {
                    let m = &self.p.services[s].methods[m];
                    (m.params.clone(), m.ret.clone(), m.fails, m.alloc)
                };
                self.enter(Effects { fails, ..effects.clone() }, vec![], 25);
                self.f.caller_alloc = caller_alloc;
                let mode = if self.d.chance(80) { Mode::Mut } else { Mode::Read };
                let this = Ty::Named(super::scope::HANDLER_STATE + h, vec![]);
                let l = self.declare(&this, Bind::View, vec![]);
                self.f.visible.clear();
                self.f.state = Some((h, state.clone(), mode == Mode::Mut));
                let mut all = vec![ParamDef { local: l, mode, ty: this }];
                all.extend(params.iter().map(|p| self.param(p, Mode::Read)).collect::<Vec<_>>());
                let n = self.d.between(0, 2);
                let more = if mode == Mode::Mut && !caller_alloc && self.d.chance(60) { self.grown_state(fields.len(), &borrows) } else { None };
                let mut body = self.finish(&ret, n, 2);
                if let Some(more) = more {
                    body.stmts.insert(0, more);
                }
                bodies.push(self.done(all, ret, body, true));
            }
            self.p.handlers.push(HandlerDef { of: s, fields, borrows, methods: bodies });
            self.handler_effects.push(effects);
        }
    }

    fn grown_state(&mut self, field: usize, borrows: &Option<Ty>) -> Option<Stmt> {
        let ty = borrows.as_ref().filter(|t| matches!(t, Ty::Vec(_) | Ty::Text))?;
        let place = self.place(&Path { root: 0, steps: vec![Step::Field(field)], ty: ty.clone() });
        let (op, more) = match ty {
            Ty::Vec(t) => (Std::VecPush, self.calmly(|g| g.leaf(t, true))),
            _ => (Std::PushStr, self.calmly(|g| g.leaf(&Ty::Str, true))),
        };
        Some(Stmt::Expr(std(op, &Ty::Unit, vec![Arg::Mut(place), Arg::Move(more)])))
    }

    fn turns_with_a_handler(&mut self, stmts: &mut Vec<Stmt>) {
        let grows = |h: &HandlerDef| matches!(h.borrows, Some(Ty::Vec(_) | Ty::Text));
        let all: Vec<usize> = (0..self.p.handlers.len()).filter(|h| grows(&self.p.handlers[*h]) && self.allowed(&self.handler_effects[*h])).collect();
        let Some(h) = self.d.maybe(&all) else { return };
        let ty = self.p.handlers[h].borrows.clone().unwrap();
        let init = if self.d.chance(70) { self.simplest(&ty, true) } else { self.own(&ty, true, 1) };
        let l = self.declare(&ty, Bind::Var, vec![]);
        stmts.push(Stmt::Let { pat: Pat::Bind(l), ty: Some(ty), init, mutable: true, otherwise: None });
        self.f.budget += 20;
        let turns = self.d.between(1, 5) as i128;
        let s = self.looped(None, |g, label| {
            g.scoped(|g| {
                let i = g.declare(&Ty::USIZE, Bind::View, vec![]);
                let end = |x| node(&Ty::USIZE, Kind::Int(x, x == 0));
                let body = g.scoped(|g| {
                    let mut body = vec![];
                    if g.d.chance(30) {
                        g.stmts(&mut body, 1, 1);
                    }
                    if let Some(provide) = g.provide_with(h, Some(l), 1) {
                        body.push(provide);
                        for _ in 0..g.d.between(1, 3) {
                            let e = g.call_of(g.p.handlers[h].of);
                            body.extend(e);
                        }
                    }
                    g.stmts(&mut body, 1, 2);
                    Block { stmts: body, tail: None }
                });
                Stmt::For { pat: Pat::Bind(i), over: Over::Range(end(0), end(turns), false), body, label }
            })
        });
        stmts.push(s);
    }

    fn params(&mut self, most: usize, generics: usize, all_modes: bool) -> Vec<ParamDef> {
        let n = self.d.between(0, most);
        let mut all: Vec<ParamDef> = (0..generics).map(|i| self.param(&Ty::Param(i), Mode::Read)).collect();
        for _ in 0..n {
            let mode = if all_modes { self.d.pick(&[Mode::Read, Mode::Read, Mode::Read, Mode::Mut, Mode::Move]) } else { Mode::Read };
            let alloc = std::mem::replace(&mut self.f.effects.alloc, true);
            let ty = match mode {
                Mode::Read if all_modes && self.d.chance(18) => {
                    let ps = (0..self.d.between(1, 2)).map(|_| self.scalar()).collect();
                    Ty::Callback(ps, Box::new(self.plain_ty()))
                }
                Mode::Mut if self.d.chance(25) => Ty::Slice(Box::new(self.scalar())),
                Mode::Read => self.any_ty(2, true),
                _ => self.any_ty(2, false),
            };
            self.f.effects.alloc = alloc;
            let mode = if mode == Mode::Move && self.p.copies(&ty) { Mode::Read } else { mode };
            all.push(self.param(&ty, mode));
        }
        all
    }

    fn small_function(&mut self) -> Function {
        self.enter(Effects::default(), vec![], 10);
        let params: Vec<ParamDef> = (0..self.d.between(1, 2))
            .map(|_| {
                let ty = match self.d.below(3) {
                    0 => self.plain_ty(),
                    1 => Ty::Array(Box::new(self.scalar()), self.d.between(1, 6)),
                    _ => Ty::Tuple(vec![self.plain_ty(), self.plain_ty()]),
                };
                let mode = self.d.pick(&[Mode::Read, Mode::Read, Mode::Mut]);
                self.param(&ty, mode)
            })
            .collect();
        let ty = params[0].ty.clone();
        let ret = Ty::Tuple(vec![ty.clone(), ty.clone()]);
        self.f.ret = Some(ret.clone());
        let body = self.scoped(|g| {
            let mut stmts = vec![];
            let own = g.changed_copy_of(&mut stmts, params[0].local);
            let parts = vec![super::expr::node(&ty, Kind::Local(params[0].local)), super::expr::node(&ty, Kind::Local(own))];
            Block { stmts, tail: Some(Box::new(super::expr::node(&ret, Kind::Tuple(parts)))) }
        });
        let attribute = Some("inline").filter(|_| self.d.chance(70));
        Function { attribute, ..self.done(params, ret, body, false) }
    }

    fn function(&mut self, _: usize) -> Function {
        if self.d.chance(25) {
            return self.small_function();
        }
        let generics = if self.d.chance(22) { self.d.between(1, 2) } else { 0 };
        let traits = self.p.traits.len();
        let bounds: Vec<Bounds> = (0..generics).map(|_| Bounds { traits: (0..traits).filter(|_| self.d.chance(50)).map(|t| 1 << t).sum(), ordered: self.d.chance(40) }).collect();
        let effects = self.effects();
        let budget = self.d.between(20, 110);
        self.enter(effects, bounds, budget);
        let params = self.params(4, generics, true);
        let ret = match self.d.below(10) {
            0 => Ty::Unit,
            1 if generics > 0 => Ty::Param(self.d.below(generics)),
            2 if generics > 0 => Ty::Tuple(vec![Ty::Param(self.d.below(generics)), Ty::I64]),
            3 => Ty::Str,
            _ => self.any_ty(2, false),
        };
        let n = self.d.between(1, 6);
        let requires = if self.d.chance(25) { self.requirement(&params) } else { None };
        let ensures = if matches!(ret, Ty::Int(t) if !t.signed()) && self.d.chance(40) { Some(self.d.between(1, 40) as i128) } else { None };
        self.f.promise = ensures;
        let body = self.finish(&ret, n, 3);
        Function { requires, ensures, ..self.done(params, ret, body, false) }
    }

    pub fn promised(&mut self, e: Expr) -> Expr {
        let Some(most) = self.f.promise else { return e };
        let ty = e.ty.clone();
        node(&ty, Kind::Binary(BinOp::Rem, Box::new(e), Box::new(node(&ty, Kind::Int(most, false)))))
    }

    fn conversion(&mut self) {
        let (Some(from), Some(to)) = (self.any_error(), self.any_error()) else { return };
        if from == to || self.p.froms.iter().any(|f| (f.from, f.to) == (from, to)) {
            return;
        }
        self.enter(Effects::default(), vec![], 20);
        let params = vec![self.param(&Ty::Named(from, vec![]), Mode::Move)];
        let to_ty = Ty::Named(to, vec![]);
        let body = self.finish(&to_ty, 1, 2);
        let body = self.done(params, to_ty, body, true);
        self.p.froms.push(FromDef { from, to, body: Function { method: false, ..body } });
    }

    fn requirement(&mut self, params: &[ParamDef]) -> Option<Expr> {
        let numbers: Vec<Expr> = params.iter().filter(|p| p.mode == Mode::Read && matches!(p.ty, Ty::Int(_))).map(|p| node(&p.ty, Kind::Local(p.local))).collect();
        let lists: Vec<&ParamDef> = params.iter().filter(|p| p.mode != Mode::Move && matches!(p.ty, Ty::Slice(_) | Ty::Vec(_))).collect();
        let truth = |op, a, b| node(&Ty::Bool, Kind::Binary(op, Box::new(a), Box::new(b)));
        let constant = |ty: &Ty, x: usize| node(ty, Kind::Int(x as i128, false));
        let length = self.d.maybe(&lists).map(|p| std(Std::Len, &Ty::USIZE, vec![Arg::Read(node(&p.ty, Kind::Local(p.local)))]));
        let number = self.d.maybe(&numbers);
        Some(match (number, length) {
            (Some(x), Some(n)) if self.d.chance(70) => truth(self.d.pick(&[BinOp::Lt, BinOp::Le]), if x.ty == Ty::USIZE { x } else { node(&Ty::USIZE, Kind::Cast(Box::new(x))) }, n),
            (_, Some(n)) if self.d.chance(50) => truth(BinOp::Gt, n, constant(&Ty::USIZE, self.d.below(3))),
            (Some(x), _) => {
                let bound = constant(&x.ty, self.d.between(1, 20));
                truth(self.d.pick(&[BinOp::Lt, BinOp::Ge, BinOp::Ne]), x, bound)
            }
            _ => return None,
        })
    }

    fn recursion(&mut self, i: usize) -> Function {
        let mut effects = self.effects();
        effects.fails = None;
        self.enter(effects.clone(), vec![], 60);
        let mut params = vec![self.param(&Ty::USIZE, Mode::Read)];
        let (callbacks, passed): (Vec<_>, Vec<_>) = self.params(2, 0, true).into_iter().partition(|p| matches!(p.ty, Ty::Callback(..)));
        self.f.visible.retain(|l| callbacks.iter().all(|c| c.local != *l));
        params.extend(passed);
        let ret = self.any_ty(1, false);
        let left = || node(&Ty::USIZE, Kind::Local(0));
        let number = |x| node(&Ty::USIZE, Kind::Int(x, false));
        let test = |op, x| Box::new(node(&Ty::Bool, Kind::Binary(op, Box::new(left()), Box::new(number(x)))));
        let stop = node(&Ty::Bool, Kind::Binary(BinOp::Either, test(BinOp::Eq, 0), test(BinOp::Gt, 6)));
        let first = self.leaf(&ret, true);
        self.f.locals.iter_mut().filter(|l| l.state == State::Moved).for_each(|l| l.state = State::Live);
        let base = Block { stmts: vec![Stmt::Return(Some(first))], tail: None };
        let n = self.d.between(1, 3);
        self.f.ret = Some(ret.clone());
        let body = self.scoped(|g| {
            let mut stmts = vec![Stmt::Expr(node(&Ty::Unit, Kind::If(Box::new(stop), base, None)))];
            g.stmts(&mut stmts, n, 2);
            let modes: Vec<(Mode, Ty)> = params[1..].iter().map(|p| (p.mode, p.ty.clone())).collect();
            if g.available(&modes)
                && let Some(mut args) = g.args(&modes, false, 1)
            {
                let less = node(&Ty::USIZE, Kind::Binary(BinOp::Sub, Box::new(left()), Box::new(number(1))));
                args.insert(0, Arg::Read(less));
                let l = g.declare(&ret, Bind::Let, vec![]);
                let init = node(&ret, Kind::Call(Callee::Function(i, vec![]), args, Handle::Plain));
                stmts.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init, mutable: false, otherwise: None });
            }
            g.stmts(&mut stmts, 1, 2);
            let e = g.own(&ret, true, 2);
            Block { stmts, tail: Some(Box::new(g.outliving(e, &ret))) }
        });
        self.done(params, ret, body, false)
    }

    fn generator(&mut self, _: usize) -> Function {
        let services = (0..self.p.services.len()).filter(|_| self.d.chance(40)).collect();
        let effects = Effects { alloc: self.d.chance(50), out: self.d.chance(40), services, ..Effects::default() };
        self.enter(effects, vec![], 50);
        let params = self.params(2, 0, false);
        let item = self.plain_ty();
        self.f.yields = Some(item.clone());
        let body = self.scoped(|g| {
            let mut stmts = vec![];
            if g.d.chance(30) {
                stmts.extend(g.defer());
            }
            for _ in 0..g.d.between(1, 3) {
                g.stmts(&mut stmts, 1, 2);
                if g.d.chance(50) {
                    let e = g.own(&item, true, 2);
                    stmts.push(Stmt::Yield(e));
                }
                if g.d.chance(70) {
                    let (ty, a, b, inclusive) = g.range();
                    g.f.loops.push((None, None));
                    let s = g.turning(|g| {
                        g.scoped(|g| {
                            let l = g.declare(&ty, Bind::View, vec![]);
                            let mut inner = vec![];
                            g.stmts(&mut inner, 1, 1);
                            let e = g.own(&item, true, 2);
                            inner.push(Stmt::Yield(e));
                            Stmt::For { pat: Pat::Bind(l), over: Over::Range(a, b, inclusive), body: Block { stmts: inner, tail: None }, label: None }
                        })
                    });
                    g.f.loops.pop();
                    stmts.push(s);
                }
            }
            let e = g.own(&item, true, 1);
            stmts.push(Stmt::Yield(e));
            Block { stmts, tail: None }
        });
        self.done(params, item, body, false)
    }

    fn main_function(&mut self) -> Function {
        let fails = if self.d.chance(25) { self.any_error() } else { None };
        let io = self.d.chance(40);
        self.enter(Effects { alloc: true, out: true, io, services: vec![], fails }, vec![], 160);
        self.f.ret = Some(Ty::Unit);
        let body = self.scoped(|g| {
            let mut stmts = vec![];
            if g.d.chance(50) {
                stmts.push(g.memory());
            }
            for _ in 0..g.d.between(3, 6) {
                let s = g.let_stmt(2);
                stmts.push(s);
            }
            for _ in 0..g.d.below(3) {
                stmts.extend(g.provide(1));
            }
            let early = g.d.chance(50);
            if early {
                g.all_helped(&mut stmts);
            }
            for f in 0..g.f.functions {
                g.f.budget += 20;
                let before = stmts.len();
                g.visit(f, &mut stmts);
                if stmts.len() == before {
                    g.visit(f, &mut stmts);
                }
                g.stmts(&mut stmts, 1, 3);
            }
            if !early {
                g.all_helped(&mut stmts);
            }
            if g.d.chance(50) {
                g.turns_with_a_handler(&mut stmts);
            }
            if g.d.chance(30) {
                g.f.budget += 20;
                let last = g.kernel(&mut stmts);
                stmts.extend(last);
            }
            g.digest(&mut stmts);
            for c in 0..g.p.consts.len() {
                let ty = g.p.consts[c].ty.clone();
                if g.p.shown(&ty) {
                    stmts.push(Stmt::Print(vec![Piece::Lit(format!("C{c} ")), Piece::Show(node(&ty, Kind::Const(c)), Spec::Debug)]));
                }
            }
            Block { stmts, tail: None }
        });
        self.done(vec![], Ty::Unit, body, false)
    }

    fn all_helped(&mut self, stmts: &mut Vec<Stmt>) {
        for h in self.p.helpers.clone() {
            let calls = if h >= *WRITTEN { 1 + self.d.below(2) } else { self.d.chance(70) as usize };
            for _ in 0..calls {
                self.f.budget += 10;
                let call = self.helped(h).or_else(|| self.helped(h));
                stmts.extend(call);
            }
        }
    }

    fn visit(&mut self, f: usize, stmts: &mut Vec<Stmt>) {
        let (generics, ret, yields) = {
            let f = &self.p.functions[f];
            (f.generics.clone(), f.ret.clone(), f.yields)
        };
        if !self.allowed(&self.p.functions[f].effects.clone()) {
            return;
        }
        if yields {
            return stmts.extend(self.run_through(f));
        }
        let Some(args) = self.instantiate(&generics, vec![None; generics.len()]) else { return };
        let ret = ret.substitute(&args);
        let (params, fails): (Vec<(Mode, Ty)>, _) = {
            let f = &self.p.functions[f];
            (f.params.iter().map(|p| (p.mode, p.ty.substitute(&args))).collect(), f.effects.fails)
        };
        let Some(e) = self.invoke((Callee::Function(f, args), params, ret.clone(), fails), &ret, false, 2) else { return };
        if ret == Ty::Unit {
            return stmts.push(Stmt::Expr(e));
        }
        let origins = if self.p.views(&ret) { self.origins(&e) } else { vec![] };
        let l = self.declare(&ret, Bind::Let, origins);
        stmts.push(Stmt::Let { pat: Pat::Bind(l), ty: None, init: e, mutable: false, otherwise: None });
    }
}
