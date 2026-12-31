use crate::kept::Old;
use crate::abi::FnAbi;
use crate::call::Operand;
use crate::cx::{Cx, InstKey, Part};
use crate::fx::*;
use crate::layout::*;
use crate::lent::Lends;
use crate::ssa::Vals;
use crate::turns::Owns;
use dream_base::{BitSet, Diag, FxHashMap, FxHashSet, Hash128, StableHasher};
use dream_ir::{Callee as Target, Cc, FuncId, Function, Global, GlobalId, Hint, Inst, Mem, Sym, Term, TrapCode, Value};
use dream_sema::any;
use dream_thir::*;
use std::borrow::Cow;

const HEADER: usize = 2;
const COMPARED: usize = 3;
const ASKED: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Content {
    Value(Ty),
    Item(DefId, Tys),
}
#[derive(Clone, Copy)]
struct Table {
    of: Content,
    handed_as: Option<Ty>,
    at: GlobalId,
}
fn family(key: &InstKey) -> Option<Ty> {
    Some(key.args[0]).filter(|t| matches!(t.kind(), TyKind::Fn(_)))
}

#[derive(Clone, Default)]
pub struct Codes {
    of_table: FxHashMap<GlobalId, FuncId>,
    told_apart: FxHashSet<FuncId>,
    ways: FxHashMap<FuncId, Way>,
    in_data: Vec<InData>,
}
#[derive(Clone, Copy)]
struct InData {
    at: GlobalId,
    place: u32,
    table: GlobalId,
}
#[derive(Clone)]
enum Way {
    Call,
    Dispose(Vec<(FuncId, FuncId)>),
}
impl Codes {
    pub fn put_into(&mut self, data: &[(GlobalId, &Global)]) {
        let is_told = |s: Sym| if let Sym::Global(t) = s { Some(t).filter(|t| self.of_table.contains_key(t)) } else { None };
        let places = |(at, g): &(GlobalId, &Global)| {
            let at = *at;
            g.relocs.iter().enumerate().filter_map(move |(k, r)| Some(InData { at, place: k as u32, table: is_told(r.1)? })).collect::<Vec<_>>()
        };
        self.in_data = if self.of_table.is_empty() { vec![] } else { data.iter().flat_map(places).collect() };
    }
    pub fn code_of(&self, s: Sym) -> Sym {
        match s {
            Sym::Global(t) => self.of_table.get(&t).map_or(s, |f| Sym::Func(*f)),
            _ => s,
        }
    }
    pub fn name_in(&self, data: &mut [Global]) {
        self.in_data.iter().for_each(|d| data[d.at.0 as usize].relocs[d.place as usize].1 = self.code_of(Sym::Global(d.table)));
    }
    pub fn with_tables<'g>(&self, at: GlobalId, data: &'g Global) -> Cow<'g, Global> {
        let mut data = Cow::Borrowed(data);
        let first = self.in_data.partition_point(|d| d.at < at);
        self.in_data[first..].iter().take_while(|d| d.at == at).for_each(|d| data.to_mut().relocs[d.place as usize].1 = Sym::Global(d.table));
        data
    }
    pub fn take_out(&mut self, data: &mut [Global]) {
        for d in std::mem::take(&mut self.in_data) {
            data[d.at.0 as usize].relocs[d.place as usize].1 = Sym::Global(d.table);
        }
    }
    pub fn settle(&self, f: FuncId, body: &mut Function) {
        body.attrs.is_told_apart = self.told_apart.contains(&f);
        if self.of_table.is_empty() {
            return;
        }
        for i in body.insts.iter_mut() {
            if let Inst::GlobalAddr(g, 0) = i.op
                && let Some(code) = self.of_table.get(&g)
            {
                i.op = Inst::FuncAddr(*code);
            }
        }
    }
    pub fn changed_since(&self, old: &Codes) -> (FxHashSet<GlobalId>, Vec<FuncId>) {
        let tables = old.of_table.keys().chain(self.of_table.keys()).filter(|t| old.of_table.get(t) != self.of_table.get(t));
        (tables.copied().collect(), old.told_apart.symmetric_difference(&self.told_apart).copied().collect())
    }
}

#[derive(Default)]
pub struct Behind {
    codes: Codes,
    tables: Vec<Table>,
    known: FxHashMap<(Content, Option<Ty>), GlobalId>,
    are_tables: FxHashSet<GlobalId>,
    are_calls: FxHashSet<FuncId>,
    calls: Vec<FuncId>,
    shown_as: FxHashSet<(Ty, Ty)>,
    paired: (usize, usize),
    built: (usize, usize),
    adapters: FxHashMap<(FuncId, GlobalId), FuncId>,
}
impl Behind {
    pub fn count(&self) -> (usize, usize) {
        (self.tables.len(), self.calls.len())
    }
    pub fn shown(&self) -> Vec<(Ty, Ty)> {
        self.shown_as.iter().copied().collect()
    }
    pub fn count_shown(&self) -> usize {
        self.shown_as.len()
    }
    fn is_built(&self) -> bool {
        self.built == self.count()
    }
    pub fn codes(&self) -> &Codes {
        &self.codes
    }
    pub fn codes_mut(&mut self) -> &mut Codes {
        &mut self.codes
    }
    pub fn is_told_apart(&self, f: FuncId) -> bool {
        self.codes.told_apart.contains(&f)
    }
    pub fn is_empty(&self) -> bool {
        self.tables.is_empty() && self.calls.is_empty()
    }
    pub fn hidden(&self) -> Vec<(Content, Option<Ty>, GlobalId)> {
        self.tables.iter().map(|t| (t.of, t.handed_as, t.at)).collect()
    }
    pub fn is_table(&self, g: GlobalId) -> bool {
        self.are_tables.contains(&g)
    }
    pub fn calls(&self) -> Vec<FuncId> {
        self.calls.clone()
    }
    pub fn is_call(&self, f: FuncId) -> bool {
        self.are_calls.contains(&f)
    }
    pub fn reached(&self, called: impl Fn(FuncId) -> bool, taken: impl Fn(GlobalId) -> bool) -> impl Iterator<Item = FuncId> {
        self.adapters.iter().filter(move |((f, t), _)| called(*f) && taken(*t)).map(|(_, a)| *a)
    }
    pub fn keep(&mut self, called: impl Fn(FuncId) -> bool, taken: impl Fn(GlobalId) -> bool) -> bool {
        let before = (self.count(), self.adapters.len());
        self.tables.retain(|t| taken(t.at));
        self.calls.retain(|f| called(*f));
        self.adapters.retain(|(f, t), _| called(*f) && taken(*t));
        self.remember();
        before != (self.count(), self.adapters.len())
    }
    fn remember(&mut self) {
        self.known = self.tables.iter().map(|t| ((t.of, t.handed_as), t.at)).collect();
        self.are_tables = self.tables.iter().map(|t| t.at).collect();
        self.are_calls = self.calls.iter().copied().collect();
    }
    pub fn lost_one_of(&self, gone: &BitSet) -> bool {
        self.adapters.values().any(|a| gone.contains(a.0 as usize))
    }
    pub fn forget_pairs(&mut self) {
        self.adapters.clear();
        (self.paired, self.built) = ((0, 0), (usize::MAX, usize::MAX));
    }
    pub fn is_shown(&self, of: Ty) -> bool {
        self.shown_as.iter().any(|s| s.0 == of)
    }
    pub fn hide_old_code(&mut self, p: &Program, old: &Old) -> Vec<Ty> {
        let is_old = |t: Ty| crate::kept::is_of_old_code(t, p, old);
        self.shown_as.extract_if(|(of, to)| is_old(*of) || is_old(*to)).map(|s| s.0).collect()
    }
    pub fn drop_of_old_code(&mut self, p: &Program, of_old_code: &Old) -> Vec<GlobalId> {
        let old: Vec<GlobalId> = self.tables.iter().filter(|x| is_of_old_code(x, p, of_old_code)).map(|x| x.at).collect();
        if !old.is_empty() {
            self.keep(|_| true, |g| !old.contains(&g));
        }
        old
    }
    pub fn holds(&self, t: Ty) -> bool {
        self.tables.iter().any(|x| x.of == Content::Value(t))
    }
    pub fn renumber(&mut self, func: impl Fn(FuncId) -> Option<FuncId>, global: impl Fn(GlobalId) -> Option<GlobalId>) {
        self.tables = std::mem::take(&mut self.tables).into_iter().filter_map(|t| Some(Table { at: global(t.at)?, ..t })).collect();
        self.calls = std::mem::take(&mut self.calls).into_iter().filter_map(&func).collect();
        self.adapters = std::mem::take(&mut self.adapters).into_iter().filter_map(|((f, t), a)| Some(((func(f)?, global(t)?), func(a)?))).collect();
        let Codes { of_table, told_apart, ways, in_data } = std::mem::take(&mut self.codes);
        let way = |w: Way| match w {
            Way::Call => Way::Call,
            Way::Dispose(all) => Way::Dispose(all.into_iter().filter_map(|(code, a)| Some((func(code)?, func(a)?))).collect()),
        };
        self.codes = Codes {
            of_table: of_table.into_iter().filter_map(|(t, f)| Some((global(t)?, func(f)?))).collect(),
            told_apart: told_apart.into_iter().filter_map(&func).collect(),
            ways: ways.into_iter().filter_map(|(f, w)| Some((func(f)?, way(w)))).collect(),
            in_data: in_data.into_iter().filter_map(|d| Some(InData { at: global(d.at)?, table: global(d.table)?, ..d })).collect(),
        };
        (self.paired, self.built) = (self.count(), self.count());
        self.remember();
    }
}
fn is_of_old_code(x: &Table, p: &Program, old: &Old) -> bool {
    let is_old = |t: Ty| crate::kept::is_of_old_code(t, p, old);
    x.handed_as.is_some_and(is_old)
        || match x.of {
            Content::Value(t) => is_old(t),
            Content::Item(d, args) => old.has_changed(d) || !p.fns.contains_key(&d) && !p.has_body(d) || args.iter().any(|t| is_old(*t)),
        }
}

pub struct Pairs {
    known: (usize, usize),
    tables: Vec<(usize, Table)>,
    calls: Vec<(usize, FuncId)>,
}
impl Pairs {
    pub fn after(cx: &Cx, all_anew: bool) -> Pairs {
        let mut b = cx.t.behind.lock().unwrap();
        if all_anew {
            b.forget_pairs();
        }
        Pairs { known: if all_anew { (0, 0) } else { b.count() }, tables: vec![], calls: vec![] }
    }
    pub fn more(&mut self, cx: &Cx, called: impl Fn(FuncId) -> bool, taken: impl Fn(GlobalId) -> bool) -> Vec<FuncId> {
        let (tables, calls) = {
            let b = cx.t.behind.lock().unwrap();
            let tables = b.tables.iter().copied().enumerate().filter(|(_, t)| taken(t.at));
            let calls = b.calls.iter().copied().enumerate().filter(|(_, f)| called(*f));
            (tables.collect::<Vec<_>>(), calls.collect::<Vec<_>>())
        };
        let known: (FxHashSet<usize>, FxHashSet<usize>) = (self.tables.iter().map(|t| t.0).collect(), self.calls.iter().map(|c| c.0).collect());
        let mut found = vec![];
        for (i, table) in &tables {
            for (k, f) in calls.iter().filter(|(k, _)| !(known.0.contains(i) && known.1.contains(k))) {
                let at = (*f, table.at);
                let adapter = cx.t.behind.lock().unwrap().adapters.get(&at).copied();
                let is_settled = *i < self.known.0 && *k < self.known.1;
                let made = || cx.paired_with(table, &cx.inst_of(*f).key).map(|key| cx.inst(key).0);
                let Some(adapter) = adapter.or_else(|| if is_settled { None } else { made() }) else { continue };
                cx.t.behind.lock().unwrap().adapters.insert(at, adapter);
                found.push(adapter);
            }
        }
        (self.tables, self.calls) = (tables, calls);
        found
    }
}

impl Cx<'_> {
    pub fn dispatches(&self, key: &InstKey) -> bool {
        key.part == Part::Handed || key.part == Part::Fn && key.def.is_some() && (any::dispatches(self.p, key.def, key.args) || self.disposes(key))
    }
    fn disposes(&self, key: &InstKey) -> bool {
        (key.def == self.lang.dispose_apart || key.def == self.lang.over_apart) && matches!(key.args[0].kind(), TyKind::Any(_) | TyKind::Fn(_))
    }
    pub fn called_behind(&self, f: FuncId) {
        let mut b = self.t.behind.lock().unwrap();
        b.calls.push(f);
        b.are_calls.insert(f);
    }
    pub fn show_as(&self, of: Ty, to: Ty) {
        self.t.behind.lock().unwrap().shown_as.insert((of, to));
    }
    pub fn table_of(&self, of: Content, handed_as: Option<Ty>) -> GlobalId {
        let mut b = self.t.behind.lock().unwrap();
        if let (Content::Value(of), Some(to)) = (of, handed_as) {
            b.shown_as.insert((of, to));
        }
        if let Some(at) = b.known.get(&(of, handed_as)) {
            return *at;
        }
        let at = self.reserve_global();
        b.tables.push(Table { of, handed_as, at });
        b.known.insert((of, handed_as), at);
        b.are_tables.insert(at);
        at
    }
    fn paired_with(&self, table: &Table, key: &InstKey) -> Option<InstKey> {
        if table.handed_as.is_some_and(|t| t != key.args[0]) {
            return None;
        }
        let of = match table.of {
            Content::Value(t) => t,
            Content::Item(def, args) if key.part == Part::Handed => return Some(InstKey { def, part: Part::ItemCode, args }),
            Content::Item(..) => Ty::UNIT,
        };
        let behind = || InstKey { def: key.def, part: Part::Behind, args: intern_tys(&[&[of], key.args].concat()) };
        match (table.handed_as, key.args[0].kind()) {
            (None, TyKind::Any(to)) => any::can_be(self.p, of, to).then(behind),
            (Some(_), _) if key.part == Part::Handed => {
                let TyKind::Closure(def, id, args) = of.kind() else { unreachable!() };
                let own = if args.len() == self.generic_count(def) { vec![Ty::UNIT; self.needs(def, args).len()] } else { vec![] };
                Some(InstKey { def, part: Part::Held { id, given: key.args.len() as u32 - 1 }, args: intern_tys(&[args, &own, &key.args[1..]].concat()) })
            }
            (Some(_), _) => Some(behind()),
            _ => None,
        }
    }
    fn order_of(&self, key: &InstKey) -> (String, Hash128) {
        let mut h = StableHasher::default();
        key.args.iter().for_each(|t| t.stable_hash(&mut h, &|d| self.path_hash(d)));
        (self.name_of(key), h.finish())
    }
    pub fn pair_up(&self) -> bool {
        let (tables, calls, paired) = {
            let b = self.t.behind.lock().unwrap();
            (b.tables.clone(), b.calls.clone(), b.paired)
        };
        let mut more = false;
        for (i, table) in tables.iter().enumerate() {
            for (k, f) in calls.iter().enumerate() {
                if i < paired.0 && k < paired.1 {
                    continue;
                }
                if let Some(key) = self.paired_with(table, &self.inst_of(*f).key) {
                    let (adapter, _) = self.inst(key);
                    self.t.behind.lock().unwrap().adapters.insert((*f, table.at), adapter);
                    more = true;
                }
            }
        }
        self.t.behind.lock().unwrap().paired = (tables.len(), calls.len());
        more
    }
    pub fn fill_tables(&self) -> Vec<FuncId> {
        if self.t.behind.lock().unwrap().is_built() {
            return vec![];
        }
        for (at, table) in self.contents() {
            self.fill_global(at, table);
        }
        let mut b = self.t.behind.lock().unwrap();
        b.built = b.count();
        b.calls.clone()
    }
    pub fn move_tables(&self, to: &FxHashMap<GlobalId, GlobalId>) {
        let now = |g: GlobalId| to.get(&g).copied().unwrap_or(g);
        let mut b = self.t.behind.lock().unwrap();
        b.tables.iter_mut().for_each(|t| t.at = now(t.at));
        b.adapters = std::mem::take(&mut b.adapters).into_iter().map(|((f, t), a)| ((f, now(t)), a)).collect();
        b.codes.of_table = std::mem::take(&mut b.codes.of_table).into_iter().map(|(t, f)| (now(t), f)).collect();
        b.remember();
    }
    pub fn reached_from<'k>(&self, root: FuncId, uses: impl Fn(FuncId) -> &'k [Sym]) -> (BitSet, BitSet) {
        let (globals, needs, behind) = (self.t.globals.lock().unwrap(), self.t.stack_needs.lock().unwrap(), self.t.behind.lock().unwrap());
        let (mut called, mut taken) = (BitSet::new(self.inst_count()), BitSet::new(globals.list.len()));
        let mut work = vec![Sym::Func(root)];
        loop {
            while let Some(s) = work.pop() {
                match s {
                    Sym::Func(f) if called.insert(f.0 as usize) && !behind.is_call(f) => work.extend_from_slice(uses(f)),
                    Sym::Global(g) if taken.insert(g.0 as usize) && !behind.is_table(g) => {
                        work.extend(globals.list[g.0 as usize].relocs.iter().map(|r| r.1));
                        work.extend(needs.function(g).map(Sym::Func));
                    }
                    _ => {}
                }
            }
            work.extend(behind.reached(|f| called.contains(f.0 as usize), |g| taken.contains(g.0 as usize)).filter(|a| !called.contains(a.0 as usize)).map(Sym::Func));
            if work.is_empty() {
                return (called, taken);
            }
        }
    }
    fn holds_nothing(&self, of: Content) -> bool {
        let Content::Value(t) = of else { return true };
        let TyKind::Closure(d, id, args) = t.kind() else { return false };
        self.lies_in_place(t) || self.layout(t).zero() && self.closure_fields(d, id, args).iter().all(|t| self.owns(*t) == Owns::Nothing)
    }
    fn find_codes(&self) -> Codes {
        let mut out = Codes::default();
        if !self.opts.hands_out_code {
            return out;
        }
        let (tables, calls, adapters) = {
            let b = self.t.behind.lock().unwrap();
            (b.tables.clone(), b.calls.clone(), b.adapters.clone())
        };
        let mut families: FxHashMap<Ty, Vec<Table>> = FxHashMap::default();
        tables.iter().for_each(|t| t.handed_as.into_iter().for_each(|of| families.entry(of).or_default().push(*t)));
        families.retain(|_, tables| tables.len() > COMPARED);
        if families.is_empty() {
            return out;
        }
        for (family, tables) in families {
            let (called, others): (Vec<FuncId>, Vec<FuncId>) = calls.iter().copied().filter(|f| self::family(&self.inst_of(*f).key) == Some(family)).partition(|f| self.inst_of(*f).key.part == Part::Handed);
            let [call] = called[..] else { continue };
            let codes: Option<Vec<FuncId>> = tables.iter().map(|t| adapters.get(&(call, t.at)).copied()).collect();
            let Some(codes) = codes else { continue };
            let holding: Vec<(FuncId, GlobalId)> = tables.iter().zip(&codes).filter(|(t, _)| !self.holds_nothing(t.of)).map(|(t, f)| (*f, t.at)).collect();
            let is_told = others.iter().all(|f| self.disposes(&self.inst_of(*f).key)) && (others.is_empty() || holding.len() <= ASKED);
            if !is_told || codes.iter().collect::<FxHashSet<_>>().len() != codes.len() {
                continue;
            }
            out.of_table.extend(tables.iter().zip(&codes).map(|(t, f)| (t.at, *f)));
            out.ways.insert(call, Way::Call);
            for f in others {
                out.told_apart.extend(holding.iter().map(|h| h.0));
                let all = holding.iter().filter_map(|(code, t)| Some((*code, *adapters.get(&(f, *t))?))).collect();
                out.ways.insert(f, Way::Dispose(all));
            }
        }
        out
    }
    pub fn contents(&self) -> Vec<(GlobalId, Global)> {
        self.put_in_order();
        let codes = self.find_codes();
        let mut b = self.t.behind.lock().unwrap();
        b.codes = codes;
        let word = self.word() as usize;
        let mut out = vec![];
        for t in &b.tables {
            let l = self.layout(if let Content::Value(t) = t.of { t } else { Ty::UNIT });
            let calls: Vec<FuncId> = b.calls.iter().copied().filter(|f| family(&self.inst_of(*f).key) == t.handed_as).collect();
            let mut data = vec![0; (HEADER + calls.len()) * word];
            data[..word].copy_from_slice(&l.size.to_le_bytes()[..word]);
            data[word..2 * word].copy_from_slice(&(l.align as u64).to_le_bytes()[..word]);
            let relocs = calls.iter().enumerate().filter_map(|(i, f)| Some((((HEADER + i) * word) as u32, Sym::Func(*b.adapters.get(&(*f, t.at))?), 0))).collect();
            out.push((t.at, Global { data, relocs, align_log2: word.trailing_zeros() as u8, writable: false, ..Global::default() }));
        }
        out
    }
    fn put_in_order(&self) {
        let mut b = self.t.behind.lock().unwrap();
        let mut calls: Vec<((String, Hash128), FuncId)> = b.calls.iter().map(|f| (self.order_of(&self.inst_of(*f).key), *f)).collect();
        calls.sort();
        b.calls = calls.into_iter().map(|c| c.1).collect();
        let order = |t: &Table| match t.of {
            Content::Value(t) => (self.p.ty_str(t), self.order_of(&InstKey { def: DefId::NONE, part: Part::Fn, args: intern_tys(&[t]) }).1),
            Content::Item(def, args) => self.order_of(&InstKey { def, part: Part::Fn, args }),
        };
        let mut tables: Vec<((String, Hash128), Table)> = b.tables.iter().map(|t| (order(t), *t)).collect();
        tables.sort_by(|x, y| x.0.cmp(&y.0));
        b.tables = tables.into_iter().map(|t| t.1).collect();
    }
    fn targets(&self, f: FuncId) -> (usize, Vec<(GlobalId, FuncId)>) {
        let b = self.t.behind.lock().unwrap();
        let of = family(&self.inst_of(f).key);
        let slot = b.calls.iter().filter(|c| family(&self.inst_of(**c).key) == of).position(|c| *c == f).expect("a call of a value whose type is hidden");
        (slot, b.tables.iter().filter(|t| t.handed_as == of).filter_map(|t| Some((t.at, *b.adapters.get(&(f, t.at))?))).collect())
    }
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn dispatch(&mut self, key: InstKey) {
        let abi: &FnAbi = self.abi;
        let me = self.cx.inst(key).0;
        let (slot, targets) = self.cx.targets(me);
        let args: Vec<Value> = (0..abi.sig.params.len()).map(|i| self.b.param(i)).collect();
        let table = args[abi.params[0].at as usize + 1];
        let way = self.cx.t.behind.lock().unwrap().codes.ways.get(&me).cloned();
        match way {
            Some(Way::Call) => {
                let sig = self.local_sig(&abi.sig);
                return self.tail_to(Target::Indirect(table, sig), &args);
            }
            Some(Way::Dispose(all)) => {
                for (code, f) in all {
                    let here = self.b.ins(Inst::FuncAddr(code));
                    self.only_if(table, here, f, &args);
                }
                return self.b.ret(&[]);
            }
            None => {}
        }
        let Some(((_, last), rest)) = targets.split_last() else { return self.b.trap(TrapCode::Unreachable) };
        if targets.len() > COMPARED {
            let code = self.b.pointer();
            let code = self.b.load(code, table, self.b.word_at((HEADER + slot) as i32), Mem { flags: Mem::INVARIANT, ..Mem::natural(code) });
            let sig = self.local_sig(&abi.sig);
            return self.tail_to(Target::Indirect(code, sig), &args);
        }
        for (g, f) in rest {
            let here = self.b.ins(Inst::GlobalAddr(*g, 0));
            self.only_if(table, here, *f, &args);
        }
        self.tail_to(Target::Func(*last), &args);
    }
    fn only_if(&mut self, table: Value, here: Value, f: FuncId, args: &[Value]) {
        let is_it = self.b.cmp(Cc::Eq, table, here);
        let (yes, no) = (self.b.join(0), self.b.join(0));
        self.b.branch(is_it, yes, no, Hint::None);
        self.b.seal(yes);
        self.tail_to(Target::Func(f), args);
        self.b.seal(no);
    }
    fn tail_to(&mut self, to: Target, args: &[Value]) {
        let args = self.b.f.vals.extend(args.iter().copied());
        self.b.term(Term::TailCall(to, args));
    }

    pub fn adapter(&mut self, key: InstKey) {
        let t = key.args[0];
        let of = intern_tys(&key.args[1..]);
        let env = self.handler_params();
        self.bare_frame(self.cx.lang.rt_args);
        let me = self.fr;
        self.frames[me].env = env;
        let n = self.cx.generic_count(key.def);
        let targs = intern_tys(&[&[t], &of[1..n]].concat());
        let mut ops: Vec<Operand> = (0..self.abi.params.len()).map(|i| Operand { place: self.incoming(i, false), lay: self.abi.params[i].lay, mode: self.abi.params[i].mode }).collect();
        let pair = self.read(ops[0].place, ops[0].lay);
        let l = self.lay(t);
        let consumes = ops[0].mode == Mode::Move;
        ops[0] = Operand { place: Place::Mem(Addr::ptr(pair[0])), lay: l, mode: ops[0].mode };
        let Scope::Body { dst, lay, .. } = self.scopes[0] else { unreachable!() };
        if key.def == self.cx.lang.dispose_apart || key.def == self.cx.lang.over_apart {
            if self.cx.lies_in_place(t) || self.cx.closure_stays(t) {
                return self.return_place(Self::unit());
            }
            match of[0].kind() {
                TyKind::Fn(_) if key.def == self.cx.lang.over_apart => self.dispose_what_its_run_left(ops[0].place, l),
                TyKind::Fn(_) => self.dispose_captures(ops[0].place, l),
                _ => self.dispose(ops[0].place, l),
            }
            self.free_behind(pair[0], l);
            return self.return_place(Self::unit());
        }
        let gives_itself = matches!(self.cx.p.sig(key.def).ret.kind(), TyKind::Param(0, _));
        let r = if gives_itself {
            let made = self.call_behind(key.def, targs, ops, l, None);
            self.put_away(made, l)
        } else {
            self.call_behind(key.def, targs, ops, lay, dst)
        };
        let r = if consumes && self.frees_all() && !self.b.dead() {
            let lay = if gives_itself { self.abi.ret } else { lay };
            let kept = self.temp(lay);
            self.put(kept, r, lay);
            self.free_behind(pair[0], l);
            Place::Mem(kept)
        } else {
            r
        };
        self.return_place(r);
    }
    fn call_behind(&mut self, method: DefId, targs: Tys, ops: Vec<Operand>, l: Lay, dst: Option<Addr>) -> Place {
        match self.resolve_trait(method, targs) {
            Some((d, a)) => {
                let env = self.frames[self.fr].env;
                let is_lent = env != NO_ENV && self.envs[env as usize].ty == self.cx.lent_record() && self.cx.lets_go(d, a);
                self.call_def_with(d, a, ops, if is_lent { Lends::Of(env) } else { Lends::Nothing }, l, dst, 0)
            }
            None => self.builtin_with(method, targs, ops, l, dst, 0),
        }
    }

    pub fn end_box(&mut self, value: Bind, of: Ty, is_empty: bool) {
        if matches!(value.lay.ty.kind(), TyKind::Closure(..)) {
            return self.dispose_captured(value.place, value.lay, false, None);
        }
        let pair = self.read(value.place, value.lay);
        let l = self.lay(of);
        if !is_empty {
            self.dispose_captures(Place::Mem(Addr::ptr(pair[0])), l);
        }
        self.free_behind(pair[0], l);
    }
    fn free_behind(&mut self, ptr: Value, l: Lay) {
        let l = self.solid(l);
        if !l.zero() && !self.b.dead() {
            self.free_bytes(ptr, l.size, l.align);
        }
    }
    fn put_away(&mut self, p: Place, l: Lay) -> Place {
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        let ptr = if l.zero() { self.dangling(l) } else { self.allocate(l) };
        if !l.zero() && !self.b.dead() {
            self.put(Addr::ptr(ptr), p, l);
        }
        self.with_table(ptr, Content::Value(l.ty), None)
    }
    pub fn with_table(&mut self, ptr: Value, of: Content, handed_as: Option<Ty>) -> Place {
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        let g = self.cx.table_of(of, handed_as);
        let table = self.b.ins(Inst::GlobalAddr(g, 0));
        Place::Val(Vals::of(&[ptr, table]))
    }
    fn shows_as(&mut self, a: ExprId, of: Ty, to: Ty) {
        self.cx.show_as(of, to);
        if let Some(trait_) = self.cx.breaks_what_nobody_can_ask(of, to) {
            let p = self.cx.p;
            let said = format!("`{}` cannot promise what `{}` ensures", p.ty_str(of), p.defs[trait_].name);
            let d = Diag::error("E0701", self.body().exprs[a].span, said).label(p.defs[trait_].span, "promised here");
            self.cx.error_once(d.note("this `impl` is only proven for types whose order keeps its laws, and one of its types breaks them; behind `any` nobody sees which type it is, and this promise cannot be checked while the program runs"));
        }
    }
    pub fn boxed_behind(&mut self, a: ExprId, to: Ty, dst: Option<Addr>) -> Place {
        let l = self.lay_of(a);
        if any::widens(l.ty, to) {
            return self.eval(a, dst);
        }
        self.shows_as(a, l.ty, to);
        if l.ssa {
            let p = self.eval(a, None);
            let v = self.read(p, l);
            return self.put_away(Place::Val(v), l);
        }
        let ptr = self.allocate(l);
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        self.eval_into(a, Addr::ptr(ptr));
        self.with_table(ptr, Content::Value(l.ty), None)
    }
    pub fn lent_behind(&mut self, a: ExprId, to: Ty, changes: bool) -> Place {
        let (p, l) = self.operand(a);
        if self.b.dead() {
            return Place::Val(Vals::dead(2));
        }
        if any::widens(l.ty, to) {
            return Place::Val(self.read(p, l));
        }
        self.shows_as(a, l.ty, to);
        let ptr = match p {
            _ if l.zero() => self.dangling(l),
            Place::Mem(at) if !at.loose => self.pointer(at),
            _ if changes && self.is_place(a) => {
                self.unsupported("lending a part of a packed struct behind a trait, to be changed there,");
                return Place::Val(Vals::dead(2));
            }
            _ => {
                let home = self.temp(l).kept();
                self.put(home, p, l);
                self.pointer(home)
            }
        };
        self.with_table(ptr, Content::Value(l.ty), None)
    }
}
