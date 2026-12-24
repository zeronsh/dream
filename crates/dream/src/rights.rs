use dream_ast::{ItemKind, Sheet};
use dream_base::packages::Packages;
use dream_base::{Diag, FileId, FxHashMap, FxHashSet, SourceMap, Span, sym};
use dream_thir::{Assumption, Body, Callee, DefId, DefKind, ExprKind, FnFlavor, ImplOf, Intrinsic, Program, StmtKind, Ty, TyKind};
use std::collections::BTreeMap;

pub type Rights = BTreeMap<String, Span>;

pub const OF_TESTS: &str = "tests that use ";
const MEANINGS: &[(&str, &str)] = &[
    ("trusted ", "a module that works on raw memory: nothing but its author vouches for it"),
    ("foreign ", "a library of C that its code calls"),
    ("assume ", "something that it assumes and that is not proven"),
    ("needs ", "a service of the system that its functions ask for: you see it in the signatures"),
    ("takes ", "it reaches the system without asking for a service: no signature shows it"),
    (OF_TESTS, "its tests reach this service of the system when `dream test --packages` runs them; the program does not need it"),
    ("writes ", "its macros write code into your functions that uses this"),
];

pub fn meaning(line: &str) -> &'static str {
    MEANINGS.iter().find(|m| line.starts_with(m.0)).map_or("", |m| m.1)
}

fn is_of_the_system(i: Intrinsic) -> bool {
    use Intrinsic::*;
    matches!(i, Syscall | Machine | CCall | WindowsCall | WindowsCallAt | Foreign | ForeignWaits | ForeignVariadic | HostCall | CallSystem)
}

struct Doors<'a> {
    p: &'a Program,
    handlers: FxHashSet<DefId>,
    seen: FxHashMap<Ty, Option<DefId>>,
}

impl<'a> Doors<'a> {
    fn new(p: &'a Program, known: Option<&[DefId]>) -> Doors<'a> {
        let mut doors = Doors { p, handlers: known.into_iter().flatten().copied().collect(), seen: FxHashMap::default() };
        if known.is_some() {
            return doors;
        }
        for i in p.impls_of_service.values().flatten().map(|i| &p.impls[i]) {
            let ImplOf::Service(s, _) = i.of else { continue };
            let Some((handler, _)) = i.ty.as_adt().filter(|(a, _)| p.is_std(*a) && p.is_std(s) && Some(&s) != p.lang.items.get(&sym::ALLOC)) else { continue };
            if p.services[&s].root_handler.is_some() && !doors.handlers.contains(&handler) && i.methods.values().any(|m| doors.reaches_the_system(*m)) {
                doors.handlers.insert(handler);
            }
        }
        doors
    }
    fn reaches_the_system(&self, from: DefId) -> bool {
        let (mut open, mut seen) = (vec![from], FxHashSet::default());
        while let Some(d) = open.pop() {
            if self.p.fns.get(&d).and_then(|f| f.intrinsic).is_some_and(is_of_the_system) {
                return true;
            }
            let Some(b) = self.p.body(d).filter(|_| seen.insert(d)) else { continue };
            for e in &b.exprs.raw {
                match e.kind {
                    ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => open.push(def),
                    ExprKind::Intrinsic { op, .. } if is_of_the_system(op) => return true,
                    _ => {}
                }
            }
        }
        false
    }
    fn within(&mut self, t: Ty) -> Option<DefId> {
        if let Some(known) = self.seen.get(&t) {
            return *known;
        }
        let mut found = None;
        t.any(&mut |t| {
            found = found.or(t.as_adt().map(|a| a.0).filter(|a| self.handlers.contains(a)));
            found.is_some()
        });
        self.seen.insert(t, found);
        found
    }
}

#[derive(Default)]
pub struct Known {
    handlers: Vec<DefId>,
    lines: Vec<Line>,
}
struct Line {
    owner: DefId,
    member: u32,
    what: String,
    at: Span,
}

struct Finder<'a> {
    p: &'a Program,
    sources: &'a SourceMap,
    doors: Doors<'a>,
    homes: FxHashMap<DefId, Option<usize>>,
    owner: DefId,
    lines: Vec<Line>,
}

impl Finder<'_> {
    fn home(&mut self, d: DefId) -> Option<usize> {
        let mut at = d;
        while self.p.defs[at].parent.is_some() {
            at = self.p.defs[at].parent;
        }
        *self.homes.entry(at).or_insert_with(|| self.sources.packages.number_of(self.p.defs[at].name.as_str()))
    }
    fn add(&mut self, member: usize, what: String, at: Span) {
        let (owner, member) = (self.owner, member as u32);
        if !self.lines.iter().rev().take_while(|l| l.owner == owner).any(|l| l.member == member && l.what == what) {
            self.lines.push(Line { owner, member, what, at });
        }
    }
    fn look(&mut self, d: DefId) {
        let p = self.p;
        if p.is_std(d) {
            return;
        }
        self.owner = d;
        let home = self.home(d);
        if let Some(member) = home {
            if p.defs[d].kind == DefKind::Module && p.defs[d].trusted {
                let line = format!("trusted {}", self.shown(d));
                self.add(member, line, p.defs[d].span);
            }
            self.signature(d, member);
        }
        if let Some(b) = p.body(d) {
            self.body(d, b, home);
        }
    }
    fn assume(&mut self, all: &[Assumption]) {
        for a in all {
            if let Some(member) = self.home(a.owner) {
                self.owner = a.owner;
                let line = format!("assume {}: {}", self.shown(a.owner), a.what);
                self.add(member, line, a.span);
            }
        }
    }
    fn shown(&self, d: DefId) -> String {
        named(&self.sources.packages, &self.p.path(d))
    }
    fn writer(&self, at: Span) -> Option<usize> {
        self.sources.writer(at.lo).and_then(|f: FileId| self.sources.packages.number_of(&self.sources.file(f).module))
    }
    fn system_service(&self, t: Ty) -> Option<String> {
        let TyKind::Service(s, _) = t.kind() else { return None };
        (Some(&s) != self.p.lang.items.get(&sym::ALLOC) && self.p.is_std(s) && self.p.services[&s].root_handler.is_some()).then(|| self.p.defs[s].name.to_string())
    }

    fn signature(&mut self, d: DefId, member: usize) {
        let p = self.p;
        let Some(f) = p.fns.get(&d).filter(|f| f.flavor == FnFlavor::Normal && p.defs[d].kind != DefKind::Test) else { return };
        let services: Vec<String> = f.needs.iter().filter_map(|n| self.system_service(*n)).collect();
        for service in services {
            self.add(member, format!("needs {service}"), p.defs[d].span);
        }
    }
    fn test(&mut self, member: usize, b: &Body) {
        for e in &b.exprs.raw {
            if let Some(handler) = self.doors.within(e.ty) {
                let handler = self.shown(handler);
                self.add(member, format!("{OF_TESTS}{handler}"), e.span);
            }
            for service in self.services_of_call(&e.kind) {
                self.add(member, format!("{OF_TESTS}{service}"), e.span);
            }
        }
    }
    fn services_of_call(&self, e: &ExprKind) -> Vec<String> {
        match *e {
            ExprKind::Call { callee: Callee::Service { service, .. }, .. } => self.system_service(service).into_iter().collect(),
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) => self.p.fns.get(&def).into_iter().flat_map(|f| &f.needs).filter_map(|n| self.system_service(*n)).collect(),
            _ => vec![],
        }
    }
    fn body(&mut self, d: DefId, b: &Body, home: Option<usize>) {
        let runs = self.p.fns.get(&d).is_none_or(|f| !matches!(f.flavor, FnFlavor::Comptime | FnFlavor::Macro));
        if !runs {
            return;
        }
        if let Some(member) = home.filter(|_| self.p.defs[d].kind == DefKind::Test) {
            return self.test(member, b);
        }
        let lands_in_trusted = self.p.is_trusted(d);
        for e in &b.exprs.raw {
            let written = if e.span.lo >= dream_base::source::MADE { self.writer(e.span) } else { home };
            let Some(member) = written else { continue };
            if let Some(handler) = self.doors.within(e.ty) {
                let handler = self.shown(handler);
                self.add(member, format!("takes {handler}"), e.span);
            }
            if written == home {
                continue;
            }
            if let ExprKind::Call { callee: Callee::Fn { def, .. }, .. } | ExprKind::FnItem(def, _) = e.kind
                && self.p.defs[def].raw
                && lands_in_trusted
            {
                self.add(member, "writes raw code into trusted modules".into(), e.span);
            }
            for name in self.services_of_call(&e.kind) {
                self.add(member, format!("writes code that uses {name}"), e.span);
            }
        }
        if home.is_none() {
            for s in b.stmts.raw.iter().filter(|s| matches!(s.kind, StmtKind::Assume(_)) && s.span.lo >= dream_base::source::MADE) {
                if let Some(member) = self.writer(s.span) {
                    self.add(member, "writes assumptions into your functions".into(), s.span);
                }
            }
        }
    }
}

fn named(packages: &Packages, path: &str) -> String {
    match packages.member_of(path) {
        Some(m) => format!("{}{}", m.name, &path[m.global.len()..]),
        None => path.to_owned(),
    }
}

pub fn of_packages(p: &Program, sources: &SourceMap, asts: &[Sheet], raw: &[Assumption]) -> Vec<Rights> {
    found(p, sources, asts, raw, &mut None, None)
}

fn found(p: &Program, sources: &SourceMap, asts: &[Sheet], raw: &[Assumption], known: &mut Option<Known>, changed: Option<&[DefId]>) -> Vec<Rights> {
    if sources.packages.is_alone() {
        return vec![];
    }
    let before = known.take().zip(changed);
    let doors = Doors::new(p, before.as_ref().map(|b| &b.0.handlers[..]));
    let mut f = Finder { p, sources, doors, homes: FxHashMap::default(), owner: DefId::NONE, lines: vec![] };
    match before {
        Some((before, changed)) => {
            let changed: FxHashSet<DefId> = changed.iter().copied().collect();
            f.lines = before.lines;
            f.lines.retain(|l| !changed.contains(&l.owner));
            changed.iter().for_each(|d| f.look(*d));
            f.assume(&dream_prove::assumed_by_word(p, changed.iter().copied().filter(|d| !p.is_std(*d))));
        }
        None => {
            for a in asts.iter().filter(|a| (a.file().0 as usize) < sources.files.len()) {
                let Some(member) = sources.packages.number_of(&sources.file(a.file()).module) else { continue };
                for i in a.items.iter() {
                    if let ItemKind::Foreign { library, .. } = i.kind {
                        f.add(member, format!("foreign {library}"), i.span);
                    }
                }
            }
            (0..p.defs.len() as u32).for_each(|d| f.look(DefId(d)));
            f.assume(&dream_prove::assumed_by_word(p, (0..p.defs.len() as u32).map(DefId).filter(|d| !p.is_std(*d))));
        }
    }
    f.lines.sort_by_key(|l| l.owner);
    let settled = f.lines.len();
    f.assume(raw);
    let mut found = vec![Rights::new(); sources.packages.members.len()];
    for l in &f.lines {
        found[l.member as usize].entry(l.what.clone()).or_insert(l.at);
    }
    f.lines.truncate(settled);
    *known = Some(Known { handlers: f.doors.handlers.into_iter().collect(), lines: f.lines });
    found
}

pub fn unaccepted(p: &Program, sources: &SourceMap, asts: &[Sheet], raw: &[Assumption], runs_tests: bool, known: &mut Option<Known>, changed: Option<&[DefId]>) -> Vec<Diag> {
    if sources.packages.members.iter().all(|m| m.is_vouched_for) {
        *known = None;
        return vec![];
    }
    let mut diags = vec![];
    if sources.packages.members.iter().all(|m| m.is_vouched_for || m.is_ours) {
        return diags;
    }
    for (m, rights) in sources.packages.members.iter().zip(found(p, sources, asts, raw, known, changed)).filter(|m| !m.0.is_vouched_for && !m.0.is_ours) {
        let new: Vec<(&String, &Span)> = rights.iter().filter(|(line, _)| (runs_tests || !line.starts_with(OF_TESTS)) && !m.accepted.iter().any(|a| a == *line)).collect();
        let Some((_, at)) = new.first() else { continue };
        let things = if new.len() == 1 { "a right".to_owned() } else { format!("{} rights", new.len()) };
        let before = if m.accepted.is_empty() { String::new() } else { format!(", {} accepted before", m.accepted.len()) };
        let d = Diag::error("E0723", **at, format!("the package `{}` {} wants {things} that this program has not accepted{before}", m.name, m.version));
        let d = new.iter().fold(d, |d, (line, _)| d.note(format!("{line}: {}", meaning(line))));
        diags.push(d.note(format!("`dream trust {0}` shows all of them, `dream trust --accept {0}` accepts them in `dream.lock`", m.name)));
    }
    diags
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_thir::{ExprId, LocalId, PatKind};
    use std::collections::BTreeSet;

    fn makes_addresses(op: Intrinsic) -> bool {
        is_of_the_system(op) || matches!(op, Intrinsic::IntToPtr | Intrinsic::CallAddr | Intrinsic::CallCode | Intrinsic::SwitchStack | Intrinsic::SwitchTask)
    }
    fn numbers_in(b: &Body, e: ExprId, from: &BTreeMap<LocalId, ExprId>, out: &mut BTreeSet<LocalId>) {
        match b.exprs[e].kind {
            ExprKind::Local(l) => {
                if out.insert(l)
                    && let Some(e) = from.get(&l)
                {
                    numbers_in(b, *e, from, out);
                }
            }
            ExprKind::Binary(_, _, x, y) => {
                numbers_in(b, x, from, out);
                numbers_in(b, y, from, out);
            }
            ExprKind::Cast(x) | ExprKind::Coerce(_, x) => numbers_in(b, x, from, out),
            _ => {}
        }
    }

    #[test]
    fn no_public_function_of_std_takes_an_address_as_a_number() {
        const NO_ADDRESSES: [&str; 15] = ["align", "added", "number", "from", "len", "mode", "permissions", "stream", "insisting", "expected", "count", "id", "size", "seed", "file"];
        let library = crate::library::Library::build(None).unwrap();
        let p = library.checked.program();
        let mut addresses: BTreeSet<(DefId, usize)> = BTreeSet::new();
        loop {
            let before = addresses.len();
            for (d, b) in p.with_bodies().filter_map(|d| Some((d, p.contract(d)?))) {
                let bound = b.stmts.raw.iter().filter_map(|s| match s.kind {
                    StmtKind::Let { pat, init, .. } if init.is_some() => match b.pats[pat].kind { PatKind::Bind { local, .. } => Some((local, init)), _ => None },
                    _ => None,
                });
                let from: BTreeMap<LocalId, ExprId> = bound.collect();
                let mut found = BTreeSet::new();
                for e in &b.exprs.raw {
                    let (def, op, args): (DefId, Option<Intrinsic>, Vec<ExprId>) = match e.kind {
                        ExprKind::Intrinsic { op, args, .. } => (DefId::NONE, Some(op), b.expr_lists[args].to_vec()),
                        ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => (def, p.fns.get(&def).and_then(|f| f.intrinsic), b.args[args].iter().map(|a| a.value).collect()),
                        _ => continue,
                    };
                    let is_address = |i: usize| op.is_some_and(makes_addresses) || addresses.contains(&(def, i));
                    args.iter().enumerate().filter(|(i, _)| is_address(*i)).for_each(|(_, a)| numbers_in(b, *a, &from, &mut found));
                }
                let numbers = b.params.iter().enumerate().filter(|(_, l)| found.contains(l) && matches!(b.locals[**l].ty.kind(), TyKind::Int(kind) if kind.bits() == 64));
                addresses.extend(numbers.map(|(i, _)| (d, i)));
            }
            if addresses.len() == before {
                break;
            }
        }
        let is_hidden = |d: DefId| p.defs[d].internal || p.defs[d].raw || p.defs[p.defs[d].parent].internal || p.impls.get(&p.defs[d].parent).and_then(|i| i.ty.as_adt()).is_some_and(|(a, _)| p.defs[a].internal);
        let is_open = |d: DefId| p.defs[d].is_pub || p.impls.get(&p.defs[d].parent).is_some_and(|i| i.of != ImplOf::Inherent);
        let holes: Vec<String> = addresses
            .iter()
            .filter(|(d, _)| is_open(*d) && !is_hidden(*d) && p.defs[*d].kind == DefKind::Fn && p.fns[d].flavor == FnFlavor::Normal)
            .filter(|(d, i)| !NO_ADDRESSES.contains(&p.fns[d].params[*i].name.as_str()))
            .map(|(d, i)| format!("{} of {}", p.fns[d].params[*i].name, p.path(*d)))
            .filter(|hole| hole != "place of std.net.OsNet.inherited")
            .collect();
        assert!(addresses.len() > 400 && holes.is_empty(), "safe programs can pass any number as an address: {holes:#?}");
    }
}
