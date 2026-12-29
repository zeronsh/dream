use crate::checks::KINDS;
use dream_base::render::json_string;
use dream_base::{SourceMap, Span, Symbol};
use dream_lower::{Event, Points};
use dream_prove::audit::{checks, code_exprs};
use dream_prove::{conditions, conditions_of_trusted};
use dream_thir::{Assumption, Body, Callee, DefId, ExprId, ExprKind, FnFlavor, Program, StmtKind, UnOp, fact};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::ffi::OsString;
use std::io::Read;
use std::path::Path;
use std::process::ExitCode;
use std::sync::atomic::Ordering;

const POINTS_FILE: i32 = 200;
const LONGEST: usize = 70;
const WATCHED: [&str; 6] = ["ready(", "inside(", "within(", "aligned(", "apart(", "owned("];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Function,
    Closure,
    Line,
    Case,
    Else,
    Way(bool),
    Check(&'static str),
    Requirement,
    Assertion,
    Assumption,
    Memory(Symbol),
}

struct Seen {
    kind: Kind,
    point: usize,
    said: Span,
}

pub struct Coverage {
    points: &'static Points,
    seen: Vec<Seen>,
    proven: Vec<Span>,
    believed: Vec<Assumption>,
    proven_of_memory: Vec<(Span, usize)>,
}

struct Reader<'a> {
    b: &'a Body,
    def: DefId,
    points: Points,
    seen: Vec<Seen>,
    proven: Vec<Span>,
}

impl Reader<'_> {
    fn add(&mut self, at: u32, event: Event, span: Span, kind: Kind, said: Span) {
        if !span.is_made() {
            let point = self.points.add(self.def, at, event, span);
            self.seen.push(Seen { kind, point, said });
        }
    }
    fn runs(&mut self, e: ExprId, kind: Kind, said: Span) {
        self.add(e.0, Event::Runs, self.b.exprs[e].span, kind, said);
    }
    fn is_block(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].kind, ExprKind::Block { .. })
    }
    fn line(&mut self, e: ExprId) {
        if e.is_some() && !self.is_block(e) {
            self.runs(e, Kind::Line, self.b.exprs[e].span);
        }
    }
    fn ways(&mut self, e: ExprId, known: &mut HashSet<ExprId>) {
        match self.b.exprs[e].kind {
            ExprKind::Logic(_, x, y) => {
                known.insert(e);
                self.ways(x, known);
                self.ways(y, known);
            }
            ExprKind::Unary(UnOp::Not, _, x) => self.ways(x, known),
            ExprKind::Bool(_) => {}
            _ => {
                let span = self.b.exprs[e].span;
                self.add(e.0, Event::True, span, Kind::Way(true), span);
                self.add(e.0, Event::False, span, Kind::Way(false), span);
            }
        }
    }
    fn keep_out(&self, e: ExprId, known: &mut HashSet<ExprId>) {
        match self.b.exprs[e].kind {
            ExprKind::Logic(_, x, y) => {
                known.insert(e);
                self.keep_out(x, known);
                self.keep_out(y, known);
            }
            ExprKind::Unary(UnOp::Not, _, x) => self.keep_out(x, known),
            _ => {}
        }
    }
    fn condition(&mut self, is_proven: bool, at: ExprId, event: Event, kind: Kind) {
        let span = self.b.exprs[at].span;
        if is_proven { self.proven.push(span) } else { self.add(at.0, event, span, kind, span) }
    }
    fn memory(&mut self, all: &[Assumption], believed: &mut Vec<Assumption>) {
        for a in all {
            let is_watched = WATCHED.iter().any(|w| a.what.as_str().starts_with(w));
            match self.b.exprs.iter_enumerated().find(|x| x.1.span == a.span && !matches!(x.1.kind, ExprKind::Coerce(..))).filter(|_| is_watched) {
                Some((e, _)) => self.runs(e, Kind::Memory(a.what), a.span),
                None => believed.push(*a),
            }
        }
    }
    fn function(&mut self, p: &Program) {
        let b = self.b;
        let whole = p.defs[self.def].span;
        self.runs(b.value.0, Kind::Function, whole);
        self.line(b.value.0);
        self.proven.extend(b.ensures.iter().map(|e| b.exprs[*e].span));
        let mut known = HashSet::new();
        for e in code_exprs(b) {
            let x = &b.exprs[e];
            let needed = checks(b, x);
            for (bit, name) in KINDS.iter().filter(|k| needed & k.0 != 0) {
                self.condition(b.has_fact(e, *bit), e, Event::Checked(*bit), Kind::Check(name));
            }
            match x.kind {
                ExprKind::Block { stmts, tail } => {
                    for s in &b.stmts[stmts] {
                        match s.kind {
                            StmtKind::Assert { cond, .. } => self.condition(b.has_fact(cond, fact::HOLDS), cond, Event::Checked(fact::HOLDS), Kind::Assertion),
                            StmtKind::Assume(cond) => self.condition(false, cond, Event::Assumed, Kind::Assumption),
                            StmtKind::Ghost(_) => {}
                            StmtKind::Expect(cond) => {
                                self.add(s.span.lo, Event::Step, s.span, Kind::Line, s.span);
                                self.keep_out(cond, &mut known);
                            }
                            StmtKind::Let { els, .. } => {
                                self.add(s.span.lo, Event::Step, s.span, Kind::Line, s.span);
                                if els.is_some() {
                                    self.runs(els, Kind::Else, b.exprs[els].span);
                                }
                            }
                            _ => self.add(s.span.lo, Event::Step, s.span, Kind::Line, s.span),
                        }
                    }
                    self.line(tail);
                }
                ExprKind::If { cond, .. } => self.ways(cond, &mut known),
                ExprKind::While { cond, invariants, .. } => {
                    self.ways(cond, &mut known);
                    self.proven.extend(b.expr_lists[invariants].iter().map(|e| b.exprs[*e].span));
                }
                ExprKind::Loop { invariants, .. } | ExprKind::For { invariants, .. } => self.proven.extend(b.expr_lists[invariants].iter().map(|e| b.exprs[*e].span)),
                ExprKind::Logic(..) if !known.contains(&e) => self.ways(e, &mut known),
                ExprKind::Match { arms, .. } | ExprKind::Catch { arms, .. } | ExprKind::CatchResult { arms, .. } => {
                    for a in &b.arms[arms] {
                        self.runs(a.body, Kind::Case, b.pats[a.pat].span);
                        if a.guard.is_some() {
                            self.ways(a.guard, &mut known);
                        }
                    }
                }
                ExprKind::ElseFail { block, .. } | ExprKind::ElseOption { block, .. } | ExprKind::ElseResult { block, .. } => self.runs(block, Kind::Else, b.exprs[block].span),
                ExprKind::Closure(c) => {
                    let body = b.closures[c].body;
                    self.runs(body, Kind::Closure, x.span);
                    self.line(body);
                }
                ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, .. } => {
                    let checked = p.sig(def).checked;
                    if p.body(def).is_some_and(|b| !b.requires.is_empty()) {
                        self.condition(!checked || b.has_fact(e, fact::REQUIREMENTS_MET), e, Event::Met, Kind::Requirement);
                    }
                }
                _ => {}
            }
        }
    }
}

#[derive(Default)]
struct Share {
    done: usize,
    all: usize,
}
impl Share {
    fn add(&mut self, done: bool) {
        self.done += done as usize;
        self.all += 1;
    }
    fn json(&self) -> String {
        format!("{{\"done\":{},\"all\":{}}}", self.done, self.all)
    }
    fn text(&self) -> String {
        if self.all == 0 { "-".into() } else { format!("{}/{} {}%", self.done, self.all, self.done * 100 / self.all) }
    }
}

struct Open {
    line: u32,
    column: u32,
    end: u32,
    kind: &'static str,
    said: String,
}

#[derive(Default)]
struct OfFile {
    lines: BTreeMap<u32, bool>,
    line_count: Share,
    branches: Share,
    proven: usize,
    tested: usize,
    untested: usize,
    assumed: usize,
    open: Vec<Open>,
}
impl OfFile {
    fn add(&mut self, o: &OfFile) {
        for (mine, other) in [(&mut self.line_count, &o.line_count), (&mut self.branches, &o.branches)] {
            mine.done += other.done;
            mine.all += other.all;
        }
        self.proven += o.proven;
        self.tested += o.tested;
        self.untested += o.untested;
        self.assumed += o.assumed;
    }
    fn json(&self) -> String {
        format!("\"lines\":{},\"branches\":{},\"conditions\":{{\"proven\":{},\"tested\":{},\"untested\":{},\"assumed\":{}}}", self.line_count.json(), self.branches.json(), self.proven, self.tested, self.untested, self.assumed)
    }
    fn row(&self) -> [String; 6] {
        [self.line_count.text(), self.branches.text(), self.proven.to_string(), self.tested.to_string(), self.untested.to_string(), self.assumed.to_string()]
    }
}

impl Coverage {
    pub fn of(p: &Program) -> Coverage {
        let tested: HashSet<DefId> = p.tests.iter().filter(|t| p.body(**t).is_some()).map(|t| p.module_of(*t)).collect();
        let tests: HashSet<DefId> = p.tests.iter().copied().collect();
        let is_chosen = |def: DefId| !(p.path(def).starts_with("std.") && !tested.contains(&p.module_of(def)) || tests.contains(&def));
        let mut modules: Vec<(DefId, Span)> = p.fns.keys().filter(|d| is_chosen(**d) && !p.defs[**d].span.is_made()).map(|d| (p.module_of(*d), p.defs[*d].span)).collect();
        modules.sort();
        modules.dedup_by_key(|m| m.0);
        let of_modules: Vec<_> = modules.iter().map(|(m, at)| (*at, conditions(p, |d| p.module_of(d) == *m && is_chosen(d)))).collect();
        let proven_of_memory = of_modules.iter().map(|(at, c)| (*at, c.proven.iter().sum())).collect();
        let beside = conditions_of_trusted(p).assumed.into_iter().filter(|a| a.span == p.defs[a.owner].span);
        let mut asked: HashMap<DefId, Vec<Assumption>> = HashMap::new();
        beside.chain(of_modules.into_iter().flat_map(|m| m.1.assumed)).for_each(|a| asked.entry(a.owner).or_default().push(a));
        let (mut points, mut seen, mut proven, mut believed) = (Points::default(), vec![], vec![], vec![]);
        for def in p.with_bodies() {
            let Some(b) = p.contract(def) else { continue };
            let is_code = p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Normal) && b.value.0.is_some();
            if !is_code || p.defs[def].span.is_made() || !is_chosen(def) {
                continue;
            }
            let mut r = Reader { b, def, points, seen, proven };
            r.function(p);
            r.memory(&asked.remove(&def).unwrap_or_default(), &mut believed);
            Reader { points, seen, proven, .. } = r;
        }
        believed.extend(asked.into_values().flatten().filter(|a| is_chosen(a.owner)));
        believed.sort_by_key(|a| (a.span, a.what.as_str()));
        Coverage { points: Box::leak(Box::new(points)), seen, proven, believed, proven_of_memory }
    }
    pub fn points(&self) -> &'static Points {
        self.points
    }

    pub fn run(&self, program: &Path, args: &[OsString], sources: &SourceMap, json: bool) -> Result<ExitCode, String> {
        let failed = |e: std::io::Error| format!("cannot measure what the tests cover: {e}");
        let path = program.with_extension(format!("points-{}", std::process::id()));
        let mut file = std::fs::File::options().read(true).write(true).create(true).truncate(true).open(&path).map_err(failed)?;
        std::fs::remove_file(&path).map_err(failed)?;
        let bytes = self.points.bytes() + 1;
        file.set_len(bytes as u64).map_err(failed)?;
        crate::process::give_file(&file, POINTS_FILE).map_err(failed)?;
        let status = crate::process::run_to_its_end(crate::process::command(program, args).env("DREAM_POINTS", bytes.to_string())).map_err(failed)?;
        let mut data = vec![];
        file.read_to_end(&mut data).map_err(failed)?;
        if data.len() != bytes || data.pop() != Some(1) {
            return Err(format!("cannot measure what the tests cover: the program ended before it began to measure ({status})"));
        }
        print!("{}", self.report(&data, sources, json));
        Ok(crate::process::code_of(status.code().unwrap_or(1)))
    }

    fn report(&self, reached: &[u8], sources: &SourceMap, json: bool) -> String {
        let hit = |n: usize| reached.get(n).is_some_and(|x| *x != 0);
        let lowered: HashSet<DefId> = self.points.list.iter().filter(|p| p.in_code.load(Ordering::Relaxed)).map(|p| p.def).collect();
        let called: HashSet<DefId> = self.points.list.iter().enumerate().filter(|(n, _)| hit(*n)).map(|(_, p)| p.def).collect();
        let is_there = |n: usize| self.points.list[n].in_code.load(Ordering::Relaxed) || !lowered.contains(&self.points.list[n].def);
        let mut files: BTreeMap<String, OfFile> = BTreeMap::new();
        let place = |s: Span| sources.loc(s.lo).map(|l| (l.file.path.display().to_string(), l.line, l.col));
        for s in &self.proven {
            if let Some((file, ..)) = place(*s) {
                files.entry(file).or_default().proven += 1;
            }
        }
        for s in &self.seen {
            let point = &self.points.list[s.point];
            let Some((file, line, _)) = place(point.span).filter(|_| is_there(s.point) || s.kind == Kind::Assumption) else { continue };
            if matches!(s.kind, Kind::Line | Kind::Case | Kind::Else | Kind::Way(_)) {
                *files.entry(file).or_default().lines.entry(line).or_default() |= hit(s.point);
            }
        }
        let mut told: HashSet<(usize, Option<Symbol>, bool)> = HashSet::new();
        for s in &self.seen {
            let point = &self.points.list[s.point];
            let is_condition = matches!(s.kind, Kind::Check(_) | Kind::Requirement | Kind::Assertion | Kind::Assumption | Kind::Memory(_));
            if s.kind == Kind::Line || !is_there(s.point) && s.kind != Kind::Assumption || !told.insert((s.point, if let Kind::Memory(what) = s.kind { Some(what) } else { None }, s.kind == Kind::Function)) {
                continue;
            }
            let Some((file, line, column)) = place(s.said) else { continue };
            let f = files.entry(file).or_default();
            let done = hit(s.point);
            match s.kind {
                Kind::Case | Kind::Else | Kind::Way(_) => f.branches.add(done),
                Kind::Assumption if !point.in_code.load(Ordering::Relaxed) => f.assumed += 1,
                _ if is_condition && done => f.tested += 1,
                _ if is_condition => f.untested += 1,
                _ => {}
            }
            let is_called = called.contains(&point.def);
            let ran = place(point.span).and_then(|(_, line, _)| f.lines.get(&line).copied()).unwrap_or(is_called);
            let is_told = !done && if s.kind == Kind::Function { !is_called } else { is_called && ran } || s.kind == Kind::Assumption && !done;
            if !is_told {
                continue;
            }
            let text: String = sources.text(s.said).split_whitespace().collect::<Vec<_>>().join(" ");
            let text = if text.chars().count() > LONGEST { text.chars().take(LONGEST).chain("..".chars()).collect() } else { text };
            let other_way = |way: bool| self.seen.iter().any(|o| o.said == s.said && o.kind == Kind::Way(!way) && !hit(o.point));
            let (kind, said) = match s.kind {
                Kind::Function => ("function", format!("`{text}` is never called")),
                Kind::Closure => ("closure", format!("`{text}` is never called")),
                Kind::Case => ("branch", format!("the case `{text}` never comes")),
                Kind::Else => ("branch", "what follows `else` never runs".to_owned()),
                Kind::Way(way) if other_way(way) => ("branch", format!("`{text}` is never asked")),
                Kind::Way(way) => ("branch", format!("`{text}` is never {way}")),
                Kind::Check(what) => ("untested", format!("{} of `{text}`: neither proven nor tested", what_of(what))),
                Kind::Requirement => ("untested", format!("what `{text}` requires is neither proven nor tested")),
                Kind::Assertion => ("untested", format!("`assert {text}` is neither proven nor tested")),
                Kind::Assumption if point.in_code.load(Ordering::Relaxed) => ("untested", format!("`assume {text}` is not tested")),
                Kind::Assumption => ("assumed", format!("only assumed: `{text}`")),
                Kind::Memory(what) => ("untested", format!("memory: `{what}` is not tested")),
                Kind::Line => unreachable!(),
            };
            let end = if s.kind == Kind::Function { place(Span { lo: point.span.hi.saturating_sub(1), hi: point.span.hi }).map_or(line, |p| p.1) } else { line };
            f.open.push(Open { line, column, end, kind, said });
        }
        for (module, n) in &self.proven_of_memory {
            if let Some((file, ..)) = place(*module) {
                files.entry(file).or_default().proven += n;
            }
        }
        for a in &self.believed {
            let Some((file, line, column)) = place(a.span) else { continue };
            let f = files.entry(file).or_default();
            f.assumed += 1;
            f.open.push(Open { line, column, end: line, kind: "assumed", said: format!("only assumed: `{}`", a.what) });
        }
        for f in files.values_mut() {
            f.lines.values().for_each(|ran| f.line_count.add(*ran));
            let uncalled: Vec<(u32, u32)> = f.open.iter().filter(|o| o.kind == "function").map(|o| (o.line, o.end)).collect();
            let mut group: Option<(u32, u32)> = None;
            let mut groups = vec![];
            for (line, ran) in &f.lines {
                let is_open = !ran && !uncalled.iter().any(|u| (u.0..=u.1).contains(line));
                match &mut group {
                    Some(g) if is_open => g.1 = *line,
                    None if is_open => group = Some((*line, *line)),
                    _ => groups.extend(group.take()),
                }
            }
            groups.extend(group);
            f.open.extend(groups.into_iter().map(|(line, end)| Open { line, column: 1, end, kind: "lines", said: if line == end { "this line never runs" } else { "these lines never run" }.into() }));
            f.open.sort_by(|a, b| (a.line, a.column, &a.said).cmp(&(b.line, b.column, &b.said)));
            f.open.dedup_by(|a, b| (a.line, &a.said) == (b.line, &b.said));
        }
        let mut total = OfFile::default();
        files.values().for_each(|f| total.add(f));
        if json { as_json(&files, &total) } else { as_text(&files, &total) }
    }
}

fn what_of(kind: &str) -> &'static str {
    match kind {
        "bounds" => "the bounds",
        "overflow" => "the overflow",
        "zero" => "the divisor",
        _ => "the shift",
    }
}

fn as_json(files: &BTreeMap<String, OfFile>, total: &OfFile) -> String {
    let mut out = String::new();
    for (path, f) in files {
        let open: Vec<String> = f.open.iter().map(|o| format!("{{\"line\":{},\"column\":{},\"end_line\":{},\"kind\":{},\"message\":{}}}", o.line, o.column, o.end, json_string(o.kind), json_string(&o.said))).collect();
        out += &format!("{{\"file\":{},{},\"open\":[{}]}}\n", json_string(path), f.json(), open.join(","));
    }
    out + &format!("{{\"total\":{{{}}}}}\n", total.json())
}

fn as_text(files: &BTreeMap<String, OfFile>, total: &OfFile) -> String {
    let mut out = String::new();
    for (path, f) in files.iter().filter(|f| !f.1.open.is_empty()) {
        out += &format!("\n{path}\n");
        for o in &f.open {
            let place = if o.end > o.line { format!("{}-{}", o.line, o.end) } else { o.line.to_string() };
            out += &format!("  {place:<10} {}\n", o.said);
        }
    }
    let mut rows = vec![["", "lines", "branches", "proven", "tested", "untested", "assumed"].map(str::to_owned)];
    let mut row = |name: &str, f: &OfFile| {
        let [a, b, c, d, e, g] = f.row();
        rows.push([name.to_owned(), a, b, c, d, e, g]);
    };
    files.iter().for_each(|(path, f)| row(path, f));
    if files.len() > 1 {
        row("all", total);
    }
    let widths: Vec<usize> = (0..7).map(|i| rows.iter().map(|r| r[i].chars().count()).max().unwrap()).collect();
    out.push('\n');
    for r in &rows {
        let cells: Vec<String> = r.iter().enumerate().map(|(i, c)| if i == 0 { format!("{c:<w$}", w = widths[0]) } else { format!("{c:>w$}", w = widths[i]) }).collect();
        out += cells.join("  ").trim_end();
        out.push('\n');
    }
    out
}
