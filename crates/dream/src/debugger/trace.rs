use super::report::{heading, level_name, position};
use super::tables::{Frame, Moment, Place, Stop, Tables, Variable};
use super::system::Memory;
use dream_base::similar::Closest;
use dream_base::{Span, Symbol};
use dream_thir::{DefId, DefKind, LocalId};
use std::collections::{HashMap, HashSet};

const ROOM: usize = 120;
const MOST_HITS: usize = 50_000;
const DEEPEST: usize = 8;
pub const MOST_LINES: usize = 200;

enum Target {
    Function(DefId, String),
    Line(u32, u32, String),
}

#[derive(PartialEq, Eq, Hash, Clone, Copy)]
struct Call {
    pid: i32,
    cfa: u64,
    function: u32,
    inside: u32,
}

#[derive(Default)]
struct Known {
    values: HashMap<LocalId, String>,
    last: Option<Span>,
    binds: Vec<(u32, Span)>,
    end: Option<String>,
    has_let_go: bool,
}

pub struct Trace {
    targets: Vec<Target>,
    reached: Vec<bool>,
    pub stops: HashMap<u64, Vec<(usize, Stop)>>,
    entered: HashSet<(u32, u32)>,
    calls: Vec<(Call, Known)>,
    seen: HashMap<(i32, usize), HashMap<LocalId, String>>,
    lines: usize,
    limit: usize,
    hits: usize,
    pub is_over: bool,
}

fn functions(t: &Tables) -> impl Iterator<Item = (DefId, String)> {
    let all = t.program.defs.ids().filter(|d| t.is_shown(*d) && matches!(t.program.defs[*d].kind, DefKind::Fn | DefKind::Test));
    all.map(|d| (d, t.program.path(d)))
}

fn target(t: &Tables, wanted: &str) -> Result<Vec<Target>, String> {
    let (file, line) = wanted.rsplit_once(':').unwrap_or(("", wanted));
    if let Ok(line) = line.parse::<u32>() {
        let main = t.program.main.and_then(|m| t.sources.loc(t.program.defs[m].span.lo)).map(|l| l.file.path.clone());
        let files = t.sources.files.iter();
        let mut found = files.filter(|f| if file.is_empty() { Some(&f.path) == main.as_ref() } else { f.path.ends_with(file) || f.path.to_string_lossy() == file });
        let Some(f) = found.next() else { return Err(format!("the program has no file `{file}`")) };
        let starts: Vec<u32> = t.line_starts(f.base..f.base + f.text.len() as u32);
        let Some(first) = starts.iter().copied().filter(|l| *l >= line).min() else { return Err(format!("no statement that is part of the program starts at line {line} of {} or after it", f.path.display())) };
        return Ok(vec![Target::Line(f.base, first, format!("{}:{first}", f.path.display()))]);
    }
    let found: Vec<Target> = functions(t).filter(|(_, p)| p == wanted || p.strip_suffix(wanted).is_some_and(|p| p.ends_with('.'))).map(|(d, p)| Target::Function(d, p.split_once('.').map_or(p.clone(), |p| p.1.into()))).collect();
    if !found.is_empty() {
        return Ok(found);
    }
    let mut best = Closest::new(wanted);
    functions(t).for_each(|(d, _)| best.offer(t.program.defs[d].name));
    let hint = best.get().map_or(String::new(), |s: Symbol| format!("; did you mean `{s}`?"));
    Err(format!("the program has no function `{wanted}`{hint}"))
}

impl Trace {
    pub fn new(t: &Tables, wanted: &[String], limit: usize) -> Result<Trace, String> {
        let mut targets = vec![];
        for w in wanted {
            targets.extend(target(t, w)?);
        }
        let mut stops: HashMap<u64, Vec<(usize, Stop)>> = HashMap::new();
        for (k, target) in targets.iter().enumerate() {
            let found = match target {
                Target::Function(d, _) => t.stops(|i, _| i.def == *d && !i.callback),
                Target::Line(base, line, _) => t.stops(|_, m| matches!(m, Moment::Before(s) if t.sources.loc(s.lo).is_some_and(|l| l.line == *line && l.file.base == *base))),
            };
            for s in found {
                stops.entry(s.at).or_default().push((k, s));
            }
        }
        stops.values_mut().for_each(|s| s.sort_by_key(|s| s.1.turn));
        let entered = stops.values().flatten().filter(|s| s.1.moment == Moment::Enter).map(|s| (s.1.place.function.0, s.1.place.inside)).collect();
        Ok(Trace {
            entered,
            reached: vec![false; targets.len()], targets, stops, calls: vec![], seen: HashMap::new(), lines: 0, limit, hits: 0, is_over: false })
    }

    pub fn slide(&mut self, by: u64) {
        self.stops = std::mem::take(&mut self.stops).into_iter().map(|(at, stops)| (at.wrapping_add(by), stops)).collect();
    }

    fn say(&mut self, depth: usize, text: String) {
        if self.lines == self.limit {
            eprintln!(".. the trace ends after {} lines; `--limit N` allows more", self.limit);
            self.is_over = true;
        }
        self.lines += 1;
        if !self.is_over {
            eprintln!("{}{text}", "  ".repeat(depth.min(DEEPEST)));
        }
    }

    pub fn hit(&mut self, t: &Tables, pid: i32, frame: &Frame, at: u64, memory: &Memory) {
        self.hits += 1;
        if self.hits > MOST_HITS && !self.is_over {
            eprintln!(".. the trace ends after {MOST_HITS} statements");
            self.is_over = true;
        }
        for (k, stop) in self.stops.get(&at).cloned().unwrap_or_default() {
            if self.is_over {
                return;
            }
            let first = !std::mem::replace(&mut self.reached[k], true);
            match self.targets[k] {
                Target::Function(..) => self.within(t, pid, frame, stop, memory, first),
                Target::Line(..) => self.at_line(t, (pid, k), frame, stop, memory),
            }
        }
    }

    fn at_line(&mut self, t: &Tables, key: (i32, usize), frame: &Frame, stop: Stop, memory: &Memory) {
        let Target::Line(.., name) = &self.targets[key.1] else { return };
        let name = name.clone();
        let old = self.seen.get(&key);
        let now = t.variables(frame, &stop.place, memory, ROOM);
        let changed: Vec<String> = now.iter().filter(|v| old.is_none_or(|o| o.get(&v.local) != Some(&v.value))).map(shown).collect();
        let first = old.is_none();
        self.seen.insert(key, now.into_iter().map(|v| (v.local, v.value)).collect());
        if first || !changed.is_empty() {
            self.say(0, format!("{name}: {}", if changed.is_empty() { "reached".into() } else { changed.join(", ") }));
        }
    }

    fn within(&mut self, t: &Tables, pid: i32, frame: &Frame, stop: Stop, memory: &Memory, first: bool) {
        let call = Call { pid, cfa: frame.cfa, function: stop.place.function.0, inside: stop.place.inside };
        self.calls.retain(|(c, _)| c.pid != pid || c.cfa >= frame.cfa);
        let known = self.calls.iter().position(|c| c.0 == call);
        let depth = |s: &Trace| s.calls.iter().filter(|c| c.0.pid == pid).count();
        let name = level_name(t, &stop.place);
        let k = match known {
            Some(k) if stop.moment == Moment::Leave && self.calls[k].1.end.is_none() => return,
            Some(k) if stop.moment != Moment::Enter => k,
            None if matches!(stop.moment, Moment::Leave | Moment::LetsGo) || stop.moment != Moment::Enter && self.entered.contains(&(call.function, call.inside)) => return,
            _ => {
                self.calls.retain(|c| c.0 != call);
                let place = Place { at: t.body_start(&stop.place), ..stop.place };
                let arguments: Vec<Variable> = t.variables(frame, &place, memory, ROOM).into_iter().filter(|v| v.argument).collect();
                let whence = if first { format!(" at {}", position(t, t.program.defs[t.inside(&stop.place).def].span)) } else { String::new() };
                self.say(depth(self), format!("{}{whence}", heading(t, &stop.place, &arguments.iter().map(shown).collect::<Vec<_>>().join(", "))));
                self.calls.push((call, Known { values: arguments.into_iter().map(|v| (v.local, v.value)).collect(), last: None, binds: vec![], end: None, has_let_go: false }));
                self.calls.len() - 1
            }
        };
        let depth = depth(self);
        let known = &mut self.calls[k].1;
        let line = |s: Span| t.sources.loc(s.lo).map_or(0, |l| l.line);
        let mut changed: Vec<(u32, Variable)> = vec![];
        match stop.moment {
            Moment::Enter => return,
            Moment::Binds(home) => return known.binds.push((home, stop.place.at)),
            _ => {}
        }
        let bound: Vec<(u32, Variable)> = known.binds.drain(..).filter_map(|(home, at)| Some((line(at), t.bound(frame, &stop.place, home, memory, ROOM)?))).collect();
        let now = if let Moment::Before(s) = stop.moment { Some(s) } else { None };
        for at in [known.last.filter(|_| !known.has_let_go), now].into_iter().flatten() {
            for v in t.variables(frame, &Place { at, ..stop.place }, memory, ROOM) {
                if !changed.iter().chain(&bound).any(|c| c.1.local == v.local) {
                    changed.push((known.last.map_or(0, line), v));
                }
            }
        }
        known.last = now.or(known.last);
        known.has_let_go = stop.moment == Moment::LetsGo || known.has_let_go && now.is_none();
        changed.extend(bound);
        changed.retain(|(_, v)| v.is_there && known.values.insert(v.local, v.value.clone()).as_ref() != Some(&v.value));
        while let Some(at) = changed.first().map(|c| c.0) {
            let (mut here, others): (Vec<_>, Vec<_>) = changed.into_iter().partition(|c| c.0 == at);
            changed = others;
            here.sort_by_key(|c| c.1.local.0);
            let text = here.iter().map(|c| shown(&c.1)).collect::<Vec<_>>().join(", ");
            self.say(depth, if at == 0 { text } else { format!("{at}: {text}") });
        }
        let end = match stop.moment {
            Moment::Return => t.result(frame, &stop.place, memory, false, ROOM).map_or(format!("{name} returns"), |v| format!("{name} returns {v}")),
            Moment::Fail => t.result(frame, &stop.place, memory, true, ROOM).map_or(format!("{name} fails"), |v| format!("{name} fails with {v}")),
            Moment::Leave => match self.calls[k].1.end.take() {
                Some(end) => end,
                None => return,
            },
            _ => return,
        };
        if stop.moment != Moment::Leave && t.defers(&stop.place) {
            self.calls[k].1.end.get_or_insert(end);
            return;
        }
        self.calls.remove(k);
        self.say(depth - 1, end);
    }

    pub fn finish(&self) {
        for (t, _) in self.targets.iter().zip(&self.reached).filter(|t| !t.1) {
            match t {
                Target::Function(_, name) => eprintln!("trace: `{name}` was never called"),
                Target::Line(.., name) => eprintln!("trace: {name} was never reached"),
            }
        }
    }
}

fn shown(v: &Variable) -> String {
    format!("{} = {}", v.name, v.value)
}
