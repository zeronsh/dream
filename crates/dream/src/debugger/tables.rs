use super::machine::{self, BREAK, LONGEST_PROLOGUE, Registers, SLOTS_BELOW_CFA};
use super::system::{Memory, slide};
use crate::cli::{Command, Options};
use crate::driver::{Project, Proofs, lower_options, prove_options};
use crate::library::Library;
use crate::modules::Loader;
use dream_base::par::par_map;
use dream_base::written::base_name;
use dream_base::{SourceMap, Span};
use dream_fast::{Origin, Origins, Trap};
use dream_ir::{FuncId, Slot};
use dream_lower::{Home, Inside, Mark, Presence, Memory as _, Record, Recorded, scopes};
use dream_store::Store;
use dream_thir::{Body, DefId, ExprId, ExprKind, LocalId, Program};
use dream_x64::obj::Code;
use std::cell::RefCell;
use std::collections::HashMap;

const MOST_FRAMES: usize = 1 << 21;
const SAVED: usize = 4096;

pub struct Tables {
    pub program: &'static Program,
    pub sources: &'static SourceMap,
    pub recorded: Recorded<'static>,
    pub code: Vec<Option<(Code, Origins)>>,
    placed: Vec<(u64, u64, Option<FuncId>)>,
}

#[derive(Clone)]
pub struct Frame {
    pub pc: u64,
    sp: u64,
    pub cfa: u64,
}

pub enum Back {
    At(u64),
    #[cfg_attr(target_arch = "x86_64", expect(dead_code))]
    In(u8),
}

pub struct Layout {
    pub cfa: u64,
    pub back: Back,
    pub saved: Vec<(u8, u64)>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Place {
    pub function: FuncId,
    pub inside: u32,
    pub at: Span,
}

pub struct Variable {
    pub name: &'static str,
    pub value: String,
    pub argument: bool,
    pub local: LocalId,
    pub bound_at: Option<Span>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Moment {
    Enter,
    Before(Span),
    Return,
    Fail,
}

#[derive(Clone, Copy, Debug)]
pub struct Stop {
    pub at: u64,
    pub place: Place,
    pub moment: Moment,
}

impl Tables {
    pub fn of(o: &Options, text: &[(String, u64, u64)]) -> Option<Tables> {
        let library = Library::std().ok()?;
        let project = Project::locate(o).ok()?;
        let files = project.files(o).ok()?;
        let store = project.cache_directory(o).zip(dream_store::compiler_identity()).map(|(d, id)| Store::open(d.join("store"), id));
        let library = if project.reads_std(o) { Library::default() } else { library };
        let own = library.loaded.asts.len();
        let names = Box::leak(Box::new(library.names));
        let mut loader = Loader::new(&project.modules_root, project.std.clone(), library.loaded).with_packages(o.access());
        loader.load(&files, &[]).ok()?;
        let loaded = Box::leak(Box::new(loader.loaded));
        dream_expand::expand_with(&mut loaded.asts, &mut loaded.sources, names, Default::default());
        let sources = &loaded.sources;
        let o = &crate::foreign::formed(o, &loaded.asts[own..], sources).ok()?;
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: if o.command == Command::Test { files.len() } else { 0 }, ..Default::default() };
        let (checked, _) = dream_sema::check_by_owner(library.checked, &loaded.asts, sources, options);
        let checked = Box::leak(Box::new(checked));
        let program = checked.program_mut();
        program.std_is_built_in = loaded.std_is_built_in;
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        dream_borrow::check_tracked(program, &users);
        let proofs = store.as_ref().map(Proofs);
        dream_prove::prove_and_keep(program, prove_options(o, loaded, first), &|_, _| false, proofs.as_ref().map(|c| c as _), None);
        let program: &'static Program = program;
        let recorded = dream_lower::lower_recorded(program, Box::leak(Box::new(dream_prove::OnDemand::new(program))), sources, lower_options(o, program))?;
        let module = &recorded.module;
        let code: Vec<_> = par_map(module.bodies.len(), 8, |i| {
            let id = FuncId(i as u32);
            module.bodies[id].as_ref().filter(|_| recorded.records[i].is_some()).map(|f| dream_fast::compile_with_origins(o.target, module, id, f))
        });
        let known: HashMap<&str, FuncId> = module.decls.iter_enumerated().filter(|(id, _)| code[id.0 as usize].is_some()).map(|(id, d)| (&*d.name, id)).collect();
        let mut placed: Vec<(u64, u64, Option<FuncId>)> = text.iter().filter(|t| t.2 > 0).map(|(n, a, l)| (*a, *l, known.get(n.as_str()).copied())).collect();
        placed.sort();
        Some(Tables { program, sources, recorded, code, placed })
    }

    pub fn start_of(&self, f: FuncId) -> Option<u64> {
        self.placed.iter().find(|p| p.2 == Some(f)).map(|p| p.0.wrapping_add(slide()))
    }

    pub fn is_current(&self, f: FuncId, memory: &Memory) -> bool {
        let (Some(at), Some((code, _))) = (self.start_of(f), &self.code[f.0 as usize]) else { return true };
        let mut now = vec![0; code.bytes.len()];
        if !memory.read(at, &mut now) {
            return false;
        }
        let mut wanted = code.bytes.clone();
        for r in &code.relocs {
            let range = r.offset as usize..(r.offset as usize + 4).min(now.len());
            wanted[range.clone()].copy_from_slice(&now[range]);
        }
        now.chunks(BREAK.len()).zip(wanted.chunks(BREAK.len())).all(|(n, w)| n == w || n == BREAK)
    }

    fn find(&self, pc: u64) -> Option<(FuncId, u32)> {
        let (at, _, f) = self.around(pc)?;
        Some((f?, (pc - at) as u32))
    }

    fn around(&self, pc: u64) -> Option<(u64, u64, Option<FuncId>)> {
        let at = pc.wrapping_sub(slide());
        let i = self.placed.partition_point(|p| p.0 <= at);
        let (start, len, f) = *self.placed.get(i.checked_sub(1)?)?;
        (at < start + len).then_some((start.wrapping_add(slide()), len, f))
    }

    pub fn frames(&self, r: &Registers, memory: &Memory) -> Vec<Frame> {
        self.first_frames(r, memory, MOST_FRAMES)
    }

    pub fn first_frames(&self, r: &Registers, memory: &Memory, most: usize) -> Vec<Frame> {
        let mut out = vec![];
        let mut r = *r;
        let stack = Stack { memory, held: RefCell::default() };
        while out.len() < most
            && let Some((start, len, f)) = self.around(r.pc())
        {
            let offset = (r.pc() - start) as u32;
            let mut read = [0; LONGEST_PROLOGUE];
            let code = match f.and_then(|f| self.code[f.0 as usize].as_ref()) {
                Some((code, _)) => &code.bytes[..],
                None => {
                    let read = &mut read[..LONGEST_PROLOGUE.min(len as usize)];
                    if !memory.read(start, read) {
                        break;
                    }
                    read
                }
            };
            let unframed = f.and_then(|f| self.code[f.0 as usize].as_ref()).map_or(&[][..], |c| &c.0.unframed);
            let inside = !unframed.iter().any(|u| (u.0..u.1).contains(&offset));
            let layout = machine::layout(&r, code, offset as usize, inside);
            out.push(Frame { pc: r.pc() + (out.is_empty() as u64), sp: r.sp(), cfa: layout.cfa });
            let back = match layout.back {
                Back::At(at) => stack.word(at),
                Back::In(register) => Some(r.get(register)),
            };
            let Some(back) = back else { break };
            for (reg, at) in layout.saved {
                let Some(v) = stack.word(at) else { return out };
                r.set(reg, v);
            }
            r.go_back(back, layout.cfa);
        }
        out
    }

    pub fn places(&self, frame: &Frame) -> Vec<Place> {
        let Some((f, offset)) = self.find(frame.pc - 1) else { return vec![] };
        let (Some((_, origins)), Some(record)) = (&self.code[f.0 as usize], &self.recorded.records[f.0 as usize]) else { return vec![] };
        let k = origins.places.partition_point(|p| p.0 <= offset);
        let body = self.recorded.module.bodies[f].as_ref().unwrap();
        let (mut inside, mut at) = match k.checked_sub(1).map(|k| origins.places[k].1) {
            None => (0, Span::NONE),
            Some(Origin::Inst(i)) => (record.insts.get(i.0 as usize).copied().unwrap_or(0), body.spans[i]),
            Some(Origin::Term(b)) => (record.terms.get(b.0 as usize).copied().unwrap_or(0), body.blocks[b].term_span),
        };
        let mut out = vec![];
        loop {
            let i = &record.inside[inside as usize];
            if self.is_shown(i.def) && !at.is_none() && !(record.wraps && inside == 0) && i.mark == Mark::Body {
                out.push(Place { function: f, inside, at });
            }
            if inside == 0 {
                return out;
            }
            (inside, at) = (i.from, i.at);
        }
    }

    pub fn stops(&self, wanted: impl Fn(&Inside, Moment) -> bool) -> Vec<Stop> {
        let mut found = vec![];
        for (k, code) in self.code.iter().enumerate() {
            let function = FuncId(k as u32);
            let (Some((_, origins)), Some(record), Some(start)) = (code, self.record(function), self.start_of(function)) else { continue };
            let body = self.recorded.module.bodies[function].as_ref().unwrap();
            let mut latest: HashMap<u32, Span> = HashMap::new();
            let mut statements: HashMap<DefId, Vec<Span>> = HashMap::new();
            let mut marked: Option<(Mark, u32, Span)> = None;
            let mut add = |offset: u32, inside: u32, at: Span, moment: Moment| {
                if wanted(&record.inside[inside as usize], moment) {
                    found.push(Stop { at: start + offset as u64, place: Place { function, inside, at }, moment });
                }
            };
            for (offset, origin) in &origins.places {
                let (inside, at) = match *origin {
                    Origin::Inst(i) => (record.insts.get(i.0 as usize).copied().unwrap_or(0), body.spans[i]),
                    Origin::Term(b) => (record.terms.get(b.0 as usize).copied().unwrap_or(0), body.blocks[b].term_span),
                };
                let visit = &record.inside[inside as usize];
                let now = (visit.mark != Mark::Body).then_some((visit.mark, visit.from, at));
                if let Some((mark, of, at)) = marked
                    && now.is_none_or(|n| (n.0, n.1) != (mark, of))
                {
                    let moment = match mark {
                        Mark::Returns => Moment::Return,
                        Mark::Fails => Moment::Fail,
                        _ => Moment::Enter,
                    };
                    add(*offset, of, at, moment);
                }
                marked = now;
                let mut chain = vec![(inside, at)];
                while let Some((i, _)) = chain.last().filter(|c| c.0 != 0) {
                    let i = &record.inside[*i as usize];
                    chain.push((i.from, i.at));
                }
                for (inside, at) in chain.into_iter().rev() {
                    let visit = &record.inside[inside as usize];
                    if visit.mark != Mark::Body || at.is_none() || !self.is_shown(visit.def) {
                        continue;
                    }
                    let all = statements.entry(visit.def).or_insert_with(|| self.program.body(visit.def).map_or(vec![], statements_of));
                    let Some(statement) = all.iter().filter(|s| self.within(**s, at)).min_by_key(|s| self.sources.extent(**s)).copied() else { continue };
                    if latest.insert(inside, statement) != Some(statement) {
                        add(*offset, inside, statement, Moment::Before(statement));
                    }
                }
            }
        }
        found
    }

    pub fn result(&self, frame: &Frame, place: &Place, memory: &Memory, fails: bool, room: usize) -> Option<String> {
        let (record, body) = (self.record(place.function)?, self.body(place)?);
        let inside = &record.inside[place.inside as usize];
        let h = record.homes.iter().rev().find(|h| h.frame == inside.frame && h.local.0 as usize == body.locals.len() + fails as usize)?;
        self.recorded.show(h, self.address(frame, place.function, h)?, memory, room)
    }

    fn absence(&self, frame: &Frame, function: FuncId, h: &Home, memory: &Memory) -> Option<&'static str> {
        let mut now = [Presence::There as u8];
        memory.read(self.slot(frame, function, h.alive?)?, &mut now);
        [(Presence::Empty, "<no value>"), (Presence::Moved, "<moved>")].into_iter().find(|p| p.0 as u8 == now[0]).map(|p| p.1)
    }

    fn address(&self, frame: &Frame, function: FuncId, h: &Home) -> Option<u64> {
        self.slot(frame, function, h.slot)
    }

    fn slot(&self, frame: &Frame, function: FuncId, slot: Slot) -> Option<u64> {
        let (code, _) = self.code[function.0 as usize].as_ref()?;
        let offset = code.slots.get(slot.0 as usize).copied().flatten()?;
        Some(if offset >= 0 { frame.sp } else { frame.cfa - SLOTS_BELOW_CFA }.wrapping_add(offset as i64 as u64))
    }

    pub fn cause(&self, frame: &Frame) -> Option<Trap> {
        let (f, offset) = self.find(frame.pc - 1)?;
        let (_, origins) = self.code[f.0 as usize].as_ref()?;
        origins.traps.iter().find(|t| t.at == offset).copied()
    }

    pub fn inside(&self, place: &Place) -> &Inside {
        &self.recorded.records[place.function.0 as usize].as_ref().unwrap().inside[place.inside as usize]
    }

    pub fn body_start(&self, place: &Place) -> Span {
        self.body(place).map_or(place.at, |b| b.exprs[b.value.0].span)
    }

    pub fn statement(&self, place: &Place) -> Option<Span> {
        statements_of(self.body(place)?).into_iter().filter(|s| self.within(*s, place.at)).min_by_key(|s| self.sources.extent(*s))
    }

    pub fn line_starts(&self, file: std::ops::Range<u32>) -> Vec<u32> {
        let starts = self.stops(|_, m| matches!(m, Moment::Before(_)));
        starts.iter().filter(|s| file.contains(&self.sources.settled(s.place.at.lo))).filter_map(|s| self.sources.loc(s.place.at.lo)).map(|l| l.line).collect()
    }

    pub fn is_shown(&self, d: DefId) -> bool {
        d.is_some() && !self.program.is_std(d)
    }

    pub fn record(&self, f: FuncId) -> Option<&Record> {
        self.recorded.records[f.0 as usize].as_deref().filter(|r| !r.inside.is_empty())
    }

    pub fn body(&self, place: &Place) -> Option<&'static Body> {
        self.program.body(self.record(place.function)?.inside[place.inside as usize].def)
    }

    pub fn name(&self, place: &Place) -> String {
        let def = self.record(place.function).map_or(DefId::NONE, |r| r.inside[place.inside as usize].def);
        let whole = self.program.path(def);
        let short = whole.split_once('.').map_or(whole.as_str(), |w| w.1).to_string();
        let callback = self.record(place.function).is_some_and(|r| r.inside[place.inside as usize].callback);
        if callback { format!("a callback in {short}") } else { short }
    }

    pub fn variables(&self, frame: &Frame, place: &Place, memory: &Memory, room: usize) -> Vec<Variable> {
        let (Some(record), Some(body)) = (self.record(place.function), self.body(place)) else { return vec![] };
        let scopes = scopes(body);
        let inside = &record.inside[place.inside as usize];
        let closures = body.closures.iter().filter(|c| self.sources.holds(body.exprs[c.body].span, place.at.lo));
        let closure = closures.min_by_key(|c| self.sources.extent(body.exprs[c.body].span)).filter(|_| inside.callback);
        let is_seen = |l: LocalId| closure.is_none_or(|c| self.within(body.exprs[c.body].span, scopes[l.0 as usize]) || c.captures.iter().any(|k| k.local == l));
        let mut out: Vec<(u32, Variable)> = vec![];
        for h in record.homes.iter().rev().filter(|h| h.frame == inside.frame && (h.local.0 as usize) < scopes.len() && is_seen(h.local)) {
            if out.iter().any(|o| o.0 == h.local.0) || self.sources.is_made_by_std(body.locals[h.local].span) || !self.sources.holds(scopes[h.local.0 as usize], place.at.lo) {
                continue;
            }
            let name = base_name(h.name);
            let argument = match closure {
                Some(c) => c.params.iter().any(|p| p.local == h.local),
                None => body.params.contains(&h.local),
            };
            if !argument && out.iter().any(|o| o.1.name == name && scopes[o.0 as usize].lo >= scopes[h.local.0 as usize].lo) {
                continue;
            }
            let value = match self.absence(frame, place.function, h, memory) {
                Some(why) => Some(why.into()),
                None => {
                    let Some(address) = self.address(frame, place.function, h) else { continue };
                    self.recorded.show(h, address, memory, room)
                }
            };
            out.push((h.local.0, Variable { name, value: value.unwrap_or_else(|| "?".into()), argument, local: h.local, bound_at: self.bound_by_loop(body, h.local) }));
        }
        out.sort_by_key(|v| v.0);
        out.into_iter().map(|v| v.1).collect()
    }

    fn bound_by_loop(&self, body: &Body, l: LocalId) -> Option<Span> {
        let at = body.locals[l].span;
        body.exprs.iter().any(|e| matches!(e.kind, ExprKind::For { pat, .. } if self.within(body.pats[pat].span, at))).then_some(at)
    }

    fn within(&self, outer: Span, inner: Span) -> bool {
        self.sources.holds(outer, inner.lo) && self.sources.holds(outer, inner.hi.saturating_sub(1).max(inner.lo))
    }
}

fn statements_of(body: &Body) -> Vec<Span> {
    let span = |e: ExprId| if e.is_some() { body.exprs[e].span } else { Span::NONE };
    let of_blocks = body.exprs.iter().flat_map(|e| match e.kind {
        ExprKind::Block { stmts, tail } => body.stmts[stmts].iter().map(|s| s.span).chain([span(tail)]).collect(),
        _ => vec![],
    });
    let mut found: Vec<Span> = of_blocks.chain(body.arms.raw.iter().map(|a| span(a.body))).chain(body.closures.iter().map(|c| span(c.body))).chain([span(body.value.0)]).collect();
    found.retain(|s| !s.is_none());
    found
}

struct Stack<'a> {
    memory: &'a Memory,
    held: RefCell<(u64, Vec<u8>)>,
}

impl Stack<'_> {
    fn word(&self, at: u64) -> Option<u64> {
        let mut held = self.held.borrow_mut();
        let from = at & !(SAVED as u64 - 1);
        if held.0 != from || held.1.is_empty() {
            let mut b = vec![0; SAVED];
            if !self.memory.read(from, &mut b) {
                return self.memory.word(at);
            }
            *held = (from, b);
        }
        let i = (at - from) as usize;
        held.1.get(i..i + 8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).or_else(|| self.memory.word(at))
    }
}
