use super::breaks::BREAK;
use super::tracee::{Memory, Registers};
use crate::cli::{Command, Options};
use crate::driver::{Project, Proofs, lower_options, prove_options};
use crate::library::Library;
use crate::modules::Loader;
use dream_base::par::par_map;
use dream_base::{SourceMap, Span};
use dream_fast::{Cause, Origin, Origins};
use dream_ir::FuncId;
use dream_lower::{Home, Inside, Mark, Memory as _, Record, Recorded, scopes};
use dream_store::Store;
use dream_thir::{Body, DefId, ExprId, ExprKind, LocalId, Program};
use dream_x64::obj::Code;
use std::cell::RefCell;
use std::collections::HashMap;

const MOST_FRAMES: usize = 1 << 21;
const LONGEST_PROLOGUE: usize = 48;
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
    aligned: bool,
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
    pub fn compute(o: &Options, text: &[(String, u64, u64)]) -> Option<Tables> {
        let project = Project::locate(o).ok()?;
        let files = project.files(o).ok()?;
        let store = project.cache_directory(o).zip(dream_store::compiler_identity()).map(|(d, id)| Store::open(d.join("store"), id));
        let library = Library::std().ok()?;
        let names = Box::leak(Box::new(library.names));
        let mut loader = Loader::new(&project.modules_root, project.std.clone(), library.loaded);
        loader.load(&files, &[]).ok()?;
        let loaded = Box::leak(Box::new(loader.loaded));
        dream_expand::expand_with(&mut loaded.asts, &mut loaded.sources, names, Default::default());
        let sources = &loaded.sources;
        let first = library.checked.program().defs.len();
        let options = dream_sema::Options { tested_files: if o.command == Command::Test { files.len() } else { 0 }, ..Default::default() };
        let (checked, _) = dream_sema::check_by_owner(library.checked, &loaded.asts, sources, options);
        let checked = Box::leak(Box::new(checked));
        let program = checked.program_mut();
        let users: Vec<DefId> = program.defs.ids().skip(first).collect();
        dream_borrow::check_tracked(program, &users);
        let proofs = store.as_ref().map(Proofs);
        dream_prove::prove_and_keep(program, prove_options(o, first), proofs.as_ref().map(|c| c as _));
        let program: &'static Program = program;
        let recorded = dream_lower::lower_recorded(program, sources, lower_options(o))?;
        let module = &recorded.module;
        let code: Vec<_> = par_map(module.bodies.len(), 8, |i| {
            let id = FuncId(i as u32);
            module.bodies[id].as_ref().filter(|_| recorded.records[i].is_some()).map(|f| dream_fast::compile_with_origins(module, id, f))
        });
        let known: HashMap<&str, FuncId> = module.decls.iter_enumerated().filter(|(id, _)| code[id.0 as usize].is_some()).map(|(id, d)| (&*d.name, id)).collect();
        let mut placed: Vec<(u64, u64, Option<FuncId>)> = text.iter().filter(|t| t.2 > 0).map(|(n, a, l)| (*a, *l, known.get(n.as_str()).copied())).collect();
        placed.sort();
        Some(Tables { program, sources, recorded, code, placed })
    }

    pub fn start_of(&self, f: FuncId) -> Option<u64> {
        self.placed.iter().find(|p| p.2 == Some(f)).map(|p| p.0)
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
        now.iter().zip(&wanted).all(|(n, w)| n == w || *n == BREAK)
    }

    fn find(&self, pc: u64) -> Option<(FuncId, u32)> {
        let (at, _, f) = self.around(pc)?;
        Some((f?, (pc - at) as u32))
    }

    fn around(&self, pc: u64) -> Option<(u64, u64, Option<FuncId>)> {
        let i = self.placed.partition_point(|p| p.0 <= pc);
        let found = *self.placed.get(i.checked_sub(1)?)?;
        (pc < found.0 + found.1).then_some(found)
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
            let (mut at, mut depth, mut saved, mut aligned) = (0usize, 8u64, vec![], false);
            while inside
                && at < offset as usize
                && let Some((len, step)) = prologue_step(&code[at..])
            {
                at += len;
                match step {
                    Step::Push(reg) => {
                        depth += 8;
                        saved.push((reg, depth));
                    }
                    Step::Reserve(n) => {
                        depth += n;
                        break;
                    }
                    Step::FramePointer => {
                        aligned = true;
                        break;
                    }
                }
            }
            let cfa = if aligned { r.get(5) } else { r.sp() }.wrapping_add(depth);
            out.push(Frame { pc: r.pc() + (out.is_empty() as u64), sp: r.sp(), cfa, aligned });
            let Some(back) = stack.word(cfa.wrapping_sub(8)) else { break };
            for (reg, depth) in saved {
                let Some(v) = stack.word(cfa.wrapping_sub(depth)) else { return out };
                r.set(reg, v);
            }
            r.set(4, cfa);
            r.set_pc(back);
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
            if self.is_shown(i.def) && !at.is_none() && i.mark == Mark::Body {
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
                    let Some(statement) = all.iter().filter(|s| within(**s, at)).min_by_key(|s| s.hi - s.lo).copied() else { continue };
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

    fn address(&self, frame: &Frame, function: FuncId, h: &Home) -> Option<u64> {
        let (code, _) = self.code[function.0 as usize].as_ref()?;
        let offset = code.slots.get(h.slot.0 as usize).copied().flatten()?;
        Some(if frame.aligned { frame.sp } else { frame.cfa - 8 }.wrapping_add(offset as i64 as u64))
    }

    pub fn cause(&self, frame: &Frame) -> Option<(Cause, dream_ir::Type)> {
        let (f, offset) = self.find(frame.pc - 1)?;
        let (_, origins) = self.code[f.0 as usize].as_ref()?;
        origins.traps.iter().find(|t| t.0 == offset).map(|t| (t.1, t.2))
    }

    pub fn inside(&self, place: &Place) -> &Inside {
        &self.recorded.records[place.function.0 as usize].as_ref().unwrap().inside[place.inside as usize]
    }

    pub fn body_start(&self, place: &Place) -> Span {
        self.body(place).map_or(place.at, |b| b.exprs[b.value.0].span)
    }

    pub fn statement(&self, place: &Place) -> Option<Span> {
        statements_of(self.body(place)?).into_iter().filter(|s| within(*s, place.at)).min_by_key(|s| s.hi - s.lo)
    }

    pub fn line_starts(&self, file: std::ops::Range<u32>) -> Vec<u32> {
        let starts = self.stops(|_, m| matches!(m, Moment::Before(_)));
        starts.iter().filter_map(|s| self.sources.loc(s.place.at.lo).filter(|_| file.contains(&s.place.at.lo))).map(|l| l.line).collect()
    }

    pub fn is_shown(&self, d: DefId) -> bool {
        d.is_some() && !self.program.is_std(d)
    }

    pub fn record(&self, f: FuncId) -> Option<&Record> {
        self.recorded.records[f.0 as usize].as_deref()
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
        let closures = body.closures.iter().filter(|c| contains(body.exprs[c.body].span, place.at));
        let closure = closures.min_by_key(|c| body.exprs[c.body].span.hi - body.exprs[c.body].span.lo).filter(|_| inside.callback);
        let is_seen = |l: LocalId| closure.is_none_or(|c| within(body.exprs[c.body].span, scopes[l.0 as usize]) || c.captures.iter().any(|k| k.local == l));
        let mut out: Vec<(u32, Variable)> = vec![];
        for h in record.homes.iter().rev().filter(|h| h.frame == inside.frame && (h.local.0 as usize) < scopes.len() && is_seen(h.local)) {
            if out.iter().any(|o| o.0 == h.local.0) || !contains(scopes[h.local.0 as usize], place.at) {
                continue;
            }
            if out.iter().any(|o| o.1.name == h.name.as_str() && scopes[o.0 as usize].lo >= scopes[h.local.0 as usize].lo) {
                continue;
            }
            let Some(address) = self.address(frame, place.function, h) else { continue };
            let value = self.recorded.show(h, address, memory, room);
            let argument = match closure {
                Some(c) => c.params.iter().any(|p| p.local == h.local),
                None => body.params.contains(&h.local),
            };
            out.push((h.local.0, Variable { name: h.name.as_str(), value: value.unwrap_or_else(|| "?".into()), argument, local: h.local, bound_at: bound_by_loop(body, h.local) }));
        }
        out.sort_by_key(|v| v.0);
        out.into_iter().map(|v| v.1).collect()
    }
}

fn bound_by_loop(body: &Body, l: LocalId) -> Option<Span> {
    let at = body.locals[l].span;
    body.exprs.iter().any(|e| matches!(e.kind, ExprKind::For { pat, .. } if within(body.pats[pat].span, at))).then_some(at)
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

fn contains(outer: Span, inner: Span) -> bool {
    !outer.is_none() && outer.lo <= inner.lo && inner.lo < outer.hi
}

fn within(outer: Span, inner: Span) -> bool {
    contains(outer, inner) && inner.hi <= outer.hi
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

enum Step {
    Push(u8),
    Reserve(u64),
    FramePointer,
}

fn prologue_step(code: &[u8]) -> Option<(usize, Step)> {
    Some(match *code {
        [op @ 0x50..=0x57, ..] => (1, Step::Push(op & 7)),
        [0x41, op @ 0x50..=0x57, ..] => (2, Step::Push(8 | op & 7)),
        [0x48, 0x83, 0xec, n, ..] => (4, Step::Reserve(n as i8 as u32 as u64)),
        [0x48, 0x81, 0xec, a, b, c, d, ..] => (7, Step::Reserve(u32::from_le_bytes([a, b, c, d]) as u64)),
        [0x48, 0x8b, 0xec, ..] | [0x48, 0x89, 0xe5, ..] => (3, Step::FramePointer),
        _ => return None,
    })
}

pub fn symbols(program: &std::path::Path) -> Option<Vec<(String, u64, u64)>> {
    let file = std::fs::read(program).ok()?;
    let number = |at: usize, n: usize| -> Option<u64> { Some(file.get(at..at + n)?.iter().rev().fold(0, |v, b| v << 8 | *b as u64)) };
    let sections = number(40, 8)? as usize;
    let count = number(60, 2)? as usize;
    const SYMBOLS: u64 = 2;
    let table = (0..count).map(|i| sections + i * 64).find(|s| number(s + 4, 4) == Some(SYMBOLS))?;
    let (at, size) = (number(table + 24, 8)? as usize, number(table + 32, 8)? as usize);
    let names = number(sections + number(table + 40, 4)? as usize * 64 + 24, 8)? as usize;
    let mut out = vec![];
    for s in (at..at + size).step_by(24) {
        let from = names + number(s, 4)? as usize;
        let len = file.get(from..)?.iter().position(|b| *b == 0)?;
        let name = String::from_utf8_lossy(&file[from..from + len]).into_owned();
        out.push((name, number(s + 8, 8)?, number(s + 16, 8)?));
    }
    Some(out)
}
