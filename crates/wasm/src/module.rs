use crate::code::{Fun, Label, Num, Op};
use crate::constants::hoist;
use crate::helpers::Helper;
use crate::locals;
use crate::op::{i32_load, memory_copy, memory_fill, unreachable_};
use crate::prepare::{loops, prepare, unknown_to_engines};
use crate::select::{Role, select};
use crate::shape::Shape;
use crate::map::{Mark, source_map};
use crate::structure::{Finished, finish, shape};
use crate::thin::thin;
use crate::write::Bytes;
use dream_base::par::par_map_large;
use dream_cpu::{Feature, Features};
use dream_base::{IndexVec, SourceMap, Span};
use dream_ir::{Callee, END_WORD, FuncId, Function, GlobalId, Inst, MIDDLE_WORD, Module, OTHER_WORD, SCRATCH_START_WORD, Sym, THREAD_BLOCK_WORDS, Term, TrapCode, WRITE_WORD};
use dream_link::{LineIndex, STACK_NEED_PREFIX, what_gives_back};
use std::collections::{HashMap, HashSet};

pub const TRAPPED: &str = "std.rt.trapped";
pub const START: &str = "start";
pub const COMMAND: &str = "_start";
const PAGE: u32 = 1 << 16;
const FIRST_ADDRESS: u32 = 1 << 16;
const FIRST_ADDRESS_OF_SMALL: u32 = 1 << 12;
const LEAST_STACK: u32 = 1 << 16;
const ZEROED_BESIDE_DATA: u64 = 1 << 16;
const STACK_LIMIT_WORD: u32 = 5;
const STACK_FLOOR_WORD: u32 = 242;
const LAST_STACK: u32 = 1 << 14;
const ROOM_FOR_TEXTS: u64 = 4 << 20;
const EDGE_OF_TEXTS: u64 = 65536;
const TEXT_WORDS: [(i32, u64); 5] = [(WRITE_WORD, 0), (OTHER_WORD, ROOM_FOR_TEXTS), (MIDDLE_WORD, ROOM_FOR_TEXTS), (SCRATCH_START_WORD, 0), (END_WORD, 2 * ROOM_FOR_TEXTS - EDGE_OF_TEXTS)];
const OUTPUT_WORDS: [u32; 2] = [217, 224];
const ROOM_FOR_OUTPUT: u64 = 1 << 16;
const FREE_WORD: u32 = 226;
const STEP_OF_FREE: u64 = 4096;
const LONGEST_GAP: usize = 8;
const FEWEST_TRAPS_WITH_ONE_END: usize = 16;
const LINE_BITS: u32 = 20;
const COLUMN_BITS: u32 = 12;
const ADDRESS_BITS: u32 = 28;
const LONG_RECORD: u32 = 15;

#[derive(Clone, Copy, Debug)]
pub struct Options<'a> {
    pub names: bool,
    pub stack: u32,
    pub is_command: bool,
    pub small: bool,
    pub features: Features,
    pub starts_with_a_check: bool,
    pub map: Option<&'a str>,
}
impl Default for Options<'_> {
    fn default() -> Self {
        Options { names: true, stack: 1 << 20, is_command: false, small: false, features: Features::NONE, starts_with_a_check: false, map: None }
    }
}
impl Options<'_> {
    pub fn first_address(&self) -> u32 {
        if self.small { FIRST_ADDRESS_OF_SMALL } else { FIRST_ADDRESS }
    }
}

pub struct Written {
    pub module: Vec<u8>,
    pub map: Option<String>,
}

pub struct Program<'a> {
    pub module: &'a Module,
    pub sources: &'a SourceMap,
}

struct Compiled {
    ops: Vec<Op>,
    spans: Vec<Span>,
    tables: Vec<Vec<Label>>,
    vectors: Vec<[u8; 16]>,
    locals: Vec<Num>,
    frame: u32,
}

type Signature = (Vec<Num>, Vec<Num>);

#[derive(Default)]
struct Types {
    list: Vec<Signature>,
    of: HashMap<Signature, u32>,
}
impl Types {
    fn index(&mut self, s: Signature) -> u32 {
        *self.of.entry(s).or_insert_with_key(|s| {
            self.list.push(s.clone());
            self.list.len() as u32 - 1
        })
    }
}

fn compile(m: &Module, f: &Function, options: &Options, role: Role) -> Result<Compiled, String> {
    if let Some(op) = unknown_to_engines(f) {
        return Err(format!("{op} has no instruction in WebAssembly"));
    }
    let f = prepare(f, options);
    let mut body = select(m, &f, options, role)?;
    let (cfg, loops) = loops(&f);
    let mut locals = locals::assign(&mut body, &cfg, &loops);
    let shaped = shape(&mut body, &cfg, &loops);
    let mut finished = finish(&shaped, &locals);
    hoist(&mut finished, &mut body.vectors, body.params, &mut locals.types);
    thin(&mut finished, &body.vectors, body.params, &mut locals.types, options.small);
    let Finished { mut ops, mut spans } = finished;
    if ops.last() == Some(&Op::End) && Shape::of(&f.sig).signature().1 != [] {
        ops.push(Op::Plain(unreachable_));
        spans.push(Span::NONE);
    }
    Ok(Compiled { ops, spans, tables: shaped.tables, vectors: body.vectors, locals: locals.types, frame: body.frame })
}

struct Reached {
    functions: Vec<FuncId>,
    globals: Vec<GlobalId>,
}

fn reach(m: &Module, roots: Vec<FuncId>) -> Reached {
    let (mut functions, mut globals) = (vec![false; m.decls.len()], vec![false; m.globals.len()]);
    let mut work: Vec<Sym> = roots.into_iter().map(Sym::Func).collect();
    while let Some(s) = work.pop() {
        match s {
            Sym::Func(id) => {
                if std::mem::replace(&mut functions[id.0 as usize], true) {
                    continue;
                }
                let Some(f) = &m.bodies[id] else { continue };
                for b in f.blocks.iter() {
                    for i in &b.insts {
                        match f.insts[*i].op {
                            Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) => work.push(Sym::Func(g)),
                            Inst::GlobalAddr(g, _) => work.push(Sym::Global(g)),
                            _ => {}
                        }
                    }
                    if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term {
                        work.push(Sym::Func(g));
                    }
                }
            }
            Sym::Global(id) => {
                if !std::mem::replace(&mut globals[id.0 as usize], true) {
                    work.extend(m.globals[id].relocs.iter().map(|r| r.1));
                }
            }
        }
    }
    Reached { functions: m.decls.ids().filter(|f| functions[f.0 as usize]).collect(), globals: m.globals.ids().filter(|g| globals[g.0 as usize]).collect() }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Record {
    file: u32,
    line: u32,
    column: u32,
    code: TrapCode,
}

#[derive(Default)]
struct Data {
    base: u32,
    bytes: Vec<u8>,
}
impl Data {
    fn place(&mut self, bytes: &[u8], align: u32) -> u32 {
        while !(self.base + self.bytes.len() as u32).is_multiple_of(align) {
            self.bytes.push(0);
        }
        let at = self.base + self.bytes.len() as u32;
        self.bytes.extend_from_slice(bytes);
        at
    }
    fn write(&mut self, at: u32, bytes: &[u8]) {
        let k = (at - self.base) as usize;
        self.bytes[k..k + bytes.len()].copy_from_slice(bytes);
    }
}

struct Places {
    functions: HashMap<Fun, u32>,
    globals: IndexVec<GlobalId, u32>,
    records: HashMap<(Span, TrapCode), u32>,
    trapped: Option<u32>,
    traps_end: bool,
    thread: u32,
    table: HashMap<FuncId, u32>,
    sigs: Vec<u32>,
    hidden: Vec<(Num, u8)>,
}

pub fn write(p: &Program, options: Options) -> Result<Written, String> {
    let m = p.module;
    let fuses = |f: &Function| f.insts.iter().any(|i| matches!(i.op, Inst::Fma(..)));
    let options = Options { starts_with_a_check: options.features.has(Feature::RelaxedSimd) && m.bodies.iter().flatten().any(fuses), ..options };
    let exports: Vec<(FuncId, &str)> = m.decls.iter_enumerated().filter(|(id, _)| m.bodies[*id].is_some()).filter_map(|(id, d)| Some((id, d.name.strip_prefix(dream_obj::EXPORT_PREFIX)?))).collect();
    let trapped = m.find(TRAPPED);
    let mut roots: Vec<FuncId> = exports.iter().map(|e| e.0).collect();
    roots.extend(m.entry);
    let mut code: Vec<(Fun, Compiled)> = vec![];
    let compile_all = |functions: &[FuncId], code: &mut Vec<(Fun, Compiled)>| -> Result<(), String> {
        let done: HashSet<Fun> = code.iter().map(|c| c.0).collect();
        let new: Vec<FuncId> = functions.iter().copied().filter(|f| m.bodies[*f].is_some() && !done.contains(&Fun::Module(*f))).collect();
        let compiled = par_map_large(new.len(), |k| {
            let id = new[k];
            let _within = dream_base::crash::within(&m.decls[id].name, "code");
            compile(m, m.bodies[id].as_ref().unwrap(), &options, if m.entry == Some(id) { Role::Entry } else { Role::Plain }).map_err(|why| format!("`{}`: {why}", m.decls[id].name))
        });
        for (id, c) in new.iter().zip(compiled) {
            code.push((Fun::Module(*id), c?));
        }
        Ok(())
    };
    let has_std = trapped.is_some();
    let mut reached = reach(m, roots.clone());
    compile_all(&reached.functions, &mut code)?;
    if trapped.is_some() && code.iter().any(|(_, c)| c.ops.iter().any(|op| matches!(op, Op::Trap(..) | Op::TrapIf(..)))) {
        roots.extend(trapped);
        reached = reach(m, roots);
        compile_all(&reached.functions, &mut code)?;
    }
    let trapped = trapped.filter(|t| reached.functions.contains(t));
    let declared: Vec<FuncId> = reached.functions.iter().copied().filter(|f| m.bodies[*f].is_none()).collect();

    let mut done = 0;
    while done < code.len() {
        let mut wanted = vec![];
        for (_, c) in &code[done..] {
            wanted.extend(c.ops.iter().filter_map(|op| if let Op::Call(Fun::Helper(h)) = op { Some(*h) } else { None }));
        }
        done = code.len();
        wanted.sort_unstable();
        wanted.dedup();
        for h in wanted {
            if !code.iter().any(|c| c.0 == Fun::Helper(h)) {
                code.push((Fun::Helper(h), compile(m, &Helper::ALL[h as usize].body(), &Options { map: None, ..options }, Role::Helper)?));
            }
        }
    }

    let (mut hidden, mut table) = (vec![], vec![]);
    let (mut uses_thread, mut calls_by_table, mut spans) = (false, false, vec![]);
    for (_, c) in &code {
        for op in &c.ops {
            match *op {
                Op::Func(f) => table.push(f),
                Op::CallIndirect(_) | Op::ReturnCallIndirect(_) => calls_by_table = true,
                Op::ThreadBlock | Op::StackLimit => uses_thread = true,
                Op::TrapIf(code, span) | Op::Trap(code, span) if trapped.is_some() => spans.push((span, code)),
                Op::GetHidden(num, n) | Op::SetHidden(num, n) if !hidden.contains(&(num, n)) => hidden.push((num, n)),
                _ => {}
            }
        }
    }
    for g in &reached.globals {
        table.extend(m.globals[*g].relocs.iter().filter_map(|r| if let Sym::Func(f) = r.1 { Some(f) } else { None }));
    }
    table.sort_unstable();
    table.dedup();
    let has_table = calls_by_table || !table.is_empty();
    code.sort_by_cached_key(|c| (without_types(&name_of(m, c.0)), c.1.ops.len()));

    let mut types = Types::default();
    let mut places = Places {
        functions: HashMap::new(),
        globals: IndexVec::from_elem(0, m.globals.len()),
        records: HashMap::new(),
        trapped: None,
        traps_end: false,
        thread: 0,
        table: table.iter().enumerate().map(|(k, f)| (*f, k as u32 + 1)).collect(),
        sigs: vec![],
        hidden,
    };
    let mut imports = Bytes::default();
    let mut imported = 0;
    for id in &declared {
        let d = &m.decls[*id];
        let Some((name, from)) = dream_obj::extern_of(&d.name) else { return Err(format!("`{}` is used but has no code", d.name)) };
        if from == Some("wasm") {
            continue;
        }
        imports.name(from.unwrap_or("env"));
        imports.name(name);
        imports.byte(0);
        imports.u32(types.index(Shape::of(&d.sig).signature()));
        places.functions.insert(Fun::Module(*id), imported);
        imported += 1;
    }
    let mut functions = Bytes::default();
    let start = m.entry.map(|id| (id, Shape::of(&m.decls[id].sig).signature()));
    let wrapped = start.as_ref().is_some_and(|(_, s)| *s != (vec![], vec![]));
    let ending = trapped.filter(|_| options.small && spans.len() >= FEWEST_TRAPS_WITH_ONE_END);
    let added = wrapped as usize + ending.is_some() as usize;
    functions.u32((code.len() + added) as u32);
    for (k, (f, _)) in code.iter().enumerate() {
        let sig = match f {
            Fun::Module(id) => Shape::of(&m.decls[*id].sig),
            Fun::Helper(h) => Shape::of(&Helper::ALL[*h as usize].sig()),
        };
        functions.u32(types.index(sig.signature()));
        places.functions.insert(*f, imported + k as u32);
    }
    if wrapped {
        functions.u32(types.index((vec![], vec![])));
    }
    places.trapped = trapped.map(|t| places.functions[&Fun::Module(t)]);
    if ending.is_some() {
        functions.u32(types.index((vec![Num::I32], vec![])));
        places.trapped = Some(imported + (code.len() + wrapped as usize) as u32);
        places.traps_end = true;
    }
    let mut used_sigs = vec![false; m.sigs.len()];
    for (_, c) in &code {
        for op in &c.ops {
            if let Op::CallIndirect(s) | Op::ReturnCallIndirect(s) = op {
                used_sigs[s.0 as usize] = true;
            }
        }
    }
    places.sigs = m.sigs.iter().zip(&used_sigs).map(|(s, used)| if *used { types.index(Shape::of(s).signature()) } else { 0 }).collect();

    let mut data = Data { base: options.first_address(), bytes: vec![] };
    if uses_thread {
        places.thread = data.place(&[0; THREAD_BLOCK_WORDS * 8], 64);
        data.write(places.thread, &places.thread.to_le_bytes());
    }
    let is_zero = |g: &GlobalId| m.globals[*g].data.iter().all(|b| *b == 0) && m.globals[*g].relocs.is_empty() && !m.globals[*g].name.starts_with(STACK_NEED_PREFIX);
    let (zeroed, mut filled): (Vec<GlobalId>, Vec<GlobalId>) = reached.globals.iter().partition(|g| is_zero(g));
    filled.sort_by_key(|g| m.globals[*g].data.len() as u64 + m.globals[*g].zeroed);
    for &g in &filled {
        let v = &m.globals[g];
        places.globals[g] = data.place(&v.data, 1 << v.align_log2);
        let rest = data.bytes.len() + v.zeroed as usize;
        data.bytes.resize(rest, 0);
    }
    records(p.sources, spans, &mut data, &mut places);
    let mut end = data.base as u64 + data.bytes.len() as u64;
    let room = |g: &GlobalId| m.globals[*g].data.len() as u64 + m.globals[*g].zeroed;
    let (large, little): (Vec<GlobalId>, Vec<GlobalId>) = zeroed.iter().partition(|g| room(g) > ZEROED_BESIDE_DATA);
    let mut place_zeroed = |list: &[GlobalId], end: &mut u64| -> Result<(), String> {
        for g in list {
            *end = end.next_multiple_of(1 << m.globals[*g].align_log2);
            places.globals[*g] = *end as u32;
            *end += room(g);
            if *end > u32::MAX as u64 {
                return Err("the static data does not fit into 4 GB".into());
            }
        }
        Ok(())
    };
    place_zeroed(&little, &mut end)?;
    let floor = end.next_multiple_of(16);
    let top = floor + LEAST_STACK.max(options.stack).next_multiple_of(16) as u64;
    end = top;
    place_zeroed(&large, &mut end)?;
    if uses_thread {
        let floor = floor as u32 + if has_std { LAST_STACK } else { 0 };
        for word in [STACK_LIMIT_WORD, STACK_FLOOR_WORD] {
            data.write(places.thread + word * 4, &floor.to_le_bytes());
        }
    }
    let mut free = None;
    if uses_thread && has_std {
        let output = end.next_multiple_of(16);
        OUTPUT_WORDS.iter().for_each(|w| data.write(places.thread + w * 4, &(output as u32).to_le_bytes()));
        let texts = (output + ROOM_FOR_OUTPUT).next_multiple_of(ROOM_FOR_TEXTS);
        TEXT_WORDS.iter().for_each(|(w, at)| data.write(places.thread + *w as u32 * 4, &((texts + at) as u32).to_le_bytes()));
        let first = (output + ROOM_FOR_OUTPUT).next_multiple_of(STEP_OF_FREE);
        if first < texts {
            data.write(places.thread + FREE_WORD * 4, &(first as u32).to_le_bytes());
            free = Some((first as u32, (texts - first) as u32));
        }
        end = texts + 2 * ROOM_FOR_TEXTS;
        if end > u32::MAX as u64 {
            return Err("the static data does not fit into 4 GB".into());
        }
    }
    let pointer = pointer_bytes(m);
    for &g in &filled {
        for (at, s, add) in &m.globals[g].relocs {
            let value = match s {
                Sym::Func(f) => places.table[f],
                Sym::Global(g) => (places.globals[*g] as i64 + add) as u32,
            };
            data.write(places.globals[g] + at, &(value as u64).to_le_bytes()[..pointer]);
        }
    }

    write_needs(m, &reached.globals, &code, &places, &mut data)?;

    let bodies: Vec<(Bytes, Vec<Mark>)> = par_map_large(code.len(), |k| body(&code[k].1, &places, options.map.is_some()));
    let mut whole = Bytes(b"\0asm\x01\0\0\0".to_vec());
    let mut s = Bytes::default();
    s.u32(types.list.len() as u32);
    for (params, results) in &types.list {
        s.byte(0x60);
        s.nums(params);
        s.nums(results);
    }
    whole.section(1, &s);
    if imported > 0 {
        let mut s = Bytes::default();
        s.u32(imported);
        s.0.extend_from_slice(&imports.0);
        whole.section(2, &s);
    }
    whole.section(3, &functions);
    if has_table {
        let mut s = Bytes::default();
        s.0.extend_from_slice(&[1, 0x70, 0]);
        s.u32(table.len() as u32 + 1);
        whole.section(4, &s);
    }
    let mut s = Bytes::default();
    s.0.extend_from_slice(&[1, 0]);
    s.u32(end.div_ceil(PAGE as u64) as u32);
    whole.section(5, &s);
    let mut s = Bytes::default();
    s.u32(1 + places.hidden.len() as u32);
    s.0.extend_from_slice(&[Num::I32 as u8, 1]);
    s.constant(top as i32);
    s.byte(0x0b);
    for (num, _) in &places.hidden {
        s.0.extend_from_slice(&[*num as u8, 1]);
        nothing(&mut s, *num);
        s.byte(0x0b);
    }
    whole.section(6, &s);

    let mut s = Bytes::default();
    let starts: &[&str] = if options.is_command { &[START, COMMAND] } else { &[START] };
    s.u32((1 + has_table as usize + if start.is_some() { starts.len() } else { 0 } + exports.len()) as u32);
    s.name("memory");
    s.0.extend_from_slice(&[2, 0]);
    if has_table {
        s.name("table");
        s.0.extend_from_slice(&[1, 0]);
    }
    if let Some((id, _)) = &start {
        for name in starts {
            s.name(name);
            s.byte(0);
            s.u32(if wrapped { imported + code.len() as u32 } else { places.functions[&Fun::Module(*id)] });
        }
    }
    for (id, name) in &exports {
        s.name(name);
        s.byte(0);
        s.u32(places.functions[&Fun::Module(*id)]);
    }
    whole.section(7, &s);
    if !table.is_empty() {
        let mut s = Bytes::default();
        s.0.extend_from_slice(&[1, 0]);
        s.constant(1);
        s.byte(0x0b);
        s.u32(table.len() as u32);
        table.iter().for_each(|f| s.u32(places.functions[&Fun::Module(*f)]));
        whole.section(9, &s);
    }
    let mut s = Bytes::default();
    s.u32((bodies.len() + added) as u32);
    let mut marks: Vec<Mark> = vec![];
    for (b, own) in &bodies {
        s.u32(b.0.len() as u32);
        marks.extend(own.iter().map(|k| Mark { at: k.at + s.0.len() as u32, ..*k }));
        marks.extend(options.map.map(|_| Mark { at: (s.0.len() + b.0.len()) as u32, span: Span::NONE }));
        s.0.extend_from_slice(&b.0);
    }
    if let Some((id, (params, results))) = start.as_ref().filter(|_| wrapped) {
        let mut b = Bytes::default();
        b.byte(0);
        params.iter().for_each(|n| nothing(&mut b, *n));
        b.byte(0x10);
        b.u32(places.functions[&Fun::Module(*id)]);
        results.iter().for_each(|_| b.byte(0x1a));
        b.byte(0x0b);
        s.u32(b.0.len() as u32);
        s.0.extend_from_slice(&b.0);
    }
    if let Some(trapped) = ending {
        let mut b = Bytes::default();
        b.0.extend_from_slice(&[0, 0x20, 0, 0x10]);
        b.u32(places.functions[&Fun::Module(trapped)]);
        b.code(unreachable_);
        b.byte(0x0b);
        s.u32(b.0.len() as u32);
        s.0.extend_from_slice(&b.0);
    }
    whole.section(10, &s);
    let code_start = whole.0.len() - s.0.len();
    segments(&data, free, &mut whole);
    if options.names {
        let mut list: Vec<(u32, String)> = places.functions.iter().map(|(f, k)| (*k, name_of(m, *f))).collect();
        list.sort_unstable();
        let mut names = Bytes::default();
        names.u32(list.len() as u32);
        for (k, name) in list {
            names.u32(k);
            names.name(&name);
        }
        let mut s = Bytes::default();
        s.section(1, &names);
        whole.custom("name", &s);
    }
    let map = options.map.map(|url| {
        let mut s = Bytes::default();
        s.name(url);
        whole.custom("sourceMappingURL", &s);
        source_map(p.sources, &marks, code_start as u32)
    });
    Ok(Written { module: whole.0, map })
}

pub fn pointer_bytes(m: &Module) -> usize {
    m.pointer().bytes() as usize
}

fn name_of(m: &Module, f: Fun) -> String {
    match f {
        Fun::Module(id) => m.decls[id].name.clone(),
        Fun::Helper(h) => Helper::ALL[h as usize].name().into(),
    }
}

fn without_types(name: &str) -> String {
    let mut depth = 0;
    name.chars()
        .filter(|c| {
            depth += (*c == '<') as usize;
            let is_kept = depth == 0;
            depth -= (*c == '>' && depth > 0) as usize;
            is_kept
        })
        .collect()
}

fn nothing(s: &mut Bytes, n: Num) {
    match n {
        Num::I32 | Num::I64 => s.0.extend_from_slice(&[if n == Num::I32 { 0x41 } else { 0x42 }, 0]),
        Num::F32 => s.0.extend_from_slice(&[0x43, 0, 0, 0, 0]),
        Num::F64 => s.0.extend_from_slice(&[0x44, 0, 0, 0, 0, 0, 0, 0, 0]),
        Num::V128 => {
            s.0.extend_from_slice(&[0xfd, 12]);
            s.0.extend_from_slice(&[0; 16]);
        }
    }
}

const LEAST_KNOWN_NEED: u32 = 16;

fn write_needs(m: &Module, globals: &[GlobalId], code: &[(Fun, Compiled)], places: &Places, data: &mut Data) -> Result<(), String> {
    let asked: Vec<(GlobalId, &str)> = globals.iter().filter_map(|g| Some((*g, m.globals[*g].name.strip_prefix(STACK_NEED_PREFIX)?))).collect();
    if asked.is_empty() {
        return Ok(());
    }
    let of: HashMap<Fun, &Compiled> = code.iter().map(|(f, c)| (*f, c)).collect();
    let names: HashMap<&str, FuncId> = m.decls.iter_enumerated().map(|(id, d)| (d.name.as_str(), id)).collect();
    let twins: HashMap<Fun, Fun> = names.iter().filter_map(|(n, id)| Some((Fun::Module(*names.get(n.strip_suffix(dream_ir::RESUMED)?)?), Fun::Module(*id)))).collect();
    let giver = what_gives_back(m).map(|(f, kept)| (Fun::Module(f), kept.into_iter().map(Fun::Module).collect()));
    let mut known: HashMap<Fun, Option<u32>> = HashMap::new();
    for (g, name) in asked {
        let f = Fun::Module(m.home(*names.get(name).ok_or_else(|| format!("the stack of the unknown function `{name}` is asked for"))?));
        let need = need(f, &of, &twins, giver.as_ref(), &mut known).filter(|_| of.contains_key(&f)).map_or(0, |n| n.max(LEAST_KNOWN_NEED));
        data.write(places.globals[g], &need.to_le_bytes());
    }
    Ok(())
}

fn need(root: Fun, of: &HashMap<Fun, &Compiled>, twins: &HashMap<Fun, Fun>, giver: Option<&(Fun, Vec<Fun>)>, known: &mut HashMap<Fun, Option<u32>>) -> Option<u32> {
    let both = |f: Fun| [Some(f), twins.get(&f).copied()].into_iter().flatten().filter_map(|f| of.get(&f));
    let kept = |f: Fun| giver.filter(|g| g.0 == f).into_iter().flat_map(|g| g.1.iter().copied());
    let calls = |f: Fun| -> Vec<Fun> { both(f).flat_map(|c| &c.ops).filter_map(|op| if let Op::Call(g) | Op::ReturnCall(g) = op { Some(*g) } else { None }).chain(kept(f)).collect() };
    let is_open = |f: Fun| giver.is_none_or(|g| g.0 != f) && both(f).any(|c| c.ops.iter().any(|op| matches!(op, Op::CallIndirect(_) | Op::ReturnCallIndirect(_))));
    let mut work = vec![(root, calls(root), 0u32)];
    if let Some(n) = known.get(&root) {
        return *n;
    }
    known.insert(root, None);
    while let Some((f, list, deepest)) = work.last_mut() {
        if let Some(g) = list.pop() {
            match known.get(&g) {
                Some(Some(n)) => *deepest = (*deepest).max(*n),
                Some(None) => *deepest = u32::MAX,
                None => {
                    known.insert(g, None);
                    work.push((g, calls(g), 0));
                }
            }
            continue;
        }
        let own: u32 = both(*f).map(|c| c.frame).sum();
        let n = own.checked_add(*deepest).filter(|n| *n != u32::MAX && !is_open(*f));
        known.insert(*f, n);
        work.pop();
        if let Some((_, _, above)) = work.last_mut() {
            *above = (*above).max(n.unwrap_or(u32::MAX));
        }
    }
    known[&root]
}

fn records(sources: &SourceMap, mut spans: Vec<(Span, TrapCode)>, data: &mut Data, places: &mut Places) {
    spans.sort_unstable_by_key(|s| (s.0.lo, s.0.hi, s.1));
    spans.dedup();
    let index = LineIndex::new(sources);
    let mut cursor = index.cursor();
    let mut files: HashMap<u32, u32> = HashMap::new();
    let mut known: HashMap<Record, u32> = HashMap::new();
    for (span, code) in spans {
        let at = cursor.position(span);
        let r = at.map_or(Record { file: u32::MAX, line: 0, column: 0, code }, |p| Record { file: p.file, line: p.line, column: p.column, code });
        let file = *files.entry(r.file).or_insert_with(|| {
            let path = if r.file == u32::MAX { String::new() } else { sources.path_in_program(sources.numbered(r.file)) };
            if path.is_empty() { 0 } else { data.place(&[&(path.len() as u32).to_le_bytes(), path.as_bytes()].concat(), 4) }
        });
        let place = *known.entry(r).or_insert_with(|| {
            let fits = r.line >> LINE_BITS == 0 && r.column >> COLUMN_BITS == 0 && file >> ADDRESS_BITS == 0;
            let words = if fits { [r.line << COLUMN_BITS | r.column, file | (code as u32) << ADDRESS_BITS] } else { [data.place([r.line, r.column, file, code as u32].map(u32::to_le_bytes).as_flattened(), 4), LONG_RECORD << ADDRESS_BITS] };
            data.place(words.map(u32::to_le_bytes).as_flattened(), 4)
        });
        places.records.insert((span, code), place);
    }
}

fn segments(data: &Data, free: Option<(u32, u32)>, whole: &mut Bytes) {
    let mut list: Vec<(usize, usize)> = vec![];
    let mut k = 0;
    while k < data.bytes.len() {
        if data.bytes[k] == 0 {
            k += 1;
            continue;
        }
        let end = data.bytes[k..].iter().position(|b| *b == 0).map_or(data.bytes.len(), |n| k + n);
        match list.last_mut() {
            Some(last) if k - last.1 <= LONGEST_GAP => last.1 = end,
            _ => list.push((k, end)),
        }
        k = end;
    }
    if list.is_empty() {
        return;
    }
    let of_free = free.map(|(at, bytes)| (at + 4, [bytes, at].map(u32::to_le_bytes)));
    const MOST_SEGMENTS: usize = 50_000;
    if list.len() > MOST_SEGMENTS {
        list = vec![(list[0].0, list[list.len() - 1].1)];
    }
    let mut s = Bytes::default();
    let parts = list.into_iter().map(|(from, to)| (data.base + from as u32, &data.bytes[from..to]));
    let parts: Vec<(u32, &[u8])> = parts.chain(of_free.iter().map(|(at, words)| (*at, words.as_flattened()))).collect();
    s.u32(parts.len() as u32);
    for (at, bytes) in parts {
        s.byte(0);
        s.constant(at as i32);
        s.byte(0x0b);
        s.u32(bytes.len() as u32);
        s.0.extend_from_slice(bytes);
    }
    whole.section(11, &s);
}

fn body(c: &Compiled, places: &Places, trace: bool) -> (Bytes, Vec<Mark>) {
    let mut b = Bytes::default();
    let mut marks: Vec<Mark> = vec![];
    let mut groups: Vec<(u32, Num)> = vec![];
    for n in &c.locals {
        match groups.last_mut() {
            Some(g) if g.1 == *n => g.0 += 1,
            _ => groups.push((1, *n)),
        }
    }
    b.u32(groups.len() as u32);
    for (count, n) in groups {
        b.u32(count);
        b.byte(n as u8);
    }
    let mut open: Vec<Option<Label>> = vec![];
    let depth = |open: &[Option<Label>], l: Label| open.iter().rev().position(|o| *o == Some(l)).expect("a label that is open") as u32;
    let trap = |b: &mut Bytes, span: Span, code: TrapCode, is_whole_arm: bool| {
        if let Some(trapped) = places.trapped {
            b.constant(places.records[&(span, code)] as i32);
            b.byte(0x10);
            b.u32(trapped);
        }
        if !(places.traps_end && is_whole_arm) {
            b.code(unreachable_);
        }
    };
    const EMPTY: u8 = 0x40;
    for (k, op) in c.ops.iter().enumerate() {
        if trace && marks.last().is_none_or(|m| m.span != c.spans[k]) {
            marks.push(Mark { at: b.0.len() as u32, span: c.spans[k] });
        }
        match *op {
            Op::Plain(code) => {
                b.code(code);
                if code == memory_copy {
                    b.0.extend_from_slice(&[0, 0]);
                } else if code == memory_fill {
                    b.byte(0);
                }
            }
            Op::I32(v) => b.constant(v),
            Op::I64(v) => {
                b.byte(0x42);
                b.i64(v);
            }
            Op::F32(v) => {
                b.byte(0x43);
                b.0.extend_from_slice(&v.to_le_bytes());
            }
            Op::F64(v) => {
                b.byte(0x44);
                b.0.extend_from_slice(&v.to_le_bytes());
            }
            Op::V128(k) => {
                b.0.extend_from_slice(&[0xfd, 12]);
                b.0.extend_from_slice(&c.vectors[k as usize]);
            }
            Op::Shuffle(k) => {
                b.0.extend_from_slice(&[0xfd, 13]);
                b.0.extend_from_slice(&c.vectors[k as usize]);
            }
            Op::Get(v) | Op::Set(v) | Op::Tee(v) => {
                b.byte(match op {
                    Op::Get(_) => 0x20,
                    Op::Set(_) => 0x21,
                    _ => 0x22,
                });
                b.u32(v.0);
            }
            Op::Mem(code, offset, align) => {
                b.code(code);
                b.u32(align as u32);
                b.u32(offset);
            }
            Op::MemOfGlobal(code, g, o, align) => {
                b.code(code);
                b.u32(align as u32);
                b.u32((places.globals[g] as i64 + o as i64) as u32);
            }
            Op::MemLane(code, offset, align, lane) => {
                b.code(code);
                b.u32(align as u32);
                b.u32(offset);
                b.byte(lane);
            }
            Op::MemLaneOfGlobal(code, g, o, align, lane) => {
                b.code(code);
                b.u32(align as u32);
                b.u32((places.globals[g] as i64 + o as i64) as u32);
                b.byte(lane);
            }
            Op::Lane(code, lane) => {
                b.code(code);
                b.byte(lane);
            }
            Op::Block(l) => {
                open.push(Some(l));
                b.0.extend_from_slice(&[0x02, EMPTY]);
            }
            Op::Loop(l) => {
                open.push(Some(l));
                b.0.extend_from_slice(&[0x03, EMPTY]);
            }
            Op::If => {
                open.push(None);
                b.0.extend_from_slice(&[0x04, EMPTY]);
            }
            Op::Else => b.byte(0x05),
            Op::End => {
                open.pop();
                b.byte(0x0b);
            }
            Op::Br(l) => {
                b.byte(0x0c);
                b.u32(depth(&open, l));
            }
            Op::BrIf(l) => {
                b.byte(0x0d);
                b.u32(depth(&open, l));
            }
            Op::Table(k) => {
                let list = &c.tables[k as usize];
                b.byte(0x0e);
                b.u32(list.len() as u32 - 1);
                list.iter().for_each(|l| b.u32(depth(&open, *l)));
            }
            Op::TrapIf(code, span) => {
                b.0.extend_from_slice(&[0x04, EMPTY]);
                trap(&mut b, span, code, true);
                b.byte(0x0b);
            }
            Op::Trap(code, span) => trap(&mut b, span, code, false),
            Op::Call(f) => {
                b.byte(0x10);
                b.u32(places.functions[&f]);
            }
            Op::ReturnCall(f) => {
                b.byte(0x12);
                b.u32(places.functions[&f]);
            }
            Op::CallIndirect(s) | Op::ReturnCallIndirect(s) => {
                b.byte(if matches!(op, Op::CallIndirect(_)) { 0x11 } else { 0x13 });
                b.u32(places.sigs[s.0 as usize]);
                b.byte(0);
            }
            Op::Global(g, o) => b.constant((places.globals[g] as i64 + o as i64) as i32),
            Op::Func(f) => b.constant(places.table[&f] as i32),
            Op::ThreadBlock => b.constant(places.thread as i32),
            Op::StackLimit => {
                b.constant(0);
                b.code(i32_load);
                b.0.push(2);
                b.u32(places.thread + STACK_LIMIT_WORD * 4);
            }
            Op::GetStack => b.0.extend_from_slice(&[0x23, 0]),
            Op::SetStack => b.0.extend_from_slice(&[0x24, 0]),
            Op::GetHidden(num, n) | Op::SetHidden(num, n) => {
                b.byte(if matches!(op, Op::GetHidden(..)) { 0x23 } else { 0x24 });
                b.u32(1 + places.hidden.iter().position(|h| *h == (num, n)).unwrap() as u32);
            }
            Op::MemorySize => b.0.extend_from_slice(&[0x3f, 0]),
            Op::MemoryGrow => b.0.extend_from_slice(&[0x40, 0]),
            Op::At(_) => {}
        }
    }
    b.byte(0x0b);
    (b, marks)
}
