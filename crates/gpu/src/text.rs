use crate::alike::{Alike, alike};
use crate::known;
use crate::halves::{self, Quotient};
use crate::legal::Refusal;
use crate::shader::{Access, Home, How, Input, Output, Shader, Stage, no_such};
use crate::rounds::{Round, Up, rounds};
use crate::rows::Rows;
use crate::sure;
use crate::shapes::{At, Shape};
use crate::small;
use crate::tree::{Cond, Jumps, Step};
use crate::meet::read_by_all;
use crate::names;
use crate::near::{Join, Near};
use crate::needs::Unfit;
use crate::own;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Fcc, GlobalId, Inst, InstId, RmwOp, Type, UnOp, Value};
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Tongue {
    Wgsl,
    Metal,
}
use Tongue::*;

impl Tongue {
    pub fn jumps(self) -> Jumps {
        match self {
            Wgsl => Jumps::None,
            Metal => Jumps::Written,
        }
    }
}

const LOOSE: u8 = 0;
const TIGHT: u8 = 9;

struct Writer<'a> {
    gives: String,
    s: &'a Shader<'a>,
    to: Tongue,
    out: String,
    names: Vec<u32>,
    lanes: FxHashMap<Value, (Value, u8, u8)>,
    needs_never: bool,
    helps: Helps,
    takes_halves: bool,
    halves: Vec<Value>,
    puts_bytes: bool,
    hides_numbers: bool,
    depth: usize,
    rounds: FxHashMap<Block, Round>,
    counted: Vec<Value>,
    unsaid: Vec<Value>,
    alike: Alike,
    is_anew: bool,
    is_apart: bool,
    needs_group: bool,
    asks_near: bool,
    needs_rank: bool,
    needs_alike: Vec<i64>,
    needs_whole: bool,
    fits: sure::Whole,
    past_the_words: Vec<Value>,
    numbers: own::Numbers,
    taken: Vec<bool>,
    read_by_all: FxHashSet<InstId>,
    in_loops: FxHashSet<Value>,
    rows: Rows,
}

pub const NEAR: u32 = 16;
const GREATEST: &str = "0x1.fffffep+127f";
pub const SMOOTH: u32 = 17;
pub const SHADED: u32 = 22;
const METAL_NEAR: &str = "sampler(filter::nearest, address::clamp_to_edge)";
const MOST_FORGOTTEN: u32 = 32;
const MOST_OF_A_ROW: u32 = 1 << 15;
fn alike_by(to: Tongue, bits: i64) -> String {
    let (four, all) = match to {
        Wgsl => ("vec4<u32>", "subgroupBallot(true)"),
        Metal => ("uint", "uint(ulong(simd_vote::vote_t(simd_ballot(true))))"),
    };
    let mut o = match to {
        Wgsl => format!("fn alike{bits}(digit: u32) -> {four} {{\n  var all = {all};\n"),
        Metal => format!("static uint4 alike{bits}(uint digit) {{\n  {four} all = {all};\n"),
    };
    for k in 0..bits {
        o.push_str(&match to {
            Wgsl => format!("  all &= subgroupBallot((digit & {0}u) != 0u) ^ vec4<u32>(((digit >> {k}u) & 1u) - 1u);\n", 1u64 << k),
            Metal => format!("  all &= uint(ulong(simd_vote::vote_t(simd_ballot((digit & {0}u) != 0u)))) ^ (((digit >> {k}u) & 1u) - 1u);\n", 1u64 << k),
        });
    }
    o.push_str(if to == Wgsl { "  return all;\n}\n" } else { "  return uint4(all, 0u, 0u, 0u);\n}\n" });
    o
}

const RUNS_OF_A_ROW: u32 = 1 << 17;

pub fn groups_of_a_row(each: u32) -> u32 {
    RUNS_OF_A_ROW.div_ceil(each.max(1)).min(MOST_OF_A_ROW)
}

pub fn repeats(op: &Inst) -> bool {
    matches!(op, Inst::Bin(BinOp::FMin | BinOp::FMax | BinOp::Rotl | BinOp::Rotr | BinOp::SRem, ..) | Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..) | Inst::CmpXchg(..))
}

#[derive(Clone, Copy, Default)]
pub struct Helps {
    product: bool,
    odd: bool,
    quotients: bool,
    turns: [bool; 3],
    near: bool,
    even: bool,
    shaded: bool,
    bad: bool,
    word: bool,
}

const TURNS: [&str; 3] = ["sin", "cos", "tan"];

impl Helps {
    pub fn join(&mut self, o: Helps) {
        let Helps { product, odd, quotients, turns, near, even, shaded, bad, word } = o;
        let own = [&mut self.product, &mut self.odd, &mut self.quotients, &mut self.near, &mut self.even, &mut self.shaded, &mut self.bad, &mut self.word];
        for (own, other) in own.into_iter().zip([product, odd, quotients, near, even, shaded, bad, word]) {
            *own |= other;
        }
        for (own, other) in self.turns.iter_mut().zip(turns) {
            *own |= other;
        }
    }
}

fn writer<'a>(s: &'a Shader<'a>, to: Tongue) -> Writer<'a> {
    let mut names = vec![u32::MAX; s.f.values.len()];
    let mut next = 0;
    for v in s.f.values.ids() {
        if !matches!(s.how[v], How::Unused | How::Inline) {
            names[v.0 as usize] = next;
            next += 1;
        }
    }
    let lanes = if to == Metal { carried_together(s) } else { Default::default() };
    let rounds = if to == Wgsl { rounds(s) } else { Default::default() };
    let in_loops = named_in_loops(s);
    let counts = |v: Value| rounds.values().any(|r| r.index == v);
    let may_share = |v: Value| !counts(v) && !lanes.contains_key(&v) && (matches!(s.how[v], How::Param | How::Kept) || in_loops.contains(&v));
    names::shared(s, &may_share).into_iter().for_each(|(v, home)| names[v.0 as usize] = names[home.0 as usize]);
    Writer { s, to, out: String::new(), gives: String::new(), names, lanes, helps: Helps::default(), needs_never: false, takes_halves: halves::are_taken(s), halves: if to == Metal { small::quotients_of_halves(s.f) } else { vec![] }, puts_bytes: to == Metal && s.f.blocks.iter().flat_map(|b| &b.insts).any(|i| s.puts(&s.f.insts[*i].op).is_some()), hides_numbers: false, depth: 1, rounds, counted: vec![], unsaid: vec![], alike: alike(s), is_anew: false, is_apart: false, needs_group: false, asks_near: s.asks_near(), needs_rank: false, needs_alike: vec![], needs_whole: false, fits: if to == Wgsl { sure::whole(s.m, s.f, Unfit::IsAWord) } else { Default::default() }, numbers: Default::default(), taken: vec![], past_the_words: if to == Metal { known::past_the_words(s) } else { vec![] }, read_by_all: if to == Wgsl { read_by_all(s.m, s.f, &s.face.inputs) } else { Default::default() }, in_loops, rows: if to == Metal && s.is_exact { Rows::find(s) } else { Default::default() } }
}

pub fn print(s: &Shader, to: Tongue, name: &str, own: (String, Helps, own::Numbers)) -> Result<String, Refusal> {
    let mut w = writer(s, to);
    w.numbers = own.2;
    w.helps.bad = to == Wgsl && own.1.bad;
    w.body()?;
    let body = std::mem::take(&mut w.out);
    w.sees_pictures();
    w.helps.join(own.1);
    w.head(name, &own.0, &body);
    w.out.push_str(&body);
    w.out.push_str("}\n");
    Ok(w.out)
}

fn reads(body: &str, name: &str) -> bool {
    let is_more = |c: char| c.is_ascii_alphanumeric() || c == '_';
    body.match_indices(name).any(|(at, _)| !body[..at].ends_with(is_more) && !body[at + name.len()..].starts_with(is_more))
}

pub fn print_own(s: &Shader, to: Tongue, own: &str, numbers: &own::Numbers) -> Result<(String, Helps, bool), Refusal> {
    let name = format!("f{}", own::number_of(own));
    let mut w = writer(s, to);
    w.numbers = numbers.clone();
    w.taken = own::only_numbers(s.f);
    w.gives = format!("{name}_gives");
    w.body()?;
    if w.needs_group || s.homes.iter().any(|h| !matches!(h.0, Home::Given | Home::Buffer(_) | Home::Slot(_) | Home::Global(_))) {
        return Err(Refusal { message: "is no function of its own".into(), span: dream_base::Span::NONE });
    }
    w.sees_pictures();
    let bound = if to == Metal { taken_with(own, &|place| w.element_name(place)) } else { vec![] };
    let bound = bound.into_iter().map(|(ty, name)| format!("{ty} {name}"));
    let taken = s.f.sig.params.iter().filter(|p| !p.ty.is_ptr()).enumerate().map(|(k, p)| {
        let ty = w.ty(if w.taken[k] { Type::F32 } else { p.ty });
        if to == Wgsl { format!("a{k}: {ty}") } else { format!("{ty} a{k}") }
    });
    let asks_never = w.needs_never || !w.alike.told_apart.is_empty();
    let never = asks_never.then(|| if to == Wgsl { "never: bool" } else { "bool never" }.to_string());
    let taken: Vec<String> = bound.chain(taken).chain(never).collect();
    let rets = &s.f.sig.rets;
    let parts = given(rets, |k, ty, n| (letters_of(k), if n == 1 { w.ty(ty).to_string() } else { vector(to, ty, n) }));
    let taken = taken.join(", ");
    let (mut out, given) = match (&parts[..], to) {
        ([one], _) => (String::new(), one.1.clone()),
        (_, Wgsl) => (format!("struct {} {{ {} }}\n", w.gives, parts.iter().map(|(name, ty)| format!("{name}: {ty}")).collect::<Vec<_>>().join(", ")), w.gives.clone()),
        (_, Metal) => (format!("struct {} {{ {} }};\n", w.gives, parts.iter().map(|(name, ty)| format!("{ty} {name};")).collect::<Vec<_>>().join(" ")), w.gives.clone()),
    };
    w.tables(&mut out);
    out += &if to == Wgsl { format!("fn {name}({taken}) -> {given} {{\n") } else { format!("static {given} {name}({taken}) {{\n") };
    if to == Metal && w.helps.bad {
        out.push_str("  bool bad = false;\n");
    }
    w.own_rooms(&mut out);
    w.rooms(&mut out);
    out.push_str(&w.out);
    out.push_str("}\n");
    Ok((out, w.helps, asks_never))
}

fn carried_together(s: &Shader) -> FxHashMap<Value, (Value, u8, u8)> {
    let f = s.f;
    let mut lanes = FxHashMap::default();
    for l in Loops::compute(f, &Cfg::compute(f)).loops.iter() {
        let floats: Vec<Value> = f.blocks[l.header].params.iter().copied().filter(|v| f.ty(*v) == Type::F32 && matches!(s.how[*v], How::Param)).collect();
        for all in floats.chunks(4).filter(|all| all.len() > 1) {
            lanes.extend(all.iter().enumerate().map(|(k, v)| (*v, (all[0], k as u8, all.len() as u8))));
        }
    }
    lanes
}

fn named_in_loops(s: &Shader) -> FxHashSet<Value> {
    fn go(s: &Shader, steps: &[Step], is_inside: bool, all: &mut FxHashSet<Value>) {
        for step in steps {
            match step {
                Step::Run(b) if is_inside => all.extend(s.f.blocks[*b].insts.iter().flat_map(|i| s.f.insts[*i].results()).filter(|v| s.how[*v] == How::Let)),
                Step::If(_, yes, no) => {
                    go(s, yes, is_inside, all);
                    go(s, no, is_inside, all);
                }
                Step::Loop(inner) => go(s, inner, true, all),
                Step::Next(inner) => go(s, inner, is_inside, all),
                _ => {}
            }
        }
    }
    let mut all = FxHashSet::default();
    go(s, &s.tree.steps, false, &mut all);
    all
}

fn has_a_way_out(steps: &[Step]) -> bool {
    steps.iter().any(|step| match step {
        Step::Leave => true,
        Step::If(_, yes, no) => has_a_way_out(yes) || has_a_way_out(no),
        _ => false,
    })
}

fn is_left(steps: &[Step], by_leaving: bool) -> bool {
    steps.iter().any(|step| match step {
        Step::Leave => by_leaving,
        Step::Return(_) | Step::Never => true,
        Step::If(_, yes, no) => is_left(yes, by_leaving) || is_left(no, by_leaving),
        Step::Loop(inner) => is_left(inner, false),
        _ => false,
    })
}

fn given<T>(rets: &[Type], mut each: impl FnMut(usize, Type, u8) -> T) -> Vec<T> {
    let (mut out, mut k) = (vec![], 0);
    while k < rets.len() {
        let most = if rets[k] == Type::B1 { 1 } else { 4 };
        let n = rets[k..].iter().take(most).take_while(|ty| **ty == rets[k]).count();
        out.push(each(k, rets[k], n as u8));
        k += n;
    }
    out
}

fn taken_with(name: &str, element: &dyn Fn(u32) -> String) -> Vec<(String, String)> {
    let mut all = vec![];
    for b in own::bound_to(name) {
        let one = match b {
            own::Bound::Picture(place) => ("texture2d<float>".into(), format!("p{place}")),
            own::Bound::Shadow(place) => ("depth2d<float>".into(), format!("p{place}")),
            own::Bound::Numbers(place) => ("texture2d<uint>".into(), format!("p{place}")),
            own::Bound::Buffer(place) => (format!("const device {}*", element(place)), format!("b{place}")),
            own::Bound::Given(_) => ("constant uint4*".into(), "g".into()),
        };
        if !all.contains(&one) {
            all.push(one);
        }
    }
    all
}

fn letters_of(k: usize) -> String {
    format!("p{k}")
}

fn places_in(rets: &[Type]) -> Vec<String> {
    let parts = given(rets, |k, _, n| (k, n));
    let is_one = parts.len() == 1;
    let of = |(k, n): (usize, u8)| {
        (0..n as usize).map(move |x| match (is_one, n) {
            (true, _) => letters(x).to_string(),
            (_, 1) => letters_of(k),
            _ => format!("{}.{}", letters_of(k), letters(x)),
        })
    };
    parts.into_iter().flat_map(of).collect()
}

fn letters(k: usize) -> char {
    ['x', 'y', 'z', 'w'][k]
}

fn vector(to: Tongue, ty: Type, n: u8) -> String {
    let (short, long) = match (to, ty) {
        (Wgsl, Type::F32) => ("f32", "vec"),
        (Wgsl, _) => ("u32", "vec"),
        (Metal, Type::F32) => ("float", ""),
        (Metal, _) => ("uint", ""),
    };
    match (to, n) {
        (_, 1) => short.into(),
        (Wgsl, _) => format!("{long}{n}<{short}>"),
        (Metal, _) => format!("{short}{n}"),
    }
}

impl Writer<'_> {
    fn ty(&self, ty: Type) -> &'static str {
        match (self.to, ty) {
            (_, Type::B1) => "bool",
            (Wgsl, Type::F32) => "f32",
            (Wgsl, _) => "u32",
            (Metal, Type::F32) => "float",
            (Metal, _) => "uint",
        }
    }
    fn element_name(&self, place: u32) -> String {
        match self.s.shape(Home::Buffer(place)) {
            None => self.ty(Type::I32).to_string(),
            Some(shape) if shape.is_one() => self.lanes_of(place, shape, 0),
            Some(_) => format!("E{place}"),
        }
    }
    fn home(&self, h: Home) -> String {
        match h {
            Home::Buffer(p) if self.is_anew && self.to == Metal => format!("((device volatile {}*)b{p})", self.element_name(p)),
            Home::Buffer(p) => format!("b{p}"),
            Home::Shared(p) => format!("w{p}"),
            Home::Given => "g".into(),
            Home::Slot(s) if self.is_anew && self.to == Metal => format!("((thread volatile {}*)s{})", self.ty(self.s.shape(h).map_or(Type::I32, |x| x.parts[0].ty)), s.0),
            Home::Slot(s) => format!("s{}", s.0),
            Home::Global(g) => self.table(g),
        }
    }

    fn table(&self, g: GlobalId) -> String {
        match self.gives.strip_suffix("_gives") {
            Some(own) => format!("{own}_t{}", g.0),
            None => format!("t{}", g.0),
        }
    }

    fn tables(&mut self, o: &mut String) {
        let s = self.s;
        for (h, shape) in &s.homes {
            let ty = &shape.parts[0].ty;
            if let Home::Global(g) = h {
                let words = s.table(*g);
                let texts: Vec<String> = words.iter().map(|w| if *ty == Type::F32 { self.number(*w, true) } else { format!("{w}u") }).collect();
                let (t, n, name) = (self.ty(*ty), words.len(), self.table(*g));
                _ = match self.to {
                    Wgsl => writeln!(o, "const {name} = array<{t}, {n}>({});", texts.join(", ")),
                    Metal => writeln!(o, "constant {t} {name}[{n}] = {{{}}};", texts.join(", ")),
                };
            }
        }
    }

    fn own_rooms(&self, o: &mut String) {
        let s = self.s;
        for (h, shape) in &s.homes {
            let ty = &shape.parts[0].ty;
            if let Home::Slot(slot) = h {
                let (t, n) = (self.ty(*ty), s.slot_words(*slot));
                _ = match self.to {
                    Wgsl => writeln!(o, "  var s{}: array<{t}, {n}>;", slot.0),
                    Metal => writeln!(o, "  {t} s{}[{n}];", slot.0),
                };
            }
        }
    }

    fn lanes_of(&self, place: u32, shape: &Shape, part: usize) -> String {
        let p = shape.parts[part];
        let own = vector(self.to, p.ty, p.lanes);
        let is_even = || p.lanes == 4 && p.at % 4 == 0 && shape.stride % 4 == 0 && !self.is_written_partly(Home::Buffer(place), part);
        if self.to == Metal && p.lanes > 1 && !is_even() { format!("packed_{own}") } else { own }
    }
    fn is_written_partly(&self, home: Home, part: usize) -> bool {
        let s = self.s;
        let is_part = |at: &At| at.home == home && s.shape(home).is_some_and(|x| x.reached(at).part == part);
        s.f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(s.f.insts[*i].op, Inst::Store(_, p, ..) if s.at[p].as_ref().is_some_and(is_part)) && s.whole_at(*i).is_none())
    }
    fn element(&self, place: u32, shape: &Shape) -> String {
        let mut out = format!("struct E{place} {{\n");
        let member = |name: String, ty: String, n: u32| match (self.to, n) {
            (Wgsl, 1) => format!("  {name}: {ty},\n"),
            (Wgsl, n) => format!("  {name}: array<{ty}, {n}>,\n"),
            (Metal, 1) => format!("  {ty} {name};\n"),
            (Metal, n) => format!("  {ty} {name}[{n}];\n"),
        };
        let mut at = 0;
        let room = |out: &mut String, at: u32, to: u32| {
            if at < to {
                out.push_str(&member(format!("r{at}"), self.ty(Type::I32).to_string(), to - at));
            }
        };
        for (k, p) in shape.parts.iter().enumerate() {
            room(&mut out, at, p.at);
            out.push_str(&member(format!("m{}", p.at), self.lanes_of(place, shape, k), 1));
            at = p.at + p.lanes as u32;
        }
        room(&mut out, at, shape.stride);
        out.push_str(if self.to == Wgsl { "}\n" } else { "};\n" });
        out
    }

    fn head(&mut self, name: &str, own: &str, body: &str) {
        let s = self.s;
        let mut out = String::new();
        let o = &mut out;
        let given = s.face.given.div_ceil(16);
        let uses_given = given > 0;
        let to = self.to;
        let part = |ty: Type, n: u8| vector(to, ty, n);
        let has = |i: Input| s.takes(i);
        let is_told = self.needs_never || !self.alike.told_apart.is_empty();
        let by_group = self.asks_by_group();
        self.needs_group |= is_told && by_group;
        let is_told = is_told && !by_group;
        let pixel = is_told || (0..4).any(|k| has(Input::Pixel(k)));
        if to == Metal {
            o.push_str("#include <metal_stdlib>\nusing namespace metal;\n");
            if self.helps.quotients {
                o.push_str(halves::QUOTIENTS);
            }
        }
        self.tables(o);
        if self.helps.bad && to == Wgsl {
            o.push_str("var<private> bad: bool;\n");
        }
        if to == Wgsl && s.f.insts.ids().any(|i| matches!(s.called(&s.f.insts[i].op), Some("dfdx" | "dfdy"))) {
            o.insert_str(0, "diagnostic(off, derivative_uniformity);\n");
        }
        if self.asks_near && to == Wgsl {
            o.insert_str(0, "enable subgroups;\n");
            o.push_str("var<workgroup> nears: atomic<u32>;\n");
        }
        if self.needs_rank {
            o.push_str(match to {
                Wgsl => "fn rank(votes: vec4<u32>, lane: u32) -> u32 {\n  let own = (vec4<u32>(lane) >> vec4<u32>(5u)) == vec4<u32>(0u, 1u, 2u, 3u);\n  let past = vec4<u32>(lane >> 5u) > vec4<u32>(0u, 1u, 2u, 3u);\n  let part = select(vec4<u32>(0u), vec4<u32>((1u << (lane & 31u)) - 1u), own);\n  let all = countOneBits(votes & select(part, vec4<u32>(4294967295u), past));\n  return all.x + all.y + all.z + all.w;\n}\n",
                Metal => "static uint rank(uint4 votes, uint lane) {\n  return popcount(votes.x & ((1u << lane) - 1u));\n}\n",
            });
        }
        for bits in &self.needs_alike {
            o.push_str(&alike_by(to, *bits));
        }
        if self.needs_whole {
            o.push_str("var<workgroup> same: u32;\nfn everywhere(own: u32, puts: bool) -> u32 {\n  if (puts) {\n    same = own;\n  }\n  return workgroupUniformLoad(&same);\n}\n");
        }
        if self.helps.word {
            o.push_str("fn word(x: f32) -> u32 {\n  let near = select(u32(i32(x)), 2147483647u, x >= 2147483648.0f);\n  return select(near, 0u, (bitcast<u32>(x) & 2147483647u) > 2139095040u);\n}\n");
        }
        if self.helps.odd && to == Wgsl {
            o.push_str("var<private> odd: u32 = 2139095040u;\n");
        }
        if self.helps.product && to == Wgsl {
            o.push_str("fn high(a: u32, b: u32) -> u32 {\n  let p = (a & 65535u) * (b & 65535u);\n  let q = (a >> 16u) * (b & 65535u) + (p >> 16u);\n  let r = (a & 65535u) * (b >> 16u) + (q & 65535u);\n  return (a >> 16u) * (b >> 16u) + (q >> 16u) + (r >> 16u);\n}\n");
            o.push_str("fn signed_high(a: u32, b: u32) -> u32 {\n  return high(a, b) - select(0u, b, (a >> 31u) != 0u) - select(0u, a, (b >> 31u) != 0u);\n}\n");
        }
        for (turn, _) in TURNS.iter().zip(self.helps.turns).filter(|(_, is_used)| *is_used) {
            _ = writeln!(o, "static inline float {turn}_of(float x) {{ return abs(x) < INFINITY ? {turn}(x) : NAN; }}");
        }
        for (h, shape) in &s.homes {
            if let Home::Buffer(place) = h
                && !shape.is_one()
            {
                o.push_str(&self.element(*place, shape));
            }
        }
        o.push_str(own);
        if to == Wgsl {
            o.push_str(&self.samplers());
        }
        let mut entry: Vec<String> = vec![];
        let mut shared = vec![];
        let group = s.face.group;
        for i in &s.face.inputs {
            match i {
                Input::Buffer { place, access, .. } => {
                    let ty = self.element_name(*place);
                    if to == Wgsl {
                        let (mode, ty) = match access {
                            Access::Reads => ("read", ty),
                            Access::Writes => ("read_write", ty),
                            Access::Shares => ("read_write", "atomic<u32>".into()),
                        };
                        _ = writeln!(o, "@group({group}) @binding({place}) var<storage, {mode}> b{place}: array<{ty}>;");
                    } else if reads(body, &format!("b{place}")) {
                        entry.push(match access {
                            Access::Reads => format!("const device {ty}* b{place} [[buffer({place})]]"),
                            Access::Writes => format!("device {ty}* b{place} [[buffer({place})]]"),
                            Access::Shares => format!("device atomic_uint* b{place} [[buffer({place})]]"),
                        });
                    }
                }
                Input::Shared { place, access, .. } => {
                    let Some(shape) = s.shape(Home::Shared(*place)) else { continue };
                    let lanes = shape.parts[0].lanes;
                    let (n, plain) = (s.shared_words(*place).div_ceil(lanes as u32), if lanes > 1 { vector(to, shape.parts[0].ty, lanes) } else { self.ty(shape.parts[0].ty).into() });
                    if to == Wgsl {
                        _ = writeln!(o, "var<workgroup> w{place}: array<{}, {n}>;", if *access == Access::Shares { "atomic<u32>" } else { &plain });
                    } else {
                        shared.push(format!("  threadgroup {} w{place}[{n}];\n", if *access == Access::Shares { "atomic_uint" } else { &plain }));
                    }
                }
                Input::Picture { place } | Input::Shadow { place } | Input::Numbers { place } | Input::Canvas { place } => {
                    let (wgsl, metal) = match i {
                        Input::Shadow { .. } => ("texture_depth_2d", "depth2d<float>"),
                        Input::Numbers { .. } => ("texture_2d<u32>", "texture2d<uint>"),
                        Input::Canvas { .. } => ("texture_storage_2d<rgba8unorm, write>", "texture2d<float, access::write>"),
                        _ => ("texture_2d<f32>", "texture2d<float>"),
                    };
                    if to == Wgsl {
                        _ = writeln!(o, "@group({group}) @binding({place}) var p{place}: {wgsl};");
                    } else {
                        entry.push(format!("{metal} p{place} [[texture({place})]]"));
                    }
                }
                _ => {}
            }
        }
        if let Some(place) = s.face.trouble {
            if to == Wgsl {
                _ = writeln!(o, "@group({group}) @binding({place}) var<storage, read_write> trouble: atomic<u32>;");
            } else {
                entry.push(format!("device atomic_uint* trouble [[buffer({place})]]"));
            }
        }
        if uses_given {
            let place = s.face.given_at;
            if to == Wgsl {
                _ = writeln!(o, "@group({group}) @binding({place}) var<uniform> g: array<vec4<u32>, {given}>;");
            } else {
                entry.push(format!("constant uint4* g [[buffer({place})]]"));
            }
        }
        let name_of = if to == Wgsl && name == "main" { "main".to_string() } else { name.to_string() };
        let seen = |list: &[crate::shader::Seat], o: &mut String, at: &dyn Fn(u32, bool) -> String| {
            for l in list {
                _ = writeln!(o, "  {}", at(l.location, l.ty == Type::I32).replace("NAME", &format!("l{}", l.location)).replace("TYPE", &part(l.ty, l.parts)));
            }
        };
        let place_wgsl = |l: u32, flat: bool| format!("@location({l}) {}NAME: TYPE,", if flat { "@interpolate(flat) " } else { "" });
        let place_metal = |l: u32, flat: bool| format!("TYPE NAME [[user(l{l}){}]];", if flat { ", flat" } else { "" });
        let place: &dyn Fn(u32, bool) -> String = if to == Wgsl { &place_wgsl } else { &place_metal };
        match s.face.stage {
            Stage::Kernel(_) | Stage::Own => {}
            Stage::Vertex => {
                o.push_str(if to == Wgsl { "struct Out {\n  @builtin(position) at: vec4<f32>,\n" } else { "struct Out {\n  float4 at [[position]];\n" });
                seen(&s.seen_out, o, place);
                o.push_str(if to == Wgsl { "}\n" } else { "};\n" });
            }
            Stage::Fragment => {
                if pixel || !s.seen_in.is_empty() {
                    o.push_str("struct In {\n");
                    if pixel {
                        o.push_str(if to == Wgsl { "  @builtin(position) at: vec4<f32>,\n" } else { "  float4 at [[position]];\n" });
                    }
                    seen(&s.seen_in, o, place);
                    o.push_str(if to == Wgsl { "}\n" } else { "};\n" });
                    entry.insert(0, if to == Wgsl { "seen: In".into() } else { "In seen [[stage_in]]".into() });
                }
                if self.gives_several() {
                    o.push_str("struct Drawn {\n");
                    for l in &s.targets {
                        let (place, ty) = (l.location, vector(to, l.ty, 4));
                        _ = if to == Wgsl { writeln!(o, "  @location({place}) c{place}: {ty},") } else { writeln!(o, "  {ty} c{place} [[color({place})]];") };
                    }
                    if s.sets_depth() {
                        o.push_str(if to == Wgsl { "  @builtin(frag_depth) depth: f32,\n" } else { "  float depth [[depth(any)]];\n" });
                    }
                    o.push_str(if to == Wgsl { "}\n" } else { "};\n" });
                }
            }
        }
        let builtin = |i: Input, wgsl: &str, metal: &str, entry: &mut Vec<String>| {
            if has(i) || is_told && i == Input::Vertex && s.face.stage == Stage::Vertex {
                entry.push(if to == Wgsl { wgsl.into() } else { metal.into() });
            }
        };
        builtin(Input::Vertex, "@builtin(vertex_index) vertex: u32", "uint vertex_ [[vertex_id]]", &mut entry);
        builtin(Input::Instance, "@builtin(instance_index) instance: u32", "uint instance [[instance_id]]", &mut entry);
        builtin(Input::Front, "@builtin(front_facing) front: bool", "bool front [[front_facing]]", &mut entry);
        let by_spot = s.face.inputs.contains(&Input::Column);
        if by_spot {
            entry.push(if to == Wgsl { "@builtin(global_invocation_id) id: vec3<u32>".into() } else { "uint2 id [[thread_position_in_grid]]".into() });
        } else if has(Input::Index) || is_told && matches!(s.face.stage, Stage::Kernel(_)) {
            entry.push(if to == Wgsl { "@builtin(global_invocation_id) id: vec3<u32>".into() } else { "uint index [[thread_position_in_grid]]".into() });
        }
        if has(Input::Group) || self.needs_group {
            entry.push(if to == Wgsl { "@builtin(workgroup_id) group_id: vec3<u32>".into() } else { "uint group [[threadgroup_position_in_grid]]".into() });
        }
        if self.asks_near {
            let all: &[&str] = match to {
                Wgsl => &["@builtin(subgroup_invocation_id) near_lane: u32"],
                Metal => &["uint near_lane [[thread_index_in_simdgroup]]", "uint near_index [[simdgroup_index_in_threadgroup]]", "uint near_groups [[simdgroups_per_threadgroup]]"],
            };
            entry.extend(all.iter().map(|x| x.to_string()));
        } else {
            builtin(Input::Lane, "@builtin(local_invocation_index) lane: u32", "uint lane [[thread_index_in_threadgroup]]", &mut entry);
        }
        let entry = entry.join(", ");
        match (to, s.face.stage) {
            (Wgsl, Stage::Kernel(n)) => {
                o.push_str("override whole: bool = false;\n");
                _ = writeln!(o, "@compute @workgroup_size({n}{})\nfn {name_of}({entry}) {{", if s.face.down > 1 { format!(", {}", s.face.down) } else { String::new() });
                if !by_spot && (has(Input::Index) || is_told) {
                    _ = writeln!(o, "  let index = id.x + id.y * {}u;", n * groups_of_a_row(n));
                }
            }
            (Metal, Stage::Kernel(n)) => {
                if has(Input::Lane) || has(Input::Group) || self.asks_near || self.needs_group || !shared.is_empty() {
                    _ = writeln!(o, "[[max_total_threads_per_threadgroup({n})]]");
                }
                _ = writeln!(o, "kernel void {name_of}({entry}) {{");
            }
            (_, Stage::Own) => {}
            (Wgsl, Stage::Vertex) => _ = writeln!(o, "@vertex\nfn {name_of}({entry}) -> Out {{"),
            (Metal, Stage::Vertex) => _ = writeln!(o, "vertex Out {name_of}({entry}) {{"),
            (Wgsl, Stage::Fragment) => _ = writeln!(o, "@fragment\nfn {name_of}({entry}) -> {} {{", if self.gives_several() { "Drawn" } else { "@location(0) vec4<f32>" }),
            (Metal, Stage::Fragment) => {
                let first = if s.face.trouble.is_some() { "[[early_fragment_tests]] " } else { "" };
                _ = writeln!(o, "{first}fragment {} {name_of}({entry}) {{", if self.gives_several() { "Drawn" } else { "half4" });
            }
        }
        if let (Wgsl, Stage::Kernel(n)) = (to, s.face.stage) && (has(Input::Group) || self.needs_group) {
            _ = writeln!(o, "  let group = group_id.x + group_id.y * {}u;", groups_of_a_row(n));
        }
        if self.asks_near {
            o.push_str(match to {
                Wgsl => "  let near_many = subgroupAdd(1u);\n  var near_place = 0u;\n  if subgroupElect() {\n    near_place = atomicAdd(&nears, near_many + 65536u);\n  }\n  near_place = subgroupBroadcastFirst(near_place);\n  let near_first = near_place & 65535u;\n  let near_index = near_place >> 16u;\n  let lane = near_first + near_lane;\n",
                Metal => "  const uint near_many = 32u;\n  const uint near_first = near_index * near_many;\n  const uint lane = near_first + near_lane;\n",
            });
        }
        if to == Wgsl && s.asks_how_many_near() {
            o.push_str("  workgroupBarrier();\n  let near_groups = atomicLoad(&nears) >> 16u;\n");
        }
        shared.iter().for_each(|x| o.push_str(x));
        self.own_rooms(o);
        self.rooms(o);
        self.out = out;
    }

    fn rooms(&self, o: &mut String) {
        let (s, to) = (self.s, self.to);
        let mut told = FxHashSet::default();
        for v in s.f.values.ids().filter(|v| (matches!(s.how[*v], How::Kept | How::Param) || self.in_loops.contains(v)) && !self.counted.contains(v)) {
            let k = self.names[v.0 as usize];
            if !told.insert(k) {
                continue;
            }
            let t = match self.lanes.get(&v) {
                Some((_, 1.., _)) => continue,
                Some((.., n)) => vector(to, Type::F32, *n),
                None => self.ty(s.f.ty(v)).to_string(),
            };
            _ = match to {
                Wgsl => writeln!(o, "  var v{k}: {t};"),
                Metal => writeln!(o, "  {t} v{k};"),
            };
        }
        for k in 0..s.tree.ways {
            _ = match to {
                Wgsl => writeln!(o, "  var way{k}: u32;"),
                Metal => writeln!(o, "  uint way{k};"),
            };
        }
    }

    fn number(&mut self, bits: u32, constant: bool) -> String {
        let x = f32::from_bits(bits);
        let is_lost = self.to == Wgsl && bits == 1 << 31;
        if self.to == Wgsl && x.abs() == f32::MAX {
            return format!("{}{GREATEST}", if x < 0.0 { "-" } else { "" });
        }
        if x.is_finite() && (constant || !self.hides_numbers && !is_lost) {
            let text = if x == 0.0 || (1e-4..1e9).contains(&x.abs()) { format!("{x:?}") } else { format!("{x:e}") };
            return match self.to {
                Wgsl if text.contains(['.', 'e']) => format!("{text}f"),
                Wgsl => format!("{text}.0f"),
                Metal if text.contains(['.', 'e']) => format!("{text}f"),
                Metal => format!("{text}.0f"),
            };
        }
        match self.to {
            Metal => format!("as_type<float>({bits}u)"),
            Wgsl if constant => unreachable!("a table of numbers holds {bits:x}"),
            Wgsl => {
                self.helps.odd = true;
                format!("bitcast<f32>(odd ^ {}u)", bits ^ 0x7f80_0000)
            }
        }
    }

    fn line(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push_str("  ");
        }
        self.out.push_str(text);
        self.out.push('\n');
    }

    fn body(&mut self) -> Result<(), Refusal> {
        let s = self.s;
        self.steps(&s.tree.steps)
    }
    fn steps(&mut self, steps: &[Step]) -> Result<(), Refusal> {
        for (at, step) in steps.iter().enumerate() {
            match step {
                Step::Loop(inner) if let Some(r) = self.round(steps, at) => {
                    let Some(Step::Give(pre)) = steps[..at].last() else { unreachable!() };
                    let first = self.s.moves(*pre).iter().find(|m| m.0 == r.index).unwrap().1;
                    let (i, first) = (self.names[r.index.0 as usize], self.value(first, LOOSE)?);
                    let up = if r.up == Up::One { "+" } else { "<<" };
                    self.line(&format!("for (var v{i} = {first}; v{i} < {}u; v{i} = v{i} {up} 1u) {{", r.until));
                    let left = if r.is_whole { self.asked_first(inner, &r).map_or(0, |k| k + 1) } else { 0 };
                    if left > 0 && r.first.is_some_and(|c| self.alike.told_apart.contains(&c)) {
                        let never = self.never();
                        self.line(&format!("  if {never} {{ break; }}"));
                    }
                    match self.asked_last(inner, &r) {
                        Some((k, unsaid)) if k >= left => {
                            self.unsaid.extend(unsaid.into_iter().flatten());
                            self.inner(&inner[left..k])?;
                            self.inner(&inner[k + 1..])?;
                        }
                        _ => self.inner(&inner[left..])?,
                    }
                    self.line("}");
                    if !has_a_way_out(inner) && !matches!(self.s.face.stage, Stage::Kernel(_)) {
                        self.back(None, false)?;
                    }
                }
                Step::Run(b) => {
                    for &i in &self.s.f.blocks[*b].insts {
                        self.inst(i)?;
                    }
                }
                Step::Give(b) => {
                    if let Some(r) = self.round(steps, at + 1) {
                        self.counted.push(r.index);
                    }
                    self.give(*b)?;
                }
                Step::Go(way, k) => self.line(&format!("way{way} = {k}u;")),
                Step::Leave => self.line("break;"),
                Step::Again => self.line("continue;"),
                Step::Next(_) => unreachable!("text writes what comes before the next round where it is"),
                Step::Never => self.back(None, true)?,
                Step::Return(b) => self.back(Some(*b), true)?,
                Step::Loop(inner) => {
                    let is_apart = self.to == Metal && !self.is_apart && self.meets(inner);
                    if is_apart {
                        self.is_apart = true;
                        self.needs_group = true;
                        self.line("if (group != 4294967295u) {");
                        self.depth += 1;
                    }
                    self.line(if self.to == Wgsl { "loop {" } else { "while (true) {" });
                    let is_endless = self.to == Wgsl && !is_left(inner, true);
                    if is_endless {
                        self.needs_never = true;
                        let never = self.never();
                        self.line(&format!("  if {never} {{ break; }}"));
                    }
                    self.inner(inner)?;
                    self.line("}");
                    if is_endless {
                        self.back(None, true)?;
                    }
                    if is_apart {
                        self.is_apart = false;
                        self.depth -= 1;
                        self.line("}");
                    }
                }
                Step::If(c, yes, no) => {
                    if !self.says(yes) && !self.says(no) {
                        continue;
                    }
                    let turned = !self.says(yes);
                    let c = match (*c, turned) {
                        (Cond::Is(v), false) | (Cond::Not(v), true) => self.value(v, LOOSE)?,
                        (Cond::Is(v), true) | (Cond::Not(v), false) => self.negated(v)?.0,
                        (Cond::Went(w, k), false) => format!("way{w} == {k}u"),
                        (Cond::Went(w, k), true) => format!("way{w} != {k}u"),
                    };
                    let c = match step {
                        Step::If(Cond::Is(v) | Cond::Not(v), ..) if self.alike.told_apart.contains(v) => format!("({c}) | {}", self.never()),
                        _ => c,
                    };
                    let (yes, no) = if turned { (no, yes) } else { (yes, no) };
                    self.line(&format!("if ({c}) {{"));
                    self.inner(yes)?;
                    if self.says(no) {
                        self.line("} else {");
                        self.inner(no)?;
                    }
                    self.line("}");
                }
            }
        }
        Ok(())
    }
    fn moved(&self, b: Block) -> Vec<(Value, Value)> {
        let mut moves = self.s.moves(b);
        moves.retain(|m| !self.counted.contains(&m.0) && (self.s.how[m.1] == How::Inline || self.name(m.0) != self.name(m.1)));
        moves
    }
    fn says(&self, steps: &[Step]) -> bool {
        let f = self.s.f;
        let is_silent = |v: Value| matches!(self.s.how[v], How::Unused | How::Inline);
        steps.iter().any(|step| match step {
            Step::Give(b) => !self.moved(*b).is_empty(),
            Step::Run(b) => f.blocks[*b].insts.iter().any(|i| !f.insts[*i].op.is_pure() || !f.insts[*i].results().all(is_silent)),
            Step::If(_, yes, no) => self.says(yes) || self.says(no),
            _ => true,
        })
    }
    fn meets(&self, steps: &[Step]) -> bool {
        steps.iter().any(|step| match step {
            Step::Run(b) => self.s.f.blocks[*b].insts.iter().any(|i| self.s.meets(&self.s.f.insts[*i].op)),
            Step::Loop(inner) => self.meets(inner),
            Step::If(_, yes, no) => self.meets(yes) || self.meets(no),
            _ => false,
        })
    }
    fn inner(&mut self, steps: &[Step]) -> Result<(), Refusal> {
        self.depth += 1;
        self.steps(steps)?;
        self.depth -= 1;
        Ok(())
    }

    fn asked_first(&self, inner: &[Step], r: &Round) -> Option<usize> {
        let k = inner.iter().skip(1).position(|s| !matches!(s, Step::Give(b) if self.s.moves(*b).is_empty()))? + 1;
        matches!(&inner[k], Step::If(Cond::Is(c) | Cond::Not(c), yes, no) if r.first == Some(*c) && no.is_empty() && yes[..] == [Step::Leave]).then_some(k)
    }
    fn asked_last(&self, inner: &[Step], r: &Round) -> Option<(usize, [Option<Value>; 2])> {
        let last = r.last?;
        let is_quiet = |s: &Step| matches!(s, Step::Give(b) if self.s.moves(*b).is_empty());
        let k = inner.iter().position(|s| match s {
            Step::If(Cond::Is(c) | Cond::Not(c), yes, no) if *c == last.asked && !self.alike.told_apart.contains(c) => {
                let all = [yes, no].map(|x| x.iter().filter(|s| !is_quiet(s)).collect::<Vec<_>>());
                matches!(&all, [a, b] if a.is_empty() && b[..] == [&Step::Leave] || b.is_empty() && a[..] == [&Step::Leave])
            }
            _ => false,
        })?;
        inner[k + 1..].iter().all(|s| matches!(s, Step::Give(_)) || matches!(s, Step::Run(b) if self.s.f.blocks[*b].insts.is_empty())).then_some((k, last.unsaid))
    }
    fn round(&self, steps: &[Step], at: usize) -> Option<Round> {
        let Some(Step::Loop(inner)) = steps.get(at) else { return None };
        let (Some(Step::Run(head)), Some(Step::Give(pre))) = (inner.first(), steps[..at].last()) else { return None };
        let r = *self.rounds.get(head)?;
        if r.first.is_some() {
            self.asked_first(inner, &r)?;
        }
        self.s.moves(*pre).iter().any(|m| m.0 == r.index).then_some(r)
    }
    fn give(&mut self, b: Block) -> Result<(), Refusal> {
        let moves = self.moved(b);
        let mut taken = vec![];
        for (k, (_, a)) in moves.iter().enumerate() {
            let early = moves[..k].iter().any(|(p, _)| names::reads_any(self.s, &self.names, *a, self.names[p.0 as usize]));
            let text = self.value(*a, LOOSE)?;
            if early {
                let name = format!("n{}_{}", b.0, k);
                let ty = self.ty(self.s.f.ty(*a));
                self.line(&if self.to == Wgsl { format!("let {name} = {text};") } else { format!("{ty} {name} = {text};") });
                taken.push(name);
            } else {
                taken.push(text);
            }
        }
        for ((p, _), text) in moves.iter().zip(taken) {
            self.line(&format!("{} = {text};", self.name(*p)));
        }
        Ok(())
    }

    fn back(&mut self, from: Option<Block>, is_met: bool) -> Result<(), Refusal> {
        let s = self.s;
        let mut values = vec![];
        if let Some(b) = from
            && let dream_ir::Term::Ret(l) = s.f.blocks[b].term
        {
            for v in &s.f.vals[l] {
                values.push(self.value(*v, LOOSE)?);
            }
        }
        let zero = |ty: Type| if ty == Type::F32 { "0.0f".to_string() } else { "0u".into() };
        let find = |wanted: Output, ty: Type| {
            let k = s.face.outputs.iter().position(|o| *o == wanted);
            k.and_then(|k| values.get(k).cloned()).unwrap_or_else(|| match (wanted, ty) {
                (Output::Color { part: 3, .. }, Type::F32) => "1.0f".into(),
                (Output::Color { part: 3, .. }, _) => "1u".into(),
                _ => zero(ty),
            })
        };
        match s.face.stage {
            Stage::Kernel(_) => self.line("return;"),
            Stage::Own => {
                let rets = &s.f.sig.rets;
                let all: Vec<String> = rets.iter().enumerate().map(|(k, ty)| values.get(k).cloned().unwrap_or_else(|| if *ty == Type::B1 { "false".into() } else { zero(*ty) })).collect();
                let may_be_int = |k: usize| self.to == Metal && rets.len() > 1 && rets[k] == Type::B1 && all[k].contains(' ');
                let text = given(rets, |k, ty, n| if n == 1 { if may_be_int(k) { format!("bool({})", all[k]) } else { all[k].clone() } } else { format!("{}({})", vector(self.to, ty, n), all[k..k + n as usize].join(", ")) });
                if self.to == Metal && s.f.insts.ids().any(|i| s.goes_bad(i).is_some()) {
                    self.line("if (bad) { discard_fragment(); }");
                }
                self.line(&match (&text[..], self.to) {
                    ([one], _) => format!("return {one};"),
                    (_, Wgsl) => format!("return {}({});", self.gives, text.join(", ")),
                    (_, Metal) => format!("return {{{}}};", text.join(", ")),
                });
            }
            Stage::Vertex => {
                let four: Vec<String> = (0..4).map(|k| find(Output::Position(k), Type::F32)).collect();
                let mut all = vec![format!("{}({})", vector(self.to, Type::F32, 4), four.join(", "))];
                for l in &s.seen_out {
                    let parts: Vec<String> = (0..l.parts).map(|part| find(Output::Seen { location: l.location, part }, l.ty)).collect();
                    all.push(if l.parts == 1 { parts[0].clone() } else { format!("{}({})", vector(self.to, l.ty, l.parts), parts.join(", ")) });
                }
                let all = all.join(", ");
                self.line(&if self.to == Wgsl { format!("return Out({all});") } else { format!("return {{{all}}};") });
            }
            Stage::Fragment => {
                let keeps = s.face.outputs.iter().position(|o| *o == Output::Keeps);
                let dropped = if self.to == Wgsl { "discard;" } else { "discard_fragment();" };
                match keeps.map(|k| values.get(k).cloned()) {
                    None if from.is_none() && is_met => self.line(dropped),
                    None => {}
                    Some(None) if is_met => self.line(dropped),
                    Some(None) => {}
                    Some(Some(c)) if c == "true" => {}
                    Some(Some(c)) if c == "false" => self.line(dropped),
                    Some(Some(_)) => {
                        let Some(dream_ir::Term::Ret(l)) = from.map(|b| s.f.blocks[b].term) else { unreachable!() };
                        let no = self.negated(s.f.vals[l][keeps.unwrap()])?.0;
                        self.line(&format!("if ({no}) {{ {dropped} }}"));
                    }
                }
                if self.helps.bad {
                    self.line("if (bad) { discard; }");
                }
                let four = |l: &crate::shader::Seat| (0..4).map(|part| find(Output::Color { target: l.location, part }, l.ty)).collect::<Vec<_>>().join(", ");
                if self.gives_several() {
                    let mut all: Vec<String> = s.targets.iter().map(|l| format!("{}({})", vector(self.to, l.ty, 4), four(l))).collect();
                    if s.sets_depth() {
                        all.push(find(Output::Depth, Type::F32));
                    }
                    let all = all.join(", ");
                    self.line(&if self.to == Wgsl { format!("return Drawn({all});") } else { format!("return {{{all}}};") });
                    return Ok(());
                }
                let four = four(&s.targets[0]);
                self.line(&if self.to == Wgsl { format!("return vec4<f32>({four});") } else { format!("return half4({four});") });
            }
        }
        Ok(())
    }

    fn gives_several(&self) -> bool {
        let all = &self.s.targets;
        all.len() != 1 || self.s.sets_depth() || all[0].ty != Type::F32
    }

    fn negated(&mut self, v: Value) -> Result<(String, u8), Refusal> {
        if self.s.how[v] == How::Inline {
            match self.s.f.def_inst(v) {
                Some(Inst::Cmp(cc, a, b)) => return self.comparison(cc.negate(), a, b),
                Some(Inst::Fcmp(Fcc::Eq, a, b)) => return self.floats(Fcc::Ne, a, b),
                Some(Inst::Fcmp(Fcc::Ne, a, b)) => return self.floats(Fcc::Eq, a, b),
                Some(Inst::Bin(BinOp::Xor, x, k)) if self.s.f.as_iconst(k).is_some_and(|k| k & 1 != 0) => return self.said(x),
                _ => {}
            }
        }
        Ok((format!("!{}", self.value(v, TIGHT)?), 7))
    }

    fn said(&mut self, v: Value) -> Result<(String, u8), Refusal> {
        match self.s.f.values[v].def {
            Def::Inst(i, _) if self.s.how[v] == How::Inline => self.expression(i),
            _ => Ok((self.value(v, TIGHT)?, TIGHT + 1)),
        }
    }

    fn name(&self, v: Value) -> String {
        match self.lanes.get(&v) {
            Some((first, k, _)) => format!("v{}.{}", self.names[first.0 as usize], letters(*k as usize)),
            None => format!("v{}", self.names[v.0 as usize]),
        }
    }

    fn asks_by_group(&self) -> bool {
        self.to == Wgsl && self.s.face.inputs.contains(&Input::Group)
    }
    fn never(&self) -> &'static str {
        match self.s.face.stage {
            Stage::Kernel(_) if self.asks_by_group() => "(group == 4294967295u)",
            Stage::Kernel(_) if self.s.face.inputs.contains(&Input::Column) => "(id.x == 4294967295u)",
            Stage::Kernel(_) => "(index == 4294967295u)",
            Stage::Vertex => "(vertex_ == 4294967295u)",
            Stage::Fragment => "(seen.at.x == -1.0f)",
            Stage::Own => "never",
        }
    }

    fn value(&mut self, v: Value, above: u8) -> Result<String, Refusal> {
        match self.s.how[v] {
            How::Input => {
                let Def::Param(_, k) = self.s.f.values[v].def else { unreachable!() };
                Ok(match self.s.face.inputs[k as usize] {
                    Input::Index => "index".into(),
                    Input::Column => "id.x".into(),
                    Input::Row => "id.y".into(),
                    Input::Group => "group".into(),
                    Input::Lane => "lane".into(),
                    Input::Vertex => if self.to == Wgsl { "vertex".into() } else { "vertex_".into() },
                    Input::Instance => "instance".into(),
                    Input::Pixel(k) => format!("seen.at.{}", letters(k as usize)),
                    Input::Front => "front".into(),
                    Input::Seen { location, part } => {
                        let l = self.s.seen_in.iter().find(|l| l.location == location).unwrap();
                        if l.parts == 1 { format!("seen.l{location}") } else { format!("seen.l{location}.{}", letters(part as usize)) }
                    }
                    Input::Picture { place } | Input::Shadow { place } | Input::Numbers { place } | Input::Canvas { place } => format!("p{place}"),
                    Input::Own(k) => format!("a{k}"),
                    Input::Buffer { .. } | Input::Shared { .. } | Input::Given | Input::Lent(_) => return Err(no_such(&Inst::Nop)),
                })
            }
            How::Inline => {
                let (text, own) = self.said(v)?;
                Ok(if own > above || own == TIGHT + 1 { text } else { format!("({text})") })
            }
            How::Unused => Ok("0u".into()),
            _ => Ok(self.name(v)),
        }
    }

    fn inst(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        let first = node.first;
        if node.count == 1 && self.unsaid.contains(&first) {
            return Ok(());
        }
        match node.op {
            Inst::Store(v, p, ..) => {
                let at = s.at[p].unwrap();
                let kind = s.kind(&at);
                if let Some((_, whole, is_here)) = s.whole_at(i) {
                    if !is_here {
                        return Ok(());
                    }
                    let mut all = vec![];
                    for i in &whole.lanes[..s.lanes(&at) as usize] {
                        let Inst::Store(v, ..) = s.f.insts[*i].op else { unreachable!() };
                        let text = self.value(v, LOOSE)?;
                        all.push(self.seen_as(text, s.f.ty(v), kind));
                    }
                    let place = self.part(&whole.at)?;
                    self.line(&format!("{place} = {}({});", vector(self.to, kind, all.len() as u8), all.join(", ")));
                    return Ok(());
                }
                let text = self.value(v, LOOSE)?;
                let text = self.seen_as(text, s.f.ty(v), kind);
                self.is_anew = matches!(at.home, Home::Slot(k) if s.slot_words(k) > MOST_FORGOTTEN);
                let place = self.place(p);
                self.is_anew = false;
                let place = place?;
                self.line(&if s.is_shared(at.home) { self.atomic_store(&place, &text) } else { format!("{place} = {text};") });
                return Ok(());
            }
            Inst::Load(..) if let Some((k, whole, true)) = s.whole_at(i) => {
                let place = self.read(i, |w| w.part(&whole.at))?;
                let ty = vector(self.to, s.kind(&whole.at), s.lanes(&whole.at));
                self.line(&if self.to == Wgsl { format!("let whole{k} = {place};") } else { format!("{ty} whole{k} = {place};") });
            }
            Inst::AtomicStore(v, p, _) => {
                let (place, v) = (self.place(p)?, self.value(v, LOOSE)?);
                self.line(&self.atomic_store(&place, &v));
                return Ok(());
            }
            Inst::CmpXchg(p, e, x, _) => {
                let (place, e, x) = (self.place(p)?, self.value(e, LOOSE)?, self.value(x, LOOSE)?);
                let second = Value(first.0 + 1);
                let name = format!("c{}", i.0);
                match self.to {
                    Wgsl => {
                        self.line(&format!("var {name} = atomicCompareExchangeWeak(&{place}, {e}, {x});"));
                        self.line(&format!("while (!{name}.exchanged && {name}.old_value == {e}) {{ {name} = atomicCompareExchangeWeak(&{place}, {e}, {x}); }}"));
                    }
                    Metal => {
                        self.line(&format!("uint {name} = {e};"));
                        self.line(&format!("while (!atomic_compare_exchange_weak_explicit(&{place}, &{name}, {x}, memory_order_relaxed, memory_order_relaxed) && {name} == {e}) {{ }}"));
                    }
                }
                if s.how[first] != How::Unused {
                    let old = if self.to == Wgsl { format!("{name}.old_value") } else { name.clone() };
                    self.bind(first, &old);
                }
                if s.how[second] != How::Unused {
                    let hit = if self.to == Wgsl { format!("{name}.exchanged") } else { format!("({name} == {e})") };
                    self.bind(second, &hit);
                }
                return Ok(());
            }
            Inst::Call(..) if let Some(x) = s.goes_bad(i) => {
                let x = self.value(x, TIGHT - 1)?;
                self.helps.bad = true;
                self.line(&format!("bad = bad | {x};"));
            }
            Inst::Call(..) if s.drops(i) => self.line(if self.to == Wgsl { "discard;" } else { "discard_fragment();" }),
            Inst::Call(..) if s.tells(i) => {
                if s.face.trouble.is_some() {
                    let mut args = vec![];
                    s.f.operands(&node.op, |v| args.push(v));
                    let k = self.value(args[0], LOOSE)?;
                    self.line(&match self.to {
                        Wgsl => format!("atomicStore(&trouble, {k});"),
                        Metal => format!("atomic_store_explicit(trouble, {k}, memory_order_relaxed);"),
                    });
                }
                return Ok(());
            }
            Inst::Call(..) if let Some(bits) = s.puts(&node.op) => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                let root = self.home(s.at_start(args[0]).unwrap());
                let (at, v) = (self.value(args[1], LOOSE)?, self.value(args[2], LOOSE)?);
                self.line(&match bits {
                    8 => format!("((device uchar*){root})[{at}] = uchar({v});"),
                    16 => format!("*(device packed_uchar2*)((device uchar*){root} + ({at})) = as_type<uchar2>(ushort({v}));"),
                    _ => format!("*(device packed_uchar4*)((device uchar*){root} + ({at})) = as_type<uchar4>({v});"),
                });
                return Ok(());
            }
            Inst::Call(..) if s.near(&node.op) == Some(Near::Meet) => {
                if self.to == Metal {
                    self.line("simdgroup_barrier(mem_flags::mem_threadgroup);");
                }
                return Ok(());
            }
            Inst::Call(..) if s.meets(&node.op) => {
                self.line(match (self.to, s.meets_far(&node.op)) {
                    (Wgsl, _) => "workgroupBarrier();",
                    (Metal, false) => "threadgroup_barrier(mem_flags::mem_threadgroup);",
                    (Metal, true) => "threadgroup_barrier(mem_flags::mem_threadgroup | mem_flags::mem_device);",
                });
                if self.to == Wgsl && s.meets_far(&node.op) {
                    self.line("storageBarrier();");
                }
                return Ok(());
            }
            Inst::Call(..) if s.called(&node.op) == Some("paint") => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                let mut a = vec![];
                for v in args {
                    a.push(self.value(v, LOOSE)?);
                }
                let (at, color) = (format!("{}, {}", a[1], a[2]), a[3..].join(", "));
                self.line(&match self.to {
                    Wgsl => format!("textureStore({}, vec2<u32>({at}), vec4<f32>({color}));", a[0]),
                    Metal => format!("{}.write(float4({color}), uint2({at}));", a[0]),
                });
                return Ok(());
            }
            Inst::Call(..) if s.may_drop(&node.op) && node.results().all(|r| s.how[r] == How::Unused) => {
                let text = if node.count == 1 { self.expression(i)?.0 } else { self.many(i)? };
                self.line(&format!("{text};"));
                return Ok(());
            }
            Inst::Call(..) if node.count != 1 => {
                if node.results().all(|r| s.how[r] == How::Unused) {
                    return Ok(());
                }
                let text = self.many(i)?;
                let name = format!("c{}", i.0);
                let is_own = s.called(&node.op).is_some_and(|name| name.starts_with("own"));
                let places = places_in(&node.results().map(|r| s.f.ty(r)).collect::<Vec<_>>());
                self.line(&if self.to == Wgsl { format!("let {name} = {text};") } else { format!("auto {name} = {text};") });
                for (k, r) in node.results().enumerate() {
                    if s.how[r] != How::Unused {
                        let part = if is_own { &places[k] } else { &letters(k).to_string() };
                        self.bind(r, &format!("{name}.{part}"));
                    }
                }
                return Ok(());
            }
            Inst::AtomicRmw(..) | Inst::AtomicLoad(..) if s.how[first] == How::Unused => {
                let (text, _) = self.expression(i)?;
                self.line(&if self.to == Wgsl { format!("_ = {text};") } else { format!("{text};") });
                return Ok(());
            }
            _ => {}
        }
        if node.count == 0 || matches!(s.how[first], How::Unused | How::Inline) {
            return Ok(());
        }
        let (text, _) = self.expression(i)?;
        self.bind(first, &text);
        Ok(())
    }
    fn bind(&mut self, v: Value, text: &str) {
        let k = self.names[v.0 as usize];
        let ty = self.ty(self.s.f.ty(v));
        self.line(&match (self.s.how[v], self.to) {
            (How::Kept, _) => format!("v{k} = {text};"),
            _ if self.in_loops.contains(&v) => format!("v{k} = {text};"),
            (_, Wgsl) => format!("let v{k} = {text};"),
            (_, Metal) => format!("{ty} v{k} = {text};"),
        });
    }

    fn atomic_load(&self, place: &str) -> String {
        match self.to {
            Wgsl => format!("atomicLoad(&{place})"),
            Metal => format!("atomic_load_explicit(&{place}, memory_order_relaxed)"),
        }
    }
    fn atomic_store(&self, place: &str, v: &str) -> String {
        match self.to {
            Wgsl => format!("atomicStore(&{place}, {v});"),
            Metal => format!("atomic_store_explicit(&{place}, {v}, memory_order_relaxed);"),
        }
    }
    fn seen_as(&self, text: String, from: Type, to: Type) -> String {
        if from == to {
            return text;
        }
        match self.to {
            Wgsl => format!("bitcast<{}>({text})", self.ty(to)),
            Metal => format!("as_type<{}>({text})", self.ty(to)),
        }
    }
    fn index(&mut self, at: &At, stride: u32, above: u8) -> Result<String, Refusal> {
        let element = at.disp.div_euclid(stride as i32);
        let terms: Vec<_> = at.terms().collect();
        let mut out = String::new();
        for (x, scale) in &terms {
            if !out.is_empty() {
                out.push_str(" + ");
            }
            let k = scale / stride;
            let is_alone = terms.len() == 1 && element == 0;
            if k == 1 {
                out.push_str(&self.value(*x, if is_alone { above } else { 4 })?);
                if is_alone {
                    return Ok(out);
                }
            } else {
                out.push_str(&format!("{} * {k}u", self.value(*x, 5)?));
            }
        }
        if terms.is_empty() {
            return Ok(format!("{}u", element as u32));
        }
        if element != 0 {
            out.push_str(&format!(" {} {}u", if element < 0 { "-" } else { "+" }, element.unsigned_abs()));
        }
        Ok(if above == TIGHT { format!("({out})") } else { out })
    }
    fn in_rows(&mut self, at: &At, stride: u32) -> Result<Option<String>, Refusal> {
        let Some(row) = self.rows.of(at, stride).filter(|_| !self.is_anew) else { return Ok(None) };
        let Home::Buffer(place) = at.home else { return Ok(None) };
        let is_read = self.s.face.inputs.iter().any(|i| matches!(i, Input::Buffer { place: p, access: Access::Reads, .. } if *p == place));
        let ty = format!("{}device {}", if is_read { "const " } else { "" }, self.element_name(place));
        let start = format!("(({ty} (*)[{}])b{place})[{}]", row.width, self.value(row.row, LOOSE)?);
        Ok(Some(match row.column {
            Some(x) => format!("({start} + {})[{}]", row.first, self.value(x, LOOSE)?),
            None => format!("{start}[{}]", row.first),
        }))
    }
    fn is_read_by_all(&self, i: InstId) -> bool {
        let of = &self.s.whole_of;
        self.read_by_all.contains(&i) || of.get(&i).is_some_and(|(k, _)| self.read_by_all.iter().any(|j| of.get(j).is_some_and(|x| x.0 == *k)))
    }
    fn read(&mut self, i: InstId, place: impl FnOnce(&mut Self) -> Result<String, Refusal>) -> Result<String, Refusal> {
        let was = std::mem::replace(&mut self.is_anew, self.alike.read_anew.contains(&i));
        let place = place(self);
        self.is_anew = was;
        if !self.is_read_by_all(i) {
            return place;
        }
        let place = place?;
        let (whole, part) = place.split_at(place.len() - if [".x", ".y", ".z", ".w"].iter().any(|p| place.ends_with(p)) { 2 } else { 0 });
        Ok(format!("workgroupUniformLoad(&{whole}){part}"))
    }
    fn part(&mut self, at: &At) -> Result<String, Refusal> {
        let s = self.s;
        let shape = s.shape(at.home).unwrap();
        if at.home == Home::Given && shape.stride == 1 {
            let k = self.index(at, 1, TIGHT)?;
            return Ok(match k.strip_suffix('u').and_then(|k| k.parse::<usize>().ok()) {
                Some(k) => format!("g[{}u].{}", k / 4, letters(k % 4)),
                None => format!("g[{k} >> 2u][{k} & 3u]"),
            });
        }
        let member = if shape.is_one() { String::new() } else { format!(".m{}", shape.parts[shape.reached(at).part].at) };
        if let Some(place) = self.in_rows(at, shape.stride)? {
            return Ok(format!("{place}{member}"));
        }
        let mut index = self.index(at, shape.stride, if self.is_anew { 4 } else { LOOSE })?;
        if self.is_anew && self.to == Wgsl && matches!(at.home, Home::Buffer(_) | Home::Slot(_)) {
            self.needs_never = true;
            index.push_str(&format!(" + select(0u, 1u, {})", self.never()));
        }
        Ok(format!("{}[{index}]{member}", self.home(at.home)))
    }
    fn place(&mut self, p: Value) -> Result<String, Refusal> {
        let at = self.s.at[p].unwrap();
        let part = self.part(&at)?;
        let lane = self.s.shape(at.home).unwrap().reached(&at).lane;
        Ok(if self.s.lanes(&at) > 1 { format!("{part}.{}", letters(lane as usize)) } else { part })
    }

    fn infix(&mut self, own: u8, sign: &str, a: Value, b: Value) -> Result<(String, u8), Refusal> {
        let left = if own == 5 || own == 6 { own - 1 } else { TIGHT - 1 };
        let x = self.value(a, left)?;
        let y = self.value(b, if own == 5 { own } else { TIGHT - 1 })?;
        Ok((format!("{x} {sign} {y}"), own))
    }
    fn stays_at_the_end(&self, a: Value, b: Value) -> Option<(Value, Value)> {
        let f = self.s.f;
        let Some(Inst::Bin(BinOp::UMin, x, room)) = f.def_inst(b).filter(|_| self.to == Metal && self.s.how[b] == How::Inline) else { return None };
        matches!(f.def_inst(room), Some(Inst::Un(UnOp::Not, own)) if own == a && self.s.how[room] == How::Inline).then_some((a, x))
    }
    fn call(&mut self, name: &str, args: &[Value]) -> Result<(String, u8), Refusal> {
        let mut texts = vec![];
        for a in args {
            texts.push(self.value(*a, LOOSE)?);
        }
        Ok((format!("{name}({})", texts.join(", ")), TIGHT + 1))
    }
    fn calls_half(&self, v: Value, name: &str) -> Option<Value> {
        let op = self.s.f.def_inst(v)?;
        let Inst::Call(_, args) = op else { return None };
        (self.s.called(&op) == Some(name)).then(|| self.s.f.vals[args][0])
    }
    fn half_of_bits(&mut self, bits: Value) -> Result<(String, u8), Refusal> {
        if let Some(x) = self.calls_half(bits, "half_near").filter(|_| matches!(self.s.how[bits], How::Inline)) {
            return self.narrowed(x);
        }
        Ok((format!("as_type<half>(ushort({}))", self.value(bits, LOOSE)?), TIGHT + 1))
    }
    fn is_half(&self, x: Value) -> bool {
        crate::half::is_half(self.s.m, self.s.f, x, 0)
    }
    fn half_operand(&mut self, x: Value, above: u8) -> Result<String, Refusal> {
        if let Some(Inst::Fconst(_, k)) = self.s.f.def_inst(x) {
            let x = f32::from_bits(k as u32);
            if !x.is_finite() {
                return Ok(format!("as_type<half>(ushort({}u))", dream_base::half::from_f64(x as f64)));
            }
            let text = format!("{x:?}h");
            return Ok(if k as u32 >> 31 != 0 { format!("({text})") } else { text });
        }
        let (text, own) = self.narrowed(x)?;
        Ok(if own > above { text } else { format!("({text})") })
    }
    fn chosen_in_half(&mut self, name: &str, args: &[Value]) -> Result<Option<String>, Refusal> {
        if self.to != Metal || !matches!(name, "held" | "min" | "max") || !args.iter().all(|x| self.is_half(*x)) {
            return Ok(None);
        }
        let mut of = vec![];
        for x in args {
            of.push(self.half_operand(*x, LOOSE)?);
        }
        Ok(Some(format!("{}({})", if name == "held" { "saturate" } else { name }, of.join(", "))))
    }
    fn narrowed(&mut self, x: Value) -> Result<(String, u8), Refusal> {
        let whole = |t: String| Ok((t, TIGHT + 1));
        if matches!(self.s.how[x], How::Inline) {
            if let Some(bits) = self.calls_half(x, "half_wide") {
                return self.half_of_bits(bits);
            }
            if let Some(x) = self.calls_half(x, "held") && let Some(text) = self.chosen_in_half("held", &[x])? {
                return whole(text);
            }
            if let Some((name, a, b)) = crate::half::chosen_of_two(self.s.m, self.s.f, x) && let Some(text) = self.chosen_in_half(name, &[a, b])? {
                return whole(text);
            }
            match self.s.f.def_inst(x) {
                Some(Inst::Bin(BinOp::FAdd, p, c)) if self.is_half(c) && matches!(self.s.how[p], How::Inline) && let Some(Inst::Bin(BinOp::FMul, a, b)) = self.s.f.def_inst(p) && self.is_half(a) && self.is_half(b) => {
                    let [a, b, c] = [self.half_operand(a, LOOSE)?, self.half_operand(b, LOOSE)?, self.half_operand(c, LOOSE)?];
                    return whole(format!("fma({a}, {b}, {c})"));
                }
                Some(Inst::Bin(op @ (BinOp::FMin | BinOp::FMax), a, b)) if self.is_half(a) && self.is_half(b) => {
                    let solid = matches!(self.s.f.def_inst(b), Some(Inst::Fconst(_, k)) if k << 33 != 0);
                    let (x, y) = (self.half_operand(a, TIGHT)?, self.half_operand(b, TIGHT)?);
                    let (sign, name) = if op == BinOp::FMin { ("<", "min") } else { (">", "max") };
                    return whole(if solid { format!("{name}({x}, {y})") } else { format!("({x} {sign} {y} ? {x} : {y})") });
                }
                Some(Inst::Bin(op, a, b)) if self.is_half(a) && self.is_half(b) => {
                    let (own, sign) = match op {
                        BinOp::FAdd => (5, "+"),
                        BinOp::FSub => (5, "-"),
                        BinOp::FMul => (6, "*"),
                        BinOp::FDiv => (6, "/"),
                        _ => return whole(format!("half({})", self.value(x, LOOSE)?)),
                    };
                    let (a, b) = (self.half_operand(a, own - 1)?, self.half_operand(b, own)?);
                    return Ok((format!("{a} {sign} {b}"), own));
                }
                Some(Inst::Un(UnOp::FNeg, a)) if self.is_half(a) => return Ok((format!("-{}", self.half_operand(a, TIGHT)?), 7)),
                Some(Inst::Un(op, a)) if self.is_half(a) => {
                    let name = match op {
                        UnOp::FAbs => "abs",
                        UnOp::FSqrt => "sqrt",
                        UnOp::FFloor => "floor",
                        UnOp::FCeil => "ceil",
                        UnOp::FTrunc => "trunc",
                        UnOp::FRound => "rint",
                        _ => return whole(format!("half({})", self.value(x, LOOSE)?)),
                    };
                    return whole(format!("{name}({})", self.half_operand(a, LOOSE)?));
                }
                _ => {}
            }
        }
        whole(format!("half({})", self.value(x, LOOSE)?))
    }
    fn most(&self, x: Value, depth: usize) -> f64 {
        let f = self.s.f;
        let Some(op) = f.def_inst(x) else { return f64::INFINITY };
        if depth == 8 {
            return f64::INFINITY;
        }
        let most = |x| self.most(x, depth + 1);
        let size = match op {
            Inst::Fconst(_, bits) => f32::from_bits(bits as u32).abs() as f64,
            Inst::Cast(CastOp::SiToFp, ..) => 2147483648.0,
            Inst::Cast(CastOp::UiToFp, ..) => 4294967296.0,
            Inst::Un(UnOp::FNeg | UnOp::FAbs | UnOp::FTrunc, a) => most(a),
            Inst::Un(UnOp::FFloor | UnOp::FCeil | UnOp::FRound, a) => most(a) + 1.0,
            Inst::Bin(BinOp::FAdd | BinOp::FSub, a, b) => most(a) + most(b),
            Inst::Bin(BinOp::FMul, a, b) => most(a) * most(b),
            Inst::Fma(a, b, c) => most(a) * most(b) + most(c),
            Inst::Select(_, a, b) => most(a).max(most(b)),
            _ => f64::INFINITY,
        };
        if size < 1e38 { size } else { f64::INFINITY }
    }
    fn as_signed(&mut self, v: Value) -> Result<String, Refusal> {
        if let Some(k) = self.s.f.as_iconst(v) {
            return Ok(match (k as i32, self.to) {
                (i32::MIN, Wgsl) => "i32(-2147483648)".into(),
                (i32::MIN, Metal) => "int(0x80000000u)".into(),
                (k, Wgsl) => format!("{k}i"),
                (k, Metal) => format!("{k}"),
            });
        }
        let x = self.value(v, LOOSE)?;
        Ok(match self.to {
            Wgsl => format!("i32({x})"),
            Metal => format!("int({x})"),
        })
    }
    fn unsigned(&self, text: String) -> (String, u8) {
        (format!("{}({text})", self.ty(Type::I32)), TIGHT + 1)
    }
    fn comparison(&mut self, cc: Cc, a: Value, b: Value) -> Result<(String, u8), Refusal> {
        let asked = if self.s.is_run_counted(a, b) { Some((cc, a, b)) } else { self.s.is_run_counted(b, a).then(|| (cc.swap(), b, a)) };
        if let Some((cc @ (Cc::Ult | Cc::Uge), index, count)) = asked {
            if self.to == Metal {
                return Ok((if cc == Cc::Ult { "true" } else { "false" }.into(), TIGHT + 1));
            }
            let (x, y) = (self.value(index, TIGHT - 1)?, self.value(count, TIGHT - 1)?);
            return Ok(if cc == Cc::Ult { (format!("whole | ({x} < {y})"), 1) } else { (format!("!whole & ({x} >= {y})"), 2) });
        }
        let sign = match cc {
            Cc::Eq => "==",
            Cc::Ne => "!=",
            Cc::Slt | Cc::Ult => "<",
            Cc::Sle | Cc::Ule => "<=",
            Cc::Sgt | Cc::Ugt => ">",
            Cc::Sge | Cc::Uge => ">=",
        };
        if matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) {
            let (x, y) = (self.as_signed(a)?, self.as_signed(b)?);
            return Ok((format!("{x} {sign} {y}"), 3));
        }
        let (x, y) = (self.value(a, TIGHT - 1)?, self.value(b, TIGHT - 1)?);
        Ok((format!("{x} {sign} {y}"), 3))
    }
    fn floats(&mut self, cc: Fcc, a: Value, b: Value) -> Result<(String, u8), Refusal> {
        let sign = match cc {
            Fcc::Eq => "==",
            Fcc::Ne => "!=",
            Fcc::Lt => "<",
            Fcc::Le => "<=",
            Fcc::Gt => ">",
            Fcc::Ge => ">=",
            Fcc::Ord | Fcc::Uno => return Err(no_such(&Inst::Fcmp(cc, a, b))),
        };
        let (x, y) = (self.value(a, TIGHT - 1)?, self.value(b, TIGHT - 1)?);
        if self.to == Wgsl && cc == Fcc::Ne {
            return Ok((format!("!({x} == {y})"), 7));
        }
        Ok((format!("{x} {sign} {y}"), 3))
    }

    fn is_shared_load(&self, v: Value) -> bool {
        match self.s.f.def_inst(v) {
            Some(Inst::AtomicLoad(..)) => true,
            Some(Inst::Load(_, p, ..)) => self.s.at[p].is_some_and(|at| self.s.is_shared(at.home)),
            _ => false,
        }
    }
    fn signed_rest(&mut self, x: &str, b: Value) -> Result<(String, u8), Refusal> {
        let (y, own) = (self.as_signed(b)?, self.value(b, TIGHT)?);
        Ok((format!("{x} - uint(int({x}) / {y}) * {own}"), 5))
    }
    fn divided(&mut self, op: BinOp, a: Value, b: Value) -> Result<(String, u8), Refusal> {
        let is_rest = matches!(op, BinOp::URem | BinOp::SRem);
        let sign = if is_rest { "%" } else { "/" };
        let k = self.s.f.as_iconst(b).map(|k| k as i32);
        let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
        if k == Some(0) || signed && k == Some(-1) && self.s.f.as_iconst(a).is_some() {
            return Ok(("0u".into(), TIGHT + 1));
        }
        let hides = self.takes_halves && halves::is_at_risk(self.s, a, b, signed);
        if hides && let Some(k) = k.filter(|_| self.to == Metal) {
            let x = self.value(a, LOOSE)?;
            self.helps.quotients = true;
            let (own, d) = if signed { ("signed_", k.unsigned_abs()) } else { ("", k as u32) };
            let q = if signed { Quotient::signed(d) } else { Quotient::unsigned(d) };
            let parts = format!("{x}, {}u, {}u, {}u, {}", q.before, q.by, q.after, q.adds);
            return Ok(match (is_rest, signed && k < 0) {
                (true, _) => (format!("{own}rest({parts}, {d}u)"), TIGHT + 1),
                (false, true) => (format!("-{own}quotient({parts})"), 7),
                (false, false) => (format!("{own}quotient({parts})"), TIGHT + 1),
            });
        }
        if hides {
            self.needs_never = true;
            let never = self.never();
            let x = self.value(a, 4)?;
            let x = if self.to == Wgsl { format!("({x} + select(0u, 1u, {never}))") } else { format!("({x} + uint{never})") };
            return Ok(if signed && is_rest && self.to == Metal {
                self.signed_rest(&x, b)?
            } else if signed {
                let y = self.as_signed(b)?;
                let int = if self.to == Wgsl { "i32" } else { "int" };
                self.unsigned(format!("{int}{x} {sign} {y}"))
            } else {
                (format!("{x} {sign} {}", self.value(b, TIGHT - 1)?), 6)
            });
        }
        if signed && is_rest && self.to == Metal {
            let x = self.value(a, TIGHT)?;
            return self.signed_rest(&x, b);
        }
        if signed {
            let (x, y) = (self.as_signed(a)?, self.as_signed(b)?);
            return Ok(self.unsigned(format!("{x} {sign} {y}")));
        }
        if self.halves.contains(&a) {
            return Ok((format!("uint(ushort({})) {sign} {}", self.value(a, LOOSE)?, self.value(b, TIGHT - 1)?), 6));
        }
        self.infix(6, sign, a, b)
    }

    fn expression(&mut self, i: InstId) -> Result<(String, u8), Refusal> {
        let f = self.s.f;
        let op = f.insts[i].op;
        let (mut some, mut all) = (false, true);
        f.operands(&op, |v| {
            some = true;
            all &= matches!(f.def_inst(v), Some(Inst::Iconst(..) | Inst::Fconst(..)));
        });
        let floats = matches!(op, Inst::Bin(..) | Inst::Un(..) | Inst::Fma(..) | Inst::Cast(..) | Inst::Call(..) | Inst::Fcmp(..));
        let was = self.hides_numbers;
        if some {
            self.hides_numbers = self.to == Wgsl && all && floats;
        }
        let made = self.written(i);
        self.hides_numbers = was;
        made
    }
    fn written(&mut self, i: InstId) -> Result<(String, u8), Refusal> {
        use BinOp::*;
        let s = self.s;
        let node = s.f.insts[i];
        let whole = |t: String| (t, TIGHT + 1);
        Ok(match node.op {
            Inst::Iconst(Type::B1, k) => whole(if k & 1 != 0 { "true".into() } else { "false".into() }),
            Inst::Iconst(_, k) if self.hides_numbers => {
                self.helps.odd = true;
                whole(format!("(odd ^ {}u)", k as u32 ^ 0x7f80_0000))
            }
            Inst::Iconst(_, k) => whole(format!("{}u", k as u32)),
            Inst::Fconst(_, k) => {
                let text = self.number(k as u32, false);
                (text, if (k as u32) >> 31 != 0 { 7 } else { TIGHT + 1 })
            }
            Inst::Load(ty, p, ..) => {
                let at = s.at[p].unwrap();
                let mut place = match s.whole_of.get(&i) {
                    Some((k, lane)) => format!("whole{k}.{}", letters(*lane as usize)),
                    None => self.read(i, |w| w.place(p))?,
                };
                if s.is_shared(at.home) && !self.is_read_by_all(i) {
                    let is_plain = self.to == Metal && matches!(at.home, Home::Buffer(_)) && !self.alike.read_anew.contains(&i);
                    place = if is_plain { format!("*(const device uint*)&{place}") } else { self.atomic_load(&place) };
                }
                let kind = s.kind(&at);
                whole(self.seen_as(place, kind, ty))
            }
            Inst::AtomicLoad(_, p, _) => {
                let place = self.place(p)?;
                whole(self.atomic_load(&place))
            }
            Inst::AtomicRmw(op, p, v, _) => {
                let (place, v) = (self.place(p)?, self.value(v, LOOSE)?);
                let name = match (op, self.to) {
                    (RmwOp::Add, Wgsl) => "atomicAdd",
                    (RmwOp::Sub, Wgsl) => "atomicSub",
                    (RmwOp::And, Wgsl) => "atomicAnd",
                    (RmwOp::Or, Wgsl) => "atomicOr",
                    (RmwOp::Xor, Wgsl) => "atomicXor",
                    (RmwOp::Xchg, Wgsl) => "atomicExchange",
                    (RmwOp::UMin, Wgsl) => "atomicMin",
                    (RmwOp::UMax, Wgsl) => "atomicMax",
                    (RmwOp::SMin | RmwOp::SMax, Wgsl) => return Err(no_such(&node.op)),
                    (RmwOp::SMin | RmwOp::UMin, Metal) => "atomic_fetch_min_explicit",
                    (RmwOp::SMax | RmwOp::UMax, Metal) => "atomic_fetch_max_explicit",
                    (RmwOp::Add, Metal) => "atomic_fetch_add_explicit",
                    (RmwOp::Sub, Metal) => "atomic_fetch_sub_explicit",
                    (RmwOp::And, Metal) => "atomic_fetch_and_explicit",
                    (RmwOp::Or, Metal) => "atomic_fetch_or_explicit",
                    (RmwOp::Xor, Metal) => "atomic_fetch_xor_explicit",
                    (RmwOp::Xchg, Metal) => "atomic_exchange_explicit",
                };
                if matches!(op, RmwOp::SMin | RmwOp::SMax) {
                    let room = if matches!(s.at[p].unwrap().home, Home::Buffer(_)) { "device" } else { "threadgroup" };
                    whole(format!("uint({name}(({room} atomic_int*)&{place}, int({v}), memory_order_relaxed))"))
                } else {
                    whole(if self.to == Wgsl { format!("{name}(&{place}, {v})") } else { format!("{name}(&{place}, {v}, memory_order_relaxed)") })
                }
            }
            Inst::Bin(op, a, b) if s.f.ty(a) == Type::B1 => match op {
                And => self.infix(2, "&", a, b)?,
                Or => self.infix(1, "|", a, b)?,
                Xor if s.f.as_iconst(b).is_some_and(|k| k & 1 != 0) => self.negated(a)?,
                Xor => self.infix(3, "!=", a, b)?,
                _ => return Err(no_such(&node.op)),
            },
            Inst::Bin(op, a, b) => match op {
                Add if let Some((x, y)) = self.stays_at_the_end(a, b) => self.call("addsat", &[x, y])?,
                Add | FAdd => self.infix(5, "+", a, b)?,
                Sub | FSub => self.infix(5, "-", a, b)?,
                Mul | FMul => self.infix(6, "*", a, b)?,
                FDiv => self.infix(6, "/", a, b)?,
                UDiv | URem | SDiv | SRem => self.divided(op, a, b)?,
                And if self.puts_bytes && (self.is_shared_load(a) || self.is_shared_load(b)) => {
                    self.needs_never = true;
                    let (x, y) = (self.value(a, 4)?, self.value(b, 4)?);
                    (format!("({x} + uint{}) & ({y})", self.never()), 2)
                }
                And => self.infix(2, "&", a, b)?,
                Or => self.infix(1, "|", a, b)?,
                Xor => self.infix(1, "^", a, b)?,
                AndNot => {
                    let (x, y) = (self.value(a, TIGHT - 1)?, self.value(b, TIGHT)?);
                    (format!("{x} & ~{y}"), 2)
                }
                Shl | LShr => {
                    let sign = if op == Shl { "<<" } else { ">>" };
                    match s.f.as_iconst(b) {
                        Some(k) => (format!("{} {sign} {}u", self.value(a, TIGHT - 1)?, k & 31), 4),
                        None => self.infix(4, sign, a, b)?,
                    }
                }
                AShr => {
                    let x = self.as_signed(a)?;
                    let y = match s.f.as_iconst(b) {
                        Some(k) => format!("{}u", k & 31),
                        None => self.value(b, TIGHT - 1)?,
                    };
                    self.unsigned(format!("{x} >> {y}"))
                }
                Rotl | Rotr => match (s.f.as_iconst(b), self.to) {
                    (Some(k), _) => {
                        let up = if op == Rotl { k & 31 } else { -k & 31 };
                        let x = self.value(a, TIGHT)?;
                        if self.to == Metal { whole(format!("rotate({x}, {up}u)")) } else { (format!("({x} << {up}u) | ({x} >> {}u)", -up & 31), 1) }
                    }
                    (None, to) => {
                        let (x, y) = (self.value(a, TIGHT)?, self.value(b, TIGHT)?);
                        let (p, q) = if op == Rotl { ("<<", ">>") } else { (">>", "<<") };
                        match to {
                            Metal if op == Rotl => whole(format!("rotate({x}, {y})")),
                            Metal => whole(format!("rotate({x}, 0u - {y})")),
                            Wgsl => (format!("({x} {p} ({y} & 31u)) | ({x} {q} ((0u - {y}) & 31u))"), 1),
                        }
                    }
                },
                UMin => self.call("min", &[a, b])?,
                UMax => self.call("max", &[a, b])?,
                SMin | SMax => {
                    let (x, y) = (self.as_signed(a)?, self.as_signed(b)?);
                    self.unsigned(format!("{}({x}, {y})", if op == SMin { "min" } else { "max" }))
                }
                UMulHi if self.to == Metal => self.call("mulhi", &[a, b])?,
                UMulHi => {
                    self.helps.product = true;
                    self.call("high", &[a, b])?
                }
                SMulHi if self.to == Wgsl => {
                    self.helps.product = true;
                    self.call("signed_high", &[a, b])?
                }
                SMulHi if self.to == Metal => {
                    let (x, y) = (self.as_signed(a)?, self.as_signed(b)?);
                    self.unsigned(format!("mulhi({x}, {y})"))
                }
                FMin | FMax => {
                    let (x, y) = (self.value(a, TIGHT)?, self.value(b, TIGHT)?);
                    let solid = s.f.def_inst(b).is_some_and(|op| matches!(op, Inst::Fconst(_, k) if !f32::from_bits(k as u32).is_nan() && k << 1 != 0));
                    let (sign, name) = if op == FMin { ("<", "min") } else { (">", "max") };
                    whole(match self.to {
                        _ if solid && self.to == Metal => format!("{name}({x}, {y})"),
                        Wgsl => format!("select({y}, {x}, {x} {sign} {y})"),
                        Metal => format!("({x} {sign} {y} ? {x} : {y})"),
                    })
                }
                _ => return Err(no_such(&node.op)),
            },
            Inst::Un(op, a) => match op {
                UnOp::Neg => {
                    let x = self.value(a, TIGHT - 1)?;
                    (format!("0u - {x}"), 5)
                }
                UnOp::Not => (format!("~{}", self.value(a, TIGHT)?), 7),
                UnOp::FNeg => (format!("-{}", self.value(a, TIGHT)?), 7),
                UnOp::Abs => {
                    let x = self.as_signed(a)?;
                    self.unsigned(format!("abs({x})"))
                }
                _ => {
                    let name = match (op, self.to) {
                        (UnOp::Clz, Wgsl) => "countLeadingZeros",
                        (UnOp::Ctz, Wgsl) => "countTrailingZeros",
                        (UnOp::Popcnt, Wgsl) => "countOneBits",
                        (UnOp::Bitrev, Wgsl) => "reverseBits",
                        (UnOp::Clz, Metal) => "clz",
                        (UnOp::Ctz, Metal) => "ctz",
                        (UnOp::Popcnt, Metal) => "popcount",
                        (UnOp::Bitrev, Metal) => "reverse_bits",
                        (UnOp::FAbs, _) => "abs",
                        (UnOp::FSqrt, _) => "sqrt",
                        (UnOp::FFloor, _) => "floor",
                        (UnOp::FCeil, _) => "ceil",
                        (UnOp::FTrunc, _) => "trunc",
                        (UnOp::FRound, Wgsl) => "round",
                        (UnOp::FRound, Metal) => "rint",
                        _ => return Err(no_such(&node.op)),
                    };
                    self.call(name, &[a])?
                }
            },
            Inst::Fma(a, b, c) => self.call("fma", &[a, b, c])?,
            Inst::Cmp(cc, a, b) => self.comparison(cc, a, b)?,
            Inst::Fcmp(cc, a, b) => self.floats(cc, a, b)?,
            Inst::Select(c, a, b) => {
                let way = if self.to == Wgsl && s.f.ty(a) == Type::B1 { TIGHT - 1 } else { LOOSE };
                let (c, a, b) = (self.value(c, LOOSE)?, self.value(a, way)?, self.value(b, way)?);
                whole(if self.to == Wgsl { format!("select({b}, {a}, {c})") } else { format!("(({c}) ? {a} : {b})") })
            }
            Inst::Cast(op, to, a) => {
                let from = s.f.ty(a);
                match op {
                    CastOp::Zext if from == Type::B1 => {
                        let x = self.value(a, LOOSE)?;
                        whole(if self.to == Wgsl { format!("select(0u, 1u, {x})") } else { format!("uint({x})") })
                    }
                    CastOp::Sext if from == Type::B1 => {
                        let x = self.value(a, LOOSE)?;
                        whole(if self.to == Wgsl { format!("select(0u, 4294967295u, {x})") } else { format!("(({x}) ? 4294967295u : 0u)") })
                    }
                    CastOp::Trunc if to == Type::B1 => (format!("({} & 1u) != 0u", self.value(a, TIGHT - 1)?), 3),
                    CastOp::Bitcast if let Def::Param(dream_ir::Function::ENTRY, at) = s.f.values[a].def
                        && to == Type::F32
                        && let Some(Input::Own(k)) = s.face.inputs.get(at as usize)
                        && self.taken.get(*k as usize) == Some(&true) =>
                    {
                        (format!("a{k}"), TIGHT + 1)
                    }
                    CastOp::Bitcast => {
                        let x = self.value(a, LOOSE)?;
                        whole(self.seen_as(x, from, to))
                    }
                    CastOp::SiToFp => {
                        let x = self.as_signed(a)?;
                        whole(format!("{}({x})", self.ty(to)))
                    }
                    CastOp::UiToFp => {
                        let x = self.value(a, LOOSE)?;
                        whole(format!("{}({x})", self.ty(to)))
                    }
                    CastOp::FpToSi | CastOp::FpToUi => {
                        let signed = op == CastOp::FpToSi;
                        let mut x = self.value(a, TIGHT)?;
                        if self.past_the_words.contains(&a) {
                            self.needs_never = true;
                            x.push_str(&format!(" + float{}", self.never()));
                        }
                        whole(match self.to {
                            Wgsl if self.fits.words.contains(&i) => if signed { format!("u32(i32({x}))") } else { format!("u32({x})") },
                            Wgsl if signed && !self.fits.at_most.contains(&i) && !self.fits.numbers.contains(&i) => {
                                self.helps.word = true;
                                format!("word({x})")
                            }
                            Wgsl if signed => {
                                let near = format!("u32(i32({x}))");
                                let near = if self.fits.at_most.contains(&i) { near } else { format!("select({near}, 2147483647u, {x} >= 2147483648.0f)") };
                                if self.fits.numbers.contains(&i) {
                                    near
                                } else {
                                    format!("select({near}, 0u, (bitcast<u32>({x}) & 2147483647u) > 2139095040u)")
                                }
                            }
                            Wgsl if self.fits.at_most.contains(&i) => format!("u32(max({x}, 0.0f))"),
                            Wgsl => format!("select(u32(max({x}, 0.0f)), 4294967295u, {x} >= 4294967296.0f)"),
                            Metal if signed => format!("uint(int({x}))"),
                            Metal => format!("uint({x})"),
                        })
                    }
                    _ => return Err(no_such(&node.op)),
                }
            }
            Inst::Call(..) => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                if let Some(near) = s.near(&node.op) {
                    let own = self.near(near, &args)?;
                    if !self.read_by_all.contains(&i) {
                        return Ok((own, TIGHT));
                    }
                    self.needs_whole = true;
                    return Ok((format!("everywhere({own}, lane == 0u)"), TIGHT));
                }
                let name = s.called(&node.op).unwrap_or("").to_string();
                if matches!(&name[..], "compare" | "depth") {
                    let mut a = vec![];
                    for v in &args {
                        a.push(self.value(*v, LOOSE)?);
                    }
                    return Ok(whole(
                        match (&name[..], self.to) {
                            ("depth", Wgsl) => format!("textureLoad({}, vec2<u32>({}, {}), 0)", a[0], a[1], a[2]),
                            ("depth", Metal) => format!("{}.read(uint2({}, {}))", a[0], a[1], a[2]),
                            (_, Wgsl) => format!("textureSampleCompareLevel({}, shaded, vec2<f32>({}, {}), {})", a[0], a[1], a[2], a[3]),
                            (_, Metal) => format!("{}.sample_compare(sampler(filter::linear, address::clamp_to_edge, compare_func::less_equal), float2({}, {}), {}, level(0.0f))", a[0], a[1], a[2], a[3]),
                        },
                    ));
                }
                if let Some(text) = self.chosen_in_half(&name, &args)? {
                    return Ok(whole(format!("float({text})")));
                }
                match (&name[..], self.to) {
                    ("dfdx", Wgsl) => self.call("dpdx", &args)?,
                    ("dfdy", Wgsl) => self.call("dpdy", &args)?,
                    ("sin" | "cos" | "tan", Metal) if !self.most(args[0], 0).is_finite() => {
                        self.helps.turns[TURNS.iter().position(|t| *t == name).unwrap()] = true;
                        self.call(&format!("{name}_of"), &args)?
                    }
                    ("atan2" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "sinh" | "cosh" | "tanh" | "asinh" | "acosh" | "atanh" | "exp" | "exp2" | "log" | "log2" | "pow" | "min" | "max" | "dfdx" | "dfdy", _) => self.call(&name, &args)?,
                    ("held", Metal) => self.call("precise::saturate", &args)?,
                    ("half_wide", Metal) => whole(format!("float({})", self.half_of_bits(args[0])?.0)),
                    ("half_near", Metal) => {
                        let half = self.narrowed(args[0])?.0;
                        whole(format!("uint(as_type<ushort>({half}))"))
                    }
                    ("root_under_one", Metal) => self.call("rsqrt", &args)?,
                    ("first_share" | "second_share" | "third_share" | "fourth_share", Metal) => {
                        let lane = crate::chosen::SHARES.iter().position(|s| s.ends_with(&name[..])).unwrap();
                        (format!("{}.{}", self.call("unpack_unorm4x8_to_float", &args)?.0, letters(lane)), TIGHT)
                    }
                    _ if name.starts_with("own") => (self.own_call(&name, &args)?, TIGHT + 1),
                    _ => return Err(no_such(&node.op)),
                }
            }
            op => return Err(no_such(&op)),
        })
    }

    fn near(&mut self, near: Near, args: &[Value]) -> Result<String, Refusal> {
        let mut a = vec![];
        for v in args {
            a.push(self.value(*v, LOOSE)?);
        }
        let to = self.to;
        Ok(match near {
            Near::Lane => "near_lane".into(),
            Near::Many => "near_many".into(),
            Near::First => "near_first".into(),
            Near::Index => "near_index".into(),
            Near::Groups => "near_groups".into(),
            Near::Fold(join) => {
                let (wgsl, metal) = match join {
                    Join::Add => ("subgroupAdd", "simd_sum"),
                    Join::And => ("subgroupAnd", "simd_and"),
                    Join::Or => ("subgroupOr", "simd_or"),
                    Join::Xor => ("subgroupXor", "simd_xor"),
                    Join::UMin | Join::SMin => ("subgroupMin", "simd_min"),
                    Join::UMax | Join::SMax => ("subgroupMax", "simd_max"),
                };
                let x = &a[1];
                match (to, matches!(join, Join::SMin | Join::SMax)) {
                    (Wgsl, false) => format!("{wgsl}({x})"),
                    (Metal, false) => format!("{metal}({x})"),
                    (Wgsl, true) => format!("bitcast<u32>({wgsl}(bitcast<i32>({x})))"),
                    (Metal, true) => format!("uint({metal}(int({x})))"),
                }
            }
            Near::Before if to == Wgsl => format!("subgroupExclusiveAdd({})", a[0]),
            Near::Before => format!("simd_prefix_exclusive_sum({})", a[0]),
            Near::Rank => {
                self.needs_rank = true;
                let four = vector(to, Type::I32, 4);
                format!("rank({four}({}), near_lane)", a.join(", "))
            }
            Near::Voters if to == Wgsl => format!("dot(countOneBits(vec4u({})), vec4u(1u))", a.join(", ")),
            Near::Voters => format!("(popcount({}) + popcount({}) + popcount({}) + popcount({}))", a[0], a[1], a[2], a[3]),
            Near::Votes | Near::Alike | Near::Packed | Near::Meet => unreachable!(),
        })
    }

    fn many(&mut self, i: InstId) -> Result<String, Refusal> {
        let s = self.s;
        let op = s.f.insts[i].op;
        let mut args = vec![];
        s.f.operands(&op, |v| args.push(v));
        if let Some(k) = s.called(&op).and_then(|name| name.starts_with("own").then_some(name)) {
            return self.own_call(&k.to_string(), &args);
        }
        let mut a = vec![];
        for v in &args {
            a.push(self.value(*v, LOOSE)?);
        }
        if s.near(&op) == Some(Near::Votes) {
            return Ok(match self.to {
                Wgsl => format!("subgroupBallot({})", a[0]),
                Metal => format!("uint4(uint(ulong(simd_vote::vote_t(simd_ballot({})))), 0u, 0u, 0u)", a[0]),
            });
        }
        if s.near(&op) == Some(Near::Alike) {
            let Some(bits) = s.f.as_iconst(args[1]).filter(|k| (0..=32).contains(k)) else { return Err(no_such(&op)) };
            if !self.needs_alike.contains(&bits) {
                self.needs_alike.push(bits);
            }
            return Ok(format!("alike{bits}({})", a[0]));
        }
        Ok(match (s.called(&op), self.to) {
            (Some("fetch"), Wgsl) => format!("textureLoad({}, vec2<u32>({}, {}), 0)", a[0], a[1], a[2]),
            (Some("fetch"), Metal) => format!("{}.read(uint2({}, {}))", a[0], a[1], a[2]),
            (Some("gather"), _) if s.f.as_iconst(args[3]).is_none_or(|k| !(0..4).contains(&k)) => return Err(Refusal { message: "chooses while it runs which part of a picture it gathers".into(), span: s.f.spans[i] }),
            (Some("gather"), Wgsl) if self.is_depth(args[0]) => format!("textureGather({}, near, vec2<f32>({}, {}))", a[0], a[1], a[2]),
            (Some("gather"), Wgsl) => format!("textureGather({}, {}, near, vec2<f32>({}, {}))", s.f.as_iconst(args[3]).unwrap(), a[0], a[1], a[2]),
            (Some("gather"), Metal) if self.is_depth(args[0]) => format!("{}.gather({METAL_NEAR}, float2({}, {}))", a[0], a[1], a[2]),
            (Some("gather"), Metal) => format!("{}.gather({METAL_NEAR}, float2({}, {}), int2(0), component::{})", a[0], a[1], a[2], letters(s.f.as_iconst(args[3]).unwrap() as usize)),
            (Some("sample"), _) if s.f.as_iconst(args[3]).is_none() => return Err(Refusal { message: "chooses while it runs how a picture is read".into(), span: s.f.spans[i] }),
            (Some("sample"), Wgsl) => format!("textureSampleLevel({}, {}, vec2<f32>({}, {}), 0.0)", a[0], self.sampler(args[3]), a[1], a[2]),
            (Some("sample"), Metal) => format!("{}.sample({}, float2({}, {}), level(0.0f))", a[0], self.sampler(args[3]), a[1], a[2]),
            _ => return Err(no_such(&op)),
        })
    }
    fn samplers(&self) -> String {
        let group = self.s.face.group;
        let mut out = String::new();
        for (_, place, name) in [(self.helps.near, NEAR, "near"), (self.helps.even, SMOOTH, "even")].iter().filter(|x| x.0) {
            _ = writeln!(out, "@group({group}) @binding({place}) var {name}: sampler;");
        }
        if self.helps.shaded {
            _ = writeln!(out, "@group({group}) @binding({SHADED}) var shaded: sampler_comparison;");
        }
        out
    }
    fn is_depth(&self, v: Value) -> bool {
        matches!(self.s.f.values[v].def, Def::Param(_, k) if matches!(self.s.face.inputs[k as usize], Input::Shadow { .. }))
    }
    fn sees_pictures(&mut self) {
        let f = self.s.f;
        for i in f.blocks.iter().flat_map(|b| &b.insts) {
            match (self.s.called(&f.insts[*i].op), f.insts[*i].op) {
                (Some("sample"), Inst::Call(_, args)) => match f.as_iconst(f.vals[args][3]).map(|k| k & 1) {
                    Some(0) => self.helps.near = true,
                    Some(_) => self.helps.even = true,
                    None => {}
                },
                (Some("gather"), _) => self.helps.near = true,
                (Some("compare"), _) => self.helps.shaded = true,
                _ => {}
            }
        }
    }
    fn own_call(&mut self, name: &str, args: &[Value]) -> Result<String, Refusal> {
        let mut texts = if self.to == Metal { taken_with(name, &|_| String::new()).into_iter().map(|t| t.1).collect() } else { vec![] };
        let (numbers, asks_never) = self.numbers.get(&own::number_of(name).parse().unwrap()).cloned().unwrap_or_default();
        for (k, a) in args.iter().filter(|a| !self.s.f.ty(**a).is_ptr()).enumerate() {
            let text = match self.s.f.def_inst(*a) {
                _ if !numbers.get(k).is_some_and(|is| *is) => self.value(*a, LOOSE)?,
                Some(Inst::Cast(CastOp::Bitcast, _, x)) if self.s.how[*a] == How::Inline && self.s.f.ty(x) == Type::F32 => self.value(x, LOOSE)?,
                Some(Inst::Iconst(_, k)) => self.number(k as u32, false),
                _ => {
                    let bits = self.value(*a, LOOSE)?;
                    self.seen_as(bits, Type::I32, Type::F32)
                }
            };
            texts.push(text);
        }
        if asks_never {
            self.needs_never = true;
            texts.push(self.never().into());
        }
        Ok(format!("f{}({})", own::number_of(name), texts.join(", ")))
    }
    fn sampler(&self, smooth: Value) -> &'static str {
        match (self.s.f.as_iconst(smooth), self.to) {
            (Some(0), Wgsl) => "near",
            (_, Wgsl) => "even",
            (Some(0), Metal) => METAL_NEAR,
            (_, Metal) => "sampler(filter::linear, address::clamp_to_edge)",
        }
    }
}

