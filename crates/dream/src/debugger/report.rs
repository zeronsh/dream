use super::tables::{Frame, Place, Tables};
use super::machine::Registers;
use super::system::Memory;
use dream_base::Span;
use dream_fast::{Cause, Held, Trap};
use dream_ir::{Cc, CkOp, TrapCode};
use dream_lower::Memory as _;
use dream_thir::DefKind;

const FIRST_FRAMES: usize = 8;
const LAST_FRAMES: usize = 2;
const LONGEST_CYCLE: usize = 4;
const ROOM: usize = 160;
const FRAMES_OF_A_CHECK: usize = 2;
const LONGEST_LINE: usize = 120;

pub fn stack(t: &Tables, r: &Registers, memory: &Memory) -> Option<String> {
    let frames = t.frames(r, memory);
    let mut out = String::new();
    if let Some(values) = frames.first().and_then(|f| t.cause(f)).and_then(|trap| values(trap, r, memory)) {
        out += &format!("  {values}\n");
    }
    let calls = |f: &[Frame]| f.iter().flat_map(|f| t.places(f).into_iter().map(|p| Level::Call(f.clone(), p))).collect::<Vec<_>>();
    let mut all = calls(&frames[..frames.len().min(1)]);
    let mut i = 1;
    while i < frames.len() {
        let cycle = (1..=LONGEST_CYCLE).map(|n| (n, repeated(&frames[i..], n))).find(|(n, len)| *len > 3 * n);
        let Some((n, len)) = cycle else {
            all.extend(calls(&frames[i..i + 1]));
            i += 1;
            continue;
        };
        all.extend(calls(&frames[i..i + n]));
        all.push(Level::Same(len - 2 * n));
        i += len;
        all.extend(calls(&frames[i - n..i]));
    }
    if all.iter().any(|l| matches!(l, Level::Call(_, p) if !t.is_current(p.function, memory))) {
        return None;
    }
    let hidden = all.len().saturating_sub(FIRST_FRAMES + LAST_FRAMES);
    for (i, l) in all.iter().enumerate() {
        if hidden > 1 && i == FIRST_FRAMES {
            out += &format!(".. {hidden} more calls\n");
        }
        if hidden > 1 && (FIRST_FRAMES..FIRST_FRAMES + hidden).contains(&i) {
            continue;
        }
        out += &match l {
            Level::Call(frame, place) => level(t, frame, place, memory),
            Level::Same(n) => format!(".. {n} more calls like these\n"),
        };
    }
    Some(out)
}

enum Level {
    Call(Frame, Place),
    Same(usize),
}

fn repeated(frames: &[Frame], n: usize) -> usize {
    frames.len().min(n) + frames.iter().zip(frames.iter().skip(n)).take_while(|(a, b)| a.pc == b.pc).count()
}

pub fn position(t: &Tables, at: Span) -> String {
    let at = t.sources.in_texts(at).unwrap_or(at);
    t.sources.loc(at.lo).map_or("?".into(), |l| format!("{}:{}:{}", l.file.path.display(), l.line, l.col))
}

pub fn line_of(t: &Tables, at: Span) -> String {
    let at = t.sources.in_texts(at).unwrap_or(at);
    let Some(l) = t.sources.loc(at.lo) else { return String::new() };
    short(l.file.text.lines().nth(l.line as usize - 1).unwrap_or("").trim())
}

fn short(line: &str) -> String {
    if line.chars().count() <= LONGEST_LINE { line.into() } else { line.chars().take(LONGEST_LINE).chain("..".chars()).collect() }
}

pub fn level_name(t: &Tables, place: &Place) -> String {
    let def = t.inside(place).def;
    if t.program.defs[def].kind == DefKind::Test {
        return format!("test {:?}", t.program.defs[def].name.as_str());
    }
    t.name(place)
}

pub fn heading(t: &Tables, place: &Place, arguments: &str) -> String {
    let name = level_name(t, place);
    if name.starts_with("test ") { name } else { format!("{name}({arguments})") }
}

pub fn behind_check(t: &Tables, r: &Registers, memory: &Memory) -> Option<String> {
    let frames = t.first_frames(r, memory, FRAMES_OF_A_CHECK + 1);
    let caller = frames.get(FRAMES_OF_A_CHECK)?;
    let place = *t.places(caller).first()?;
    let checked = t.statement(&place)?;
    let text = t.sources.written(checked);
    let words: Vec<&str> = text.split(|c: char| !c.is_alphanumeric() && c != '_').collect();
    let compared = text.trim_start_matches("expect").split("&&").filter(|c| !c.contains("||") && !c.contains(" implies "));
    let sides: Vec<&str> = compared.flat_map(|c| c.split(['=', '!', '<', '>'])).map(str::trim).collect();
    let used = t.variables(caller, &place, memory, ROOM).into_iter().filter(|v| words.contains(&v.name) && !sides.contains(&v.name));
    let used: Vec<String> = used.map(|v| format!("{} = {}", v.name, v.value)).collect();
    (!used.is_empty()).then(|| format!("    {}\n", used.join(", ")))
}

pub fn level(t: &Tables, frame: &Frame, place: &Place, memory: &Memory) -> String {
    let variables = t.variables(frame, place, memory, ROOM);
    let begins = t.body_start(place);
    let is_entered = begins.is_none() || t.sources.called(begins).lo <= t.sources.called(place.at).lo;
    let list = |arguments: bool| variables.iter().filter(|v| v.argument == arguments).map(|v| format!("{} = {}", v.name, v.value)).collect::<Vec<_>>().join(", ");
    let arguments = list(true);
    let mut out = format!("in {} at {}\n    {}\n", heading(t, place, if is_entered { &arguments } else { ".." }), position(t, place.at), line_of(t, place.at));
    if let Some((by, line)) = t.sources.made_line(place.at) {
        out += &format!("  in the code made by {by}: {}\n", short(&line));
    }
    let locals = list(false);
    if !locals.is_empty() {
        out += &format!("  {locals}\n");
    }
    out
}

fn values(trap: Trap, r: &Registers, memory: &Memory) -> Option<String> {
    let ty = trap.ty;
    let bits = ty.scalar_bits();
    let of = |h: Held, signed: bool| -> Option<i128> {
        let raw = match h {
            Held::Const(c) => c as u64,
            Held::Reg(n) => r.get(n),
            Held::Stack(at) => {
                let mut b = [0; 8];
                memory.read(r.sp().wrapping_add(at as i64 as u64), &mut b[..ty.bytes() as usize]).then(|| u64::from_le_bytes(b))?
            }
            Held::Lost => return None,
        };
        let unused = 64 - bits;
        Some(if signed { ((raw << unused) as i64 >> unused) as i128 } else { (raw << unused >> unused) as i128 })
    };
    match trap.cause {
        Cause::Compared(cc, [a, b]) => {
            let (a, b) = (of(a, false)?, of(b, false));
            match (cc, b) {
                (Cc::Ult, Some(b)) if trap.code == TrapCode::Shift => (a >= b && a >> (bits - 1) == 0).then(|| format!("the shift is by {a}, the number has {b} bits")),
                _ if trap.code != TrapCode::Bounds => None,
                (Cc::Ult, Some(b)) if a >= b => Some(format!("the index is {a}, the length is {b}")),
                (Cc::Ule, Some(b)) if a > b => Some(format!("the end is {a}, the limit is {b}")),
                (Cc::Ult, None) => Some(format!("the index is {a}")),
                _ => None,
            }
        }
        Cause::Overflow(op, [a, b], result) => {
            let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
            let (low, high) = if signed { (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) };
            let wrapped = |v: i128| (low..=high).contains(&v).then_some(v).or_else(|| [v + (1i128 << bits), v - (1i128 << bits)].into_iter().find(|v| (low..=high).contains(v)));
            let (sign, compute): (_, fn(i128, i128) -> i128) = match op {
                CkOp::SAdd | CkOp::UAdd => ("+", |a, b| a + b),
                CkOp::SSub | CkOp::USub => ("-", |a, b| a - b),
                CkOp::SMul | CkOp::UMul => ("*", |a, b| a * b),
            };
            let [mut x, mut y] = [a, b].map(|h| if h == result { None } else { of(h, signed) });
            if x.is_none() != y.is_none()
                && let Some(r) = of(result, signed)
            {
                match op {
                    CkOp::SAdd | CkOp::UAdd => (x, y) = (x.or_else(|| wrapped(r - y?)), y.or_else(|| wrapped(r - x?))),
                    CkOp::SSub | CkOp::USub => (x, y) = (x.or_else(|| wrapped(r + y?)), y.or_else(|| wrapped(x? - r))),
                    _ => {}
                }
            }
            let (a, b) = (x?, y?);
            if (low..=high).contains(&compute(a, b)) {
                return None;
            }
            let name = format!("{}{bits}", if signed { "i" } else { "u" });
            Some(format!("{a} {sign} {b} does not fit `{name}`"))
        }
        Cause::Unknown => None,
    }
}
