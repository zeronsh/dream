use crate::diff::val_refines;
use crate::machine::{Event, Host, Machine};
use crate::memory::{HostMem, INPUT_BASE, Kind, NARROW_DATA, NARROW_INPUTS};
use crate::rng::Rng;
use crate::sem;
use crate::val::*;
use dream_ir::*;

const OBJECT: usize = 256;
const LIMITS: Limits = Limits { fuel: 30_000, memory: 16 << 20, depth: 64, stack: 1 << 16 };

#[derive(Clone, Debug)]
struct Object {
    data: Vec<u8>,
    pointers: Vec<(u32, Input)>,
    writable: bool,
}
#[derive(Clone, Copy, Debug)]
enum Input {
    Null,
    Object(u32, u32),
    Func(FuncId),
}

#[derive(Clone, Debug)]
struct State {
    objects: Vec<Object>,
    args: Vec<Result<Val, Input>>,
}

struct Oracle {
    calls: u64,
    m: *const Module,
}
impl Oracle {
    fn rng(&mut self, args: impl Iterator<Item = u64>) -> Rng {
        self.calls += 1;
        Rng::new(args.fold(self.calls, |h, a| (h ^ a).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(23)))
    }
}
impl Host for Oracle {
    fn cycle_count(&mut self, _: i64) -> i64 {
        self.rng([].into_iter()).int(64) as i64
    }
    fn syscall(&mut self, _: &mut dyn HostMem, args: &[i64]) -> Res<i64> {
        Ok(self.rng(args.iter().map(|a| *a as u64)).int(64) as i64)
    }
    fn call(&mut self, _: &mut dyn HostMem, f: FuncId, _: &str, args: &[Val]) -> Res<Result<Vec<Val>, Vec<Val>>> {
        let mut r = self.rng(args.iter().filter(|a| !a.ty.is_ptr()).map(|a| a.w[0]).chain([f.0 as u64]));
        let sig = unsafe { &(&(*self.m).decls)[f].sig };
        let mut give = |tys: &[Type]| tys.iter().map(|t| if t.is_ptr() { Val::new(*t, 0) } else { scalar(&mut r, *t) }).collect::<Vec<_>>();
        let ok = give(&sig.rets);
        Ok(match &sig.errs {
            Some(e) if ok.iter().fold(self.calls, |h, v| h ^ v.w[0]) % 3 == 0 => Err(give(e)),
            _ => Ok(ok),
        })
    }
}

fn scalar(r: &mut Rng, ty: Type) -> Val {
    let s = ty.scalar();
    Val::build(ty, |_| {
        let v = if s.is_float() {
            r.float_bits(s == Type::F32)
        } else if s.scalar_bits() >= 32 && r.chance(45) {
            r.below(20) as u64
        } else {
            r.int(s.scalar_bits())
        };
        (v, 0)
    })
}
fn object(r: &mut Rng, size: usize, writable: bool) -> Object {
    let mut data = vec![0; size.next_multiple_of(8)];
    let style = r.below(5);
    for c in data.chunks_mut(8) {
        let v = match style {
            0 => r.next(),
            1 => r.int(64),
            2 => r.below(16) as u64,
            3 => r.next() & 0x0101_0101_0101_0101,
            _ => r.float_bits(false),
        };
        c.copy_from_slice(&v.to_le_bytes());
    }
    Object { data, pointers: vec![], writable }
}
fn pointer(r: &mut Rng, st: &mut State, room: usize, p: Option<&Param>) -> Input {
    let flags = p.map_or(0, |p| p.flags);
    let deref = p.map_or(0, |p| p.deref as usize);
    if flags & Param::NONNULL == 0 && deref == 0 && r.chance(8) {
        return Input::Null;
    }
    if flags & (Param::NOALIAS | Param::READONLY) == 0 && !st.objects.is_empty() && r.chance(15) {
        let k = r.below(st.objects.len());
        let off = r.below(5) * 16;
        if st.objects[k].writable && st.objects[k].data.len() >= off + deref.max(room) {
            return Input::Object(k as u32, off as u32);
        }
    }
    let exclusive = flags & (Param::NOALIAS | Param::READONLY) != 0;
    let size = room.max(deref) + r.below(3) * 32;
    st.objects.push(object(r, size, !exclusive));
    Input::Object(st.objects.len() as u32 - 1, 0)
}

struct Finish {
    outcome: Outcome,
    at: String,
    trace: Vec<Event>,
    memory: Vec<(Vec<u8>, Vec<u8>)>,
    wanted: Vec<(u32, u32)>,
    steps: u64,
}

fn run(m: &Module, id: FuncId, f: &Function, st: &State, fuel: u64, watch: bool) -> Res<Finish> {
    let mut k = Machine::with(m, Limits { fuel, ..LIMITS }, Box::new(Oracle { calls: 0, m }))?;
    k.replace(id, f);
    k.watch_pointers = watch;
    let mut bases = vec![];
    for (n, o) in st.objects.iter().enumerate() {
        let p = k.mem.allocate_as(INPUT_BASE + n as u32, Kind::Host, o.data.len() as u64, 6, true)?;
        k.mem.poke(p.w[0], &o.data)?;
        bases.push(p);
    }
    let resolve = |i: Input| match i {
        Input::Null => Val::pointer(m.narrow, 0),
        Input::Func(f) => Val::pointer(m.narrow, crate::memory::func_addr(m.narrow, f)),
        Input::Object(n, off) => {
            let mut p = bases[n as usize];
            p.w[0] += off as u64;
            p
        }
    };
    for (n, o) in st.objects.iter().enumerate() {
        for (off, i) in &o.pointers {
            k.mem.poke_ptr(bases[n].w[0] + *off as u64, &resolve(*i))?;
        }
    }
    let args: Vec<Val> = st.args.iter().map(|a| a.unwrap_or_else(&resolve)).collect();
    let (outcome, at) = k.call_located(id, &args);
    let mut memory = vec![];
    for (p, o) in bases.iter().zip(&st.objects) {
        memory.push(k.mem.peek(p.w[0], o.data.len() as u64)?);
    }
    for (g, d) in m.globals.iter_enumerated() {
        let n = d.data.len() as u64 + d.zeroed;
        if d.writable && n > 0 {
            memory.push(k.mem.peek(k.global(g).w[0], n)?);
        }
    }
    Ok(Finish { outcome, at, trace: std::mem::take(&mut k.trace), memory, wanted: std::mem::take(&mut k.wanted), steps: fuel - k.fuel })
}

fn dangling(v: &Val) -> bool {
    let id = (v.w[0] >> 32) as u32;
    if v.ty == Type::PTR32 { (NARROW_DATA as u64..NARROW_INPUTS as u64).contains(&v.w[0]) } else { v.ty.is_ptr() && id != 0 && id < INPUT_BASE }
}
fn memory_differs(pointer: Type, b: &(Vec<u8>, Vec<u8>), a: &(Vec<u8>, Vec<u8>)) -> Option<usize> {
    let differs = |i: &usize| a.1[*i] & !b.1[*i] != 0 || (a.0[*i] ^ b.0[*i]) & !b.1[*i] != 0;
    let excused = |i: usize| {
        [Type::F64, Type::F32, pointer].into_iter().any(|ty| {
            let n = ty.bytes() as usize;
            let s = i / n * n;
            let word = |x: &(Vec<u8>, Vec<u8>)| x.0.get(s..s + n).map(|w| Val::from_bytes(ty, w));
            match (word(b), word(a)) {
                (Some(x), Some(y)) if ty.is_ptr() => dangling(&x) && dangling(&y),
                (Some(x), Some(y)) => sem::is_nan(ty, x.w[0]) && sem::is_nan(ty, y.w[0]),
                _ => false,
            }
        })
    };
    (0..b.0.len()).find(|i| differs(i) && !excused(*i))
}

fn compare(m: &Module, b: &Finish, a: &Finish) -> Result<(), String> {
    use Outcome::*;
    let vals = |b: &[Val], a: &[Val]| b.len() == a.len() && b.iter().zip(a).all(|(b, a)| val_refines(b, a) || dangling(b) && dangling(a));
    let same = match (&b.outcome, &a.outcome) {
        (Returned(b), Returned(a)) | (Failed(b), Failed(a)) => vals(b, a),
        (Trapped(b, at), Trapped(a, now)) => b == a && (!b.tells_its_place() || at == now),
        _ => false,
    };
    if !same {
        return Err(format!("outcome changed\n  before: {:?} {}\n  after:  {:?} {}", b.outcome, b.at, a.outcome, a.at));
    }
    if b.trace != a.trace {
        return Err(format!("calls or other events changed\n  before: {:?}\n  after:  {:?}", b.trace, a.trace));
    }
    if matches!(b.outcome, Trapped(..)) {
        return Ok(());
    }
    for (k, (x, y)) in b.memory.iter().zip(&a.memory).enumerate() {
        if let Some(i) = memory_differs(m.pointer(), x, y) {
            let s = i / 8 * 8;
            let word = |bytes: &[u8]| format!("{:02x?}", &bytes[s..bytes.len().min(s + 8)]);
            return Err(format!("memory differs in object {k} at byte {i}\n  before: {}\n  after:  {}", word(&x.0), word(&y.0)));
        }
    }
    Ok(())
}

pub fn test_refinement(m: &Module, id: FuncId, before: &Function, after: &Function, seed: u64, want: u32) -> Result<u32, String> {
    let mut ran = 0;
    for attempt in 0..want as u64 * 3 {
        if ran == want || attempt >= 24 && ran == 0 {
            break;
        }
        let mut r = Rng::new(seed.wrapping_add(attempt.wrapping_mul(0x1234_5678_9abc_def1)));
        let mut st = State { objects: vec![], args: vec![] };
        for p in &before.sig.params {
            let a = if p.ty.is_ptr() { Err(pointer(&mut r, &mut st, OBJECT, Some(p))) } else { Ok(scalar(&mut r, p.ty)) };
            st.args.push(a);
        }
        let mut reference = None;
        for _ in 0..40 {
            let Ok(b) = run(m, id, before, &st, LIMITS.fuel, true) else { break };
            let Some(&(object, off)) = b.wanted.last() else {
                reference = Some(b);
                break;
            };
            let target = if r.chance(10) && !m.decls.is_empty() { Input::Func(FuncId(r.below(m.decls.len()) as u32)) } else { pointer(&mut r, &mut st, OBJECT, None) };
            let o = &mut st.objects[(object - INPUT_BASE) as usize];
            let word = m.pointer().bytes();
            o.pointers.retain(|p| p.0 + word <= off || off + word <= p.0);
            o.pointers.push((off, target));
        }
        let Some(b) = reference else { continue };
        if b.outcome.is_ub() || b.outcome.is_inconclusive() {
            continue;
        }
        let Ok(a) = run(m, id, after, &st, b.steps * 256 + 10_000, false) else { continue };
        compare(m, &b, &a).map_err(|e| format!("{e}\n  arguments: {:?}\n  {} input objects", st.args, st.objects.len()))?;
        ran += 1;
    }
    Ok(ran)
}
