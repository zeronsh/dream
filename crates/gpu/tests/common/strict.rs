use std::collections::HashMap;

const STEPS: u64 = 100_000_000;

#[derive(Clone, Copy, Default, Debug)]
struct V {
    w: [u32; 4],
    no: [u32; 4],
}

#[derive(Clone, Debug)]
enum Ty {
    None,
    Bool,
    Int,
    Float,
    Vector(u32, u32),
    Array(u32, u64),
    Endless(u32),
    Struct(Vec<u32>),
    Pointer(u32, u32),
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Read,
    Write,
    Atomic,
}

#[derive(Clone, Copy)]
struct Touch {
    run: u32,
    group: u32,
    epoch: u32,
    near: (u32, u32),
    kind: Kind,
}

#[derive(Default, Clone)]
struct Room {
    class: u32,
    bytes: u64,
    words: Vec<u32>,
    no: Vec<u32>,
    is_fixed: bool,
}

struct Lane {
    run: u32,
    at: usize,
    from: u32,
    block: u32,
    vals: Vec<V>,
    own: HashMap<u32, Room>,
    epoch: u32,
    near: (u32, u32),
    turn: u32,
    stands: Stands,
    calls: Vec<Called>,
}

struct Called {
    back: usize,
    from: u32,
    block: u32,
    into: u32,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Stands {
    Goes,
    Near(usize),
    Met,
    Done,
}

pub struct Buffer {
    pub place: u32,
    pub bytes: Vec<u8>,
}

struct Code<'a> {
    w: &'a [u32],
    types: Vec<Ty>,
    ty_of: Vec<u32>,
    stride: HashMap<u32, u32>,
    offset: HashMap<(u32, u32), u32>,
    locked: HashMap<u32, bool>,
    binding: HashMap<u32, u32>,
    builtin: HashMap<u32, u32>,
    vars: Vec<(u32, u32, u32, Option<u32>)>,
    consts: Vec<V>,
    parts: HashMap<u32, Vec<u32>>,
    labels: HashMap<u32, usize>,
    functions: HashMap<u32, (usize, Vec<u32>)>,
    start: usize,
    size: u32,
    told_at: Option<u32>,
}

pub fn settled(words: &[u32], given: &[(u32, u32)]) -> Result<Vec<u32>, String> {
    let (mut out, mut at, mut numbers) = (words.to_vec(), 5, HashMap::new());
    while at < words.len() {
        let (n, op) = ((words[at] >> 16) as usize, words[at] & 0xffff);
        let a = &words[at + 1..at + n];
        let own = |k: usize| numbers.get(&a[k]).and_then(|number| given.iter().find(|g| g.0 == *number)).map(|g| g.1);
        match op {
            71 if a[1] == 1 => {
                if numbers.values().any(|k| *k == a[2]) || numbers.insert(a[0], a[2]).is_some() {
                    return Err(format!("two special constants have the number {}", a[2]));
                }
            }
            48 | 49 => out[at] = (n as u32) << 16 | if own(1).map_or(op == 48, |v| v != 0) { 41 } else { 42 },
            50 if n == 4 => {
                out[at] = 4 << 16 | 43;
                out[at + 3] = own(1).unwrap_or(a[2]);
            }
            50..=52 => return Err(format!("the special constant %{} is of a kind that is not known", a[1])),
            _ => {}
        }
        at += n;
    }
    Ok(out)
}

pub fn places(words: &[u32]) -> Vec<(u32, bool)> {
    let code = Code::read(words).unwrap();
    let buffers = code.vars.iter().filter(|v| matches!(v.2, 12 | 2));
    buffers
        .map(|&(id, ty, class, _)| {
            let Ty::Pointer(_, to) = code.types[ty as usize] else { unreachable!() };
            (code.binding[&id], class != 2 && !code.locked.contains_key(&to))
        })
        .collect()
}

pub fn run(words: &[u32], pushed: &[u8], buffers: &mut [Buffer], groups: [u32; 2]) -> Result<(), String> {
    run_near(words, pushed, buffers, groups, 4)
}

pub fn run_near(words: &[u32], pushed: &[u8], buffers: &mut [Buffer], groups: [u32; 2], width: u32) -> Result<(), String> {
    runs(Code::read(words)?, pushed, buffers, groups, width)
}

pub fn run_and_tell_plainly(words: &[u32], pushed: &[u8], buffers: &mut [Buffer], groups: [u32; 2], told_at: u32) -> Result<(), String> {
    let mut code = Code::read(words)?;
    code.told_at = Some(told_at);
    runs(code, pushed, buffers, groups, 4)
}

fn runs(code: Code, pushed: &[u8], buffers: &mut [Buffer], groups: [u32; 2], width: u32) -> Result<(), String> {
    if code.builtin.values().any(|b| matches!(b, 36 | 38 | 40 | 41)) && code.size % width != 0 {
        return Err(format!("a group of {} runs in parts of {width}", code.size));
    }
    let mut shared: HashMap<u32, Room> = HashMap::new();
    let mut touched: HashMap<(u32, u64), Vec<Touch>> = HashMap::new();
    for &(id, ty, class, start) in &code.vars {
        let Ty::Pointer(_, to) = code.types[ty as usize] else { unreachable!() };
        let room = match class {
            12 | 2 => {
                let place = code.binding[&id];
                let b = buffers.iter().find(|b| b.place == place).ok_or(format!("nothing is bound at {place}"))?;
                filled(class, &b.bytes, class == 2 || code.locked.contains_key(&to))
            }
            9 => filled(class, pushed, true),
            6 => {
                let size = code.size_of(to);
                match start {
                    Some(c) => Room { class, bytes: size, words: code.flat(c), no: vec![0; size as usize / 4], is_fixed: false },
                    None => fresh(class, size),
                }
            }
            4 => fresh(class, code.size_of(to)),
            _ => continue,
        };
        shared.insert(id, room);
    }
    let private: Vec<(u32, Room)> = shared.iter().filter(|r| r.1.class == 6).map(|(k, r)| (*k, r.clone())).collect();
    let locals: Vec<(u32, Room)> = shared.iter().filter(|r| r.1.class == 4).map(|(k, r)| (*k, r.clone())).collect();
    for group in 0..groups[0] * groups[1] {
        for (id, room) in &locals {
            shared.insert(*id, room.clone());
            touched.retain(|k, _| k.0 != *id);
        }
        let mut lanes: Vec<Lane> = (0..code.size)
            .map(|k| {
                let turned = code.size - 1 - k;
                let near = (turned / width, turned % width);
                let mut lane = Lane { near, turn: 0, stands: Stands::Goes, calls: vec![], run: group * code.size + k, at: code.start, from: 0, block: 0, vals: code.consts.clone(), own: private.iter().cloned().collect(), epoch: 0 };
                for (id, which) in &code.builtin {
                    let (x, y) = (group % groups[0], group / groups[0]);
                    let w = match which {
                        24 => [groups[0], groups[1], 1, 0],
                        26 => [x, y, 0, 0],
                        27 => [k, 0, 0, 0],
                        28 => [x * code.size + k, y, 0, 0],
                        29 => [k, 0, 0, 0],
                        36 => [width, 0, 0, 0],
                        38 => [code.size / width, 0, 0, 0],
                        40 => [near.0, 0, 0, 0],
                        41 => [near.1, 0, 0, 0],
                        k => panic!("an unknown input {k}"),
                    };
                    lane.own.insert(*id, Room { class: 1, bytes: 16, words: w.to_vec(), no: vec![0; 4], is_fixed: true });
                }
                lane
            })
            .collect();
        loop {
            for lane in lanes.iter_mut().filter(|l| l.stands == Stands::Goes) {
                code.go(lane, group, &mut shared, &mut touched).map_err(|e| format!("run {} of group {group}: {e}", lane.run % code.size))?;
            }
            if lanes.iter().any(|l| matches!(l.stands, Stands::Near(_))) {
                code.near(&mut lanes, width).map_err(|e| format!("group {group}: {e}"))?;
                continue;
            }
            let ended = lanes.iter().filter(|l| l.stands == Stands::Done).count();
            if ended == lanes.len() {
                break;
            }
            if ended > 0 {
                return Err("a run of a group ends while others wait at a barrier".into());
            }
            if lanes.iter().any(|l| l.at != lanes[0].at) {
                return Err("runs of a group wait at different barriers".into());
            }
            lanes.iter_mut().for_each(|l| l.stands = Stands::Goes);
        }
    }
    for b in buffers {
        if let Some((id, ..)) = code.vars.iter().find(|v| code.binding.get(&v.0) == Some(&b.place))
            && let Some(room) = shared.get(id)
        {
            let all: Vec<u8> = room.words.iter().flat_map(|w| w.to_le_bytes()).collect();
            let n = b.bytes.len();
            b.bytes.copy_from_slice(&all[..n]);
        }
    }
    Ok(())
}

fn filled(class: u32, bytes: &[u8], is_fixed: bool) -> Room {
    let mut all = bytes.to_vec();
    all.resize(all.len().next_multiple_of(4), 0);
    let words: Vec<u32> = all.chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    Room { class, bytes: words.len() as u64 * 4, no: vec![0; words.len()], words, is_fixed }
}
fn fresh(class: u32, size: u64) -> Room {
    Room { class, bytes: size, words: vec![0xdead_beef; size as usize / 4], no: vec![u32::MAX; size as usize / 4], is_fixed: false }
}

impl<'a> Code<'a> {
    fn read(w: &'a [u32]) -> Result<Code<'a>, String> {
        let bound = w[3] as usize;
        let mut c = Code { w, types: vec![Ty::None; bound], ty_of: vec![0; bound], stride: HashMap::new(), offset: HashMap::new(), locked: HashMap::new(), binding: HashMap::new(), builtin: HashMap::new(), vars: vec![], consts: vec![V::default(); bound], parts: HashMap::new(), labels: HashMap::new(), functions: HashMap::new(), start: 0, size: 1, told_at: None };
        let (mut at, mut entry, mut inside) = (5, 0, 0);
        while at < w.len() {
            let (n, op) = ((w[at] >> 16) as usize, w[at] & 0xffff);
            let a = &w[at + 1..at + n];
            if matches!(op, 1 | 12 | 41..=44 | 46 | 55 | 57 | 59 | 61 | 65 | 79..=103 | 109..=215 | 227 | 229..=242 | 245 | 333..=366) {
                c.ty_of[a[1] as usize] = a[0];
            }
            match op {
                48..=52 => return Err(format!("nobody settled the special constant %{}", a[1])),
                15 => entry = a[1],
                54 => inside = a[1],
                55 => c.functions.entry(inside).or_default().1.push(a[1]),
                16 if a[1] == 17 => c.size = a[2] * a[3] * a[4],
                20 => c.types[a[0] as usize] = Ty::Bool,
                21 => c.types[a[0] as usize] = Ty::Int,
                22 => c.types[a[0] as usize] = Ty::Float,
                23 => c.types[a[0] as usize] = Ty::Vector(a[1], a[2]),
                28 => c.types[a[0] as usize] = Ty::Array(a[1], c.consts[a[2] as usize].w[0] as u64),
                29 => c.types[a[0] as usize] = Ty::Endless(a[1]),
                30 => c.types[a[0] as usize] = Ty::Struct(a[1..].to_vec()),
                32 => c.types[a[0] as usize] = Ty::Pointer(a[1], a[2]),
                41 => c.consts[a[1] as usize].w[0] = 1,
                43 => c.consts[a[1] as usize].w[0] = a[2],
                44 => {
                    if let Ty::Vector(..) = c.types[a[0] as usize] {
                        for (k, x) in a[2..].iter().enumerate() {
                            c.consts[a[1] as usize].w[k] = c.consts[*x as usize].w[0];
                        }
                    }
                    let parts = a[2..].iter().flat_map(|x| c.flat(*x)).collect();
                    c.parts.insert(a[1], parts);
                }
                46 => {
                    let n = c.size_of(a[0]) as usize / 4;
                    c.parts.insert(a[1], vec![0; n]);
                }
                59 => c.vars.push((a[1], a[0], a[2], a.get(3).copied())),
                71 => _ = match a[1] {
                    6 => c.stride.insert(a[0], a[2]),
                    11 => c.builtin.insert(a[0], a[2]),
                    33 => c.binding.insert(a[0], a[2]),
                    _ => None,
                },
                72 => _ = match a[2] {
                    35 => c.offset.insert((a[0], a[1]), a[3]),
                    24 => c.locked.insert(a[0], true).map(|_| 0),
                    _ => None,
                },
                248 => {
                    let start = &mut c.functions.entry(inside).or_default().0;
                    if *start == 0 {
                        *start = at;
                    }
                    c.labels.insert(a[0], at);
                }
                _ => {}
            }
            at += n;
        }
        c.start = c.functions[&entry].0;
        for &(id, ..) in &c.vars {
            let first = c.vars.iter().map(|v| v.0).find(|v| c.binding.contains_key(&id) && c.binding.get(v) == c.binding.get(&id));
            c.consts[id as usize] = V { w: [first.unwrap_or(id), 0, 0, 0], no: [0; 4] };
        }
        Ok(c)
    }
    fn flat(&self, id: u32) -> Vec<u32> {
        self.parts.get(&id).cloned().unwrap_or_else(|| vec![self.consts[id as usize].w[0]])
    }
    fn size_of(&self, ty: u32) -> u64 {
        match &self.types[ty as usize] {
            Ty::Bool | Ty::Int | Ty::Float => 4,
            Ty::Vector(_, n) => *n as u64 * 4,
            Ty::Array(of, n) => n * self.step(ty, *of),
            Ty::Struct(all) => all.iter().enumerate().map(|(k, t)| self.offset_of(ty, k as u32) + self.size_of(*t)).max().unwrap_or(0),
            t => panic!("the size of {t:?}"),
        }
    }
    fn step(&self, list: u32, of: u32) -> u64 {
        self.stride.get(&list).map_or_else(|| self.size_of(of), |s| *s as u64)
    }
    fn offset_of(&self, ty: u32, k: u32) -> u64 {
        if let Some(o) = self.offset.get(&(ty, k)) {
            return *o as u64;
        }
        let Ty::Struct(all) = &self.types[ty as usize] else { unreachable!() };
        all[..k as usize].iter().map(|t| self.size_of(*t)).sum()
    }
    fn lanes(&self, ty: u32) -> usize {
        match self.types[ty as usize] {
            Ty::Vector(_, n) => n as usize,
            Ty::Struct(ref all) => all.len(),
            _ => 1,
        }
    }

    fn go(&self, l: &mut Lane, group: u32, shared: &mut HashMap<u32, Room>, touched: &mut HashMap<(u32, u64), Vec<Touch>>) -> Result<(), String> {
        let mut steps = 0;
        loop {
            let (n, op) = ((self.w[l.at] >> 16) as usize, self.w[l.at] & 0xffff);
            let a = &self.w[l.at + 1..l.at + n];
            steps += 1;
            if steps > STEPS {
                return Err("endless".into());
            }
            l.at += n;
            match op {
                54..=56 | 246 | 247 => {}
                248 => (l.from, l.block) = (l.block, a[0]),
                245 => {
                    let mut all = vec![];
                    let mut at = l.at - n;
                    while self.w[at] & 0xffff == 245 {
                        let n = (self.w[at] >> 16) as usize;
                        let a = &self.w[at + 1..at + n];
                        let way = a[2..].chunks(2).find(|x| x[1] == l.from).ok_or("a phi without the way that was taken")?;
                        all.push((a[1], l.vals[way[0] as usize]));
                        at += n;
                    }
                    all.into_iter().for_each(|(to, v)| l.vals[to as usize] = v);
                    l.at = at;
                }
                249 => l.at = self.labels[&a[0]],
                250 => {
                    let c = l.vals[a[0] as usize];
                    if c.no[0] & 1 != 0 {
                        return Err("goes on by what nobody wrote".into());
                    }
                    l.at = self.labels[&a[if c.w[0] & 1 != 0 { 1 } else { 2 }]];
                }
                251 => {
                    let c = l.vals[a[0] as usize];
                    if c.no[0] != 0 {
                        return Err("chooses by what nobody wrote".into());
                    }
                    let to = a[2..].chunks(2).find(|x| x[0] == c.w[0]).map_or(a[1], |x| x[1]);
                    l.at = self.labels[&to];
                }
                57 => {
                    let (start, params) = &self.functions[&a[2]];
                    if l.calls.iter().any(|c| c.back == l.at) {
                        return Err("a function calls itself".into());
                    }
                    l.calls.push(Called { back: l.at, from: l.from, block: l.block, into: a[1] });
                    for (to, x) in params.iter().zip(&a[3..]) {
                        l.vals[*to as usize] = l.vals[*x as usize];
                    }
                    l.at = *start;
                }
                253 | 254 if let Some(c) = l.calls.pop() => {
                    if op == 254 {
                        l.vals[c.into as usize] = l.vals[a[0] as usize];
                    }
                    (l.at, l.from, l.block) = (c.back, c.from, c.block);
                }
                253 => {
                    l.stands = Stands::Done;
                    return Ok(());
                }
                255 => return Err("reaches what cannot be reached".into()),
                59 => {
                    let Ty::Pointer(_, to) = self.types[a[0] as usize] else { unreachable!() };
                    let room = match a.get(3) {
                        Some(c) => {
                            let words = self.flat(*c);
                            Room { class: 7, bytes: words.len() as u64 * 4, no: vec![0; words.len()], words, is_fixed: false }
                        }
                        None => fresh(7, self.size_of(to)),
                    };
                    l.own.insert(a[1], room);
                }
                224 => {
                    let [scope, memory, how] = [0, 1, 2].map(|k| l.vals[a[k] as usize].w[0]);
                    if scope == 3 && memory == 3 && how & 0x108 == 0x108 {
                        l.stands = Stands::Near(l.at);
                        return Ok(());
                    }
                    if scope != 2 || memory != 2 && memory != 1 {
                        return Err(format!("a barrier of scope {scope} and {memory}"));
                    }
                    if how & 0x100 == 0 || how & 0xe == 0 {
                        return Err(format!("a barrier that orders nothing: {how:x}"));
                    }
                    l.epoch += if how & 0x40 != 0 { 0x1_0001 } else { 1 };
                    l.stands = Stands::Met;
                    return Ok(());
                }
                65 => {
                    let base = l.vals[a[2] as usize];
                    let id = base.w[0];
                    let mut at = base.w[1] as u64 | (base.w[2] as u64) << 32;
                    let Ty::Pointer(_, mut ty) = self.types[self.ty_of[a[2] as usize] as usize] else { return Err("no pointer".into()) };
                    for x in &a[3..] {
                        let k = l.vals[*x as usize];
                        if k.no[0] != 0 {
                            return Err("a place that nobody wrote".into());
                        }
                        let k = k.w[0] as u64;
                        match &self.types[ty as usize] {
                            Ty::Struct(all) => {
                                at += self.offset_of(ty, k as u32);
                                ty = all[k as usize];
                            }
                            Ty::Array(of, n) => {
                                if k >= *n {
                                    return Err(format!("place {k} of an array of {n}"));
                                }
                                at += k * self.step(ty, *of);
                                ty = *of;
                            }
                            Ty::Endless(of) => {
                                at += k * self.step(ty, *of);
                                ty = *of;
                            }
                            Ty::Vector(of, n) => {
                                if k >= *n as u64 {
                                    return Err(format!("part {k} of a vector of {n}"));
                                }
                                at += k * 4;
                                ty = *of;
                            }
                            t => return Err(format!("goes into {t:?}")),
                        }
                    }
                    l.vals[a[1] as usize] = V { w: [id, at as u32, (at >> 32) as u32, 0], no: [0; 4] };
                }
                61 => {
                    let v = self.touch(l, group, shared, touched, a[2], self.size_of(a[0]), Kind::Read, None)?;
                    l.vals[a[1] as usize] = v;
                }
                62 => {
                    let v = l.vals[a[1] as usize];
                    let Ty::Pointer(_, to) = self.types[self.ty_of[a[0] as usize] as usize] else { unreachable!() };
                    self.touch(l, group, shared, touched, a[0], self.size_of(to), Kind::Write, Some(v))?;
                }
                227 => l.vals[a[1] as usize] = self.touch(l, group, shared, touched, a[2], 4, Kind::Atomic, None)?,
                228 => {
                    let v = l.vals[a[3] as usize];
                    self.touch(l, group, shared, touched, a[0], 4, Kind::Atomic, Some(v))?;
                }
                229 | 230 | 234..=242 => {
                    let old = self.touch(l, group, shared, touched, a[2], 4, Kind::Atomic, None)?;
                    let x = l.vals[a[if op == 230 { 6 } else { 5 }] as usize];
                    let o = old.w[0];
                    let k = x.w[0];
                    let new = match op {
                        229 => k,
                        230 => {
                            let c = l.vals[a[7] as usize];
                            if c.no[0] != 0 {
                                return Err("an atomic compares with what nobody wrote".into());
                            }
                            if o == c.w[0] { k } else { o }
                        }
                        234 => o.wrapping_add(k),
                        235 => o.wrapping_sub(k),
                        236 => (o as i32).min(k as i32) as u32,
                        237 => o.min(k),
                        238 => (o as i32).max(k as i32) as u32,
                        239 => o.max(k),
                        240 => o & k,
                        241 => o | k,
                        _ => o ^ k,
                    };
                    self.touch(l, group, shared, touched, a[2], 4, Kind::Atomic, Some(V { w: [new, 0, 0, 0], no: [x.no[0], 0, 0, 0] }))?;
                    l.vals[a[1] as usize] = old;
                }
                333..=366 => {
                    l.stands = Stands::Near(l.at);
                    return Ok(());
                }
                _ => {
                    let v = self.made(op, a, &l.vals)?;
                    l.vals[a[1] as usize] = v;
                }
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn touch(&self, l: &mut Lane, group: u32, shared: &mut HashMap<u32, Room>, touched: &mut HashMap<(u32, u64), Vec<Touch>>, p: u32, size: u64, kind: Kind, new: Option<V>) -> Result<V, String> {
        let p = l.vals[p as usize];
        let (id, at) = (p.w[0], p.w[1] as u64 | (p.w[2] as u64) << 32);
        let is_shared = shared.contains_key(&id) && !l.own.contains_key(&id);
        let room = if is_shared { shared.get_mut(&id).unwrap() } else { l.own.get_mut(&id).ok_or("no such memory")? };
        if at + size > room.bytes {
            return Err(format!("{kind:?} of {size} bytes at {at} of {}, which has {}", self.called(id), room.bytes));
        }
        if at % 4 != 0 {
            return Err("a place within a word".into());
        }
        if room.is_fixed && new.is_some() {
            return Err(format!("writes to {}, which is only read", self.called(id)));
        }
        let mut out = V::default();
        for k in 0..(size / 4) as usize {
            let w = at as usize / 4 + k;
            if is_shared && matches!(room.class, 12 | 4) {
                let epoch = if room.class == 4 { l.epoch & 0xffff } else { l.epoch >> 16 };
                let all = touched.entry((id, w as u64)).or_default();
                let kinds = |a: Kind, b: Kind| (a == Kind::Write || b == Kind::Write) || (a != b && (a == Kind::Atomic || b == Kind::Atomic) && new.is_some());
                let told = all.iter().find(|t| t.run != l.run && (t.group != group || t.epoch == epoch && (t.near.0 != l.near.0 || t.near.1 == l.turn)) && kinds(t.kind, kind));
                let is_told = self.told_at.is_some() && self.binding.get(&id).copied() == self.told_at;
                let as_direct_allows = |t: &Touch| match (t.kind, kind) {
                    (Kind::Write, Kind::Write) => is_told,
                    (Kind::Atomic, Kind::Read) | (Kind::Read, Kind::Atomic) => self.told_at.is_some(),
                    _ => false,
                };
                if let Some(t) = told.filter(|t| !as_direct_allows(t)) {
                    return Err(format!("race: {kind:?} of run {} and {:?} of run {} at word {w} of {}", l.run, t.kind, t.run, self.called(id)));
                }
                let same = all.iter().filter(|t| t.group == group && t.epoch == epoch && t.near == (l.near.0, l.turn) && t.kind == kind);
                if same.clone().count() < 2 && !same.clone().any(|t| t.run == l.run) {
                    all.push(Touch { run: l.run, group, epoch, near: (l.near.0, l.turn), kind });
                }
            }
            match new {
                Some(v) => {
                    if v.no[k] != 0 && is_shared && room.class != 4 {
                        return Err(format!("writes to {} what nobody wrote", self.called(id)));
                    }
                    (room.words[w], room.no[w]) = (v.w[k], v.no[k]);
                }
                None => (out.w[k], out.no[k]) = (room.words[w], room.no[w]),
            }
        }
        Ok(out)
    }
    fn near(&self, lanes: &mut [Lane], width: u32) -> Result<(), String> {
        for part in 0..self.size / width {
            let mut own: Vec<&mut Lane> = lanes.iter_mut().filter(|l| l.near.0 == part).collect();
            own.sort_by_key(|l| l.near.1);
            let Some(Stands::Near(end)) = own.iter().map(|l| l.stands).find(|s| matches!(s, Stands::Near(_))) else { continue };
            if let Some(l) = own.iter().find(|l| l.stands != Stands::Near(end)) {
                return Err(format!("run {} is not there when the runs near it work together: {:?} and not {end}", l.run % self.size, l.stands));
            }
            let at = (5..end).rev().find(|k| (self.w[*k] >> 16) as usize == end - k && matches!(self.w[*k] & 0xffff, 224 | 333..=366)).ok_or("no such work")?;
            let (op, a) = (self.w[at] & 0xffff, &self.w[at + 1..end]);
            if own.iter().any(|l| !l.calls.iter().map(|c| c.back).eq(own[0].calls.iter().map(|c| c.back))) {
                return Err("runs that work together were called from different places".into());
            }
            own.iter_mut().for_each(|l| l.stands = Stands::Goes);
            if op == 224 {
                own.iter_mut().for_each(|l| l.turn += 1);
                continue;
            }
            let scope = self.consts[a[2] as usize].w[0];
            if scope != 3 {
                return Err(format!("work together of scope {scope}"));
            }
            let x = *a.last().unwrap() as usize;
            if let Some(l) = own.iter().find(|l| l.vals[x].no != [0; 4]) {
                return Err(format!("run {} gives what nobody wrote to the runs near it", l.run % self.size));
            }
            let given: Vec<[u32; 4]> = own.iter().map(|l| l.vals[x].w).collect();
            for (k, l) in own.iter_mut().enumerate() {
                let at_lane = k;
                let many = match if op == 339 { 0 } else { a[3] } {
                    0 => given.len(),
                    2 => k,
                    h => return Err(format!("work together of the kind {h}")),
                };
                let w = match op {
                    339 => {
                        let mut all = [0; 4];
                        given.iter().enumerate().for_each(|(k, g)| all[k / 32] |= (g[0] & 1) << (k % 32));
                        all
                    }
                    342 => [(0..many as u32).map(|k| given[at_lane][k as usize / 32] >> (k % 32) & 1).sum(), 0, 0, 0],
                    _ => {
                        let all = given[..many].iter().map(|g| g[0]);
                        let one = match op {
                            349 => all.fold(0, u32::wrapping_add),
                            353 => all.map(|x| x as i32).min().unwrap_or(i32::MAX) as u32,
                            354 => all.min().unwrap_or(u32::MAX),
                            356 => all.map(|x| x as i32).max().unwrap_or(i32::MIN) as u32,
                            357 => all.max().unwrap_or(0),
                            359 => all.fold(u32::MAX, |x, y| x & y),
                            360 => all.fold(0, |x, y| x | y),
                            361 => all.fold(0, |x, y| x ^ y),
                            _ => return Err(format!("does not know the work together {op}")),
                        };
                        [one, 0, 0, 0]
                    }
                };
                l.vals[a[1] as usize] = V { w, no: [0; 4] };
            }
        }
        Ok(())
    }
    fn called(&self, id: u32) -> String {
        self.binding.get(&id).map_or_else(|| format!("%{id}"), |b| format!("buffer {b}"))
    }

    fn made(&self, op: u32, a: &[u32], vals: &[V]) -> Result<V, String> {
        let of = |k: usize| vals[a[k] as usize];
        let n = self.lanes(a[0]);
        let lane = |f: &dyn Fn(usize) -> Result<(u32, u32), String>| -> Result<V, String> {
            let mut v = V::default();
            for k in 0..n {
                (v.w[k], v.no[k]) = f(k)?;
            }
            Ok(v)
        };
        let all = |bad: bool| if bad { u32::MAX } else { 0 };
        let two = |f: &dyn Fn(u32, u32) -> Result<u32, String>| {
            let (x, y) = (of(2), of(3));
            lane(&|k| Ok((f(x.w[k], y.w[k])?, all(x.no[k] | y.no[k] != 0))))
        };
        let one = |f: &dyn Fn(u32) -> Result<u32, String>| {
            let x = of(2);
            lane(&|k| Ok((f(x.w[k])?, all(x.no[k] != 0))))
        };
        let real = f32::from_bits;
        let floats = |f: &dyn Fn(f32, f32) -> f32| two(&|x, y| Ok(plain(f(real(x), real(y)))));
        let asks = |f: &dyn Fn(u32, u32) -> bool| two(&|x, y| Ok(f(x, y) as u32));
        let asks_floats = |f: &dyn Fn(f32, f32) -> bool| two(&|x, y| Ok(f(real(x), real(y)) as u32));
        let sums = |f: &dyn Fn(u32, u32) -> u32, last: usize| {
            let (x, y) = (of(2), of(last));
            lane(&|k| {
                let no = x.no[k] | y.no[k];
                Ok((f(x.w[k], y.w[k]), no | no.wrapping_neg()))
            })
        };
        let shift = |f: &dyn Fn(u32, u32) -> u32| {
            let (x, y) = (of(2), of(3));
            lane(&|k| {
                let by = y.w[k];
                if y.no[k] != 0 || by >= 32 {
                    return Ok((0x5a5a_5a5a, u32::MAX));
                }
                Ok((f(x.w[k], by), f(x.no[k], by)))
            })
        };
        match op {
            80 => {
                let mut v = V::default();
                let parts = a[2..].iter().flat_map(|x| (0..self.lanes_of_value(*x)).map(|k| (vals[*x as usize].w[k], vals[*x as usize].no[k])));
                for (at, part) in parts.enumerate() {
                    (v.w[at], v.no[at]) = part;
                }
                Ok(v)
            }
            81 => {
                let (x, k) = (of(2), a[3] as usize);
                Ok(V { w: [x.w[k], 0, 0, 0], no: [x.no[k], 0, 0, 0] })
            }
            79 => {
                let (x, y) = (of(2), of(3));
                let m = self.lanes_of_value(a[2]);
                lane(&|k| {
                    let which = a[4 + k] as usize;
                    Ok(if which < m { (x.w[which], x.no[which]) } else { (y.w[which - m], y.no[which - m]) })
                })
            }
            109 | 110 => one(&|x| {
                let r = real(x).trunc();
                let (least, end) = if op == 109 { (0.0, 4294967296.0) } else { (-2147483648.0, 2147483648.0) };
                if !(r >= least && r < end) {
                    return Err(format!("{} becomes a whole number that does not hold it", real(x)));
                }
                Ok(if op == 109 { r as u32 } else { r as i32 as u32 })
            }),
            111 => one(&|x| Ok((x as i32 as f32).to_bits())),
            112 => one(&|x| Ok((x as f32).to_bits())),
            124 | 83 => Ok(of(2)),
            126 => sums(&|x, _| x.wrapping_neg(), 2),
            127 => one(&|x| Ok(x ^ 1 << 31)),
            128 => sums(&u32::wrapping_add, 3),
            129 => floats(&|x, y| x + y),
            130 => sums(&u32::wrapping_sub, 3),
            131 => floats(&|x, y| x - y),
            132 => sums(&u32::wrapping_mul, 3),
            133 => floats(&|x, y| x * y),
            134 | 137 => {
                if (0..n).any(|k| of(3).no[k] != 0) {
                    return Err("divides by what nobody wrote".into());
                }
                two(&|x, y| if y == 0 { Err("divides by zero".into()) } else { Ok(if op == 134 { x / y } else { x % y }) })
            }
            135 | 138 | 139 => two(&|x, y| {
                let (x, y) = (x as i32, y as i32);
                if y == 0 || y == -1 && x == i32::MIN {
                    return Err(format!("divides {x} by {y}"));
                }
                if op != 135 && (x < 0 || y < 0) {
                    return Err(format!("the rest of {x} by {y} is left open by Vulkan"));
                }
                Ok(if op == 135 { x / y } else { x % y } as u32)
            }),
            136 => floats(&|x, y| x / y),
            151 | 152 => {
                let (x, y) = (of(2), of(3));
                let p = if op == 151 { x.w[0] as u64 * y.w[0] as u64 } else { (x.w[0] as i32 as i64 * y.w[0] as i32 as i64) as u64 };
                let no = all(x.no[0] | y.no[0] != 0);
                Ok(V { w: [p as u32, (p >> 32) as u32, 0, 0], no: [no, no, 0, 0] })
            }
            149 | 150 => {
                let (x, y) = (of(2).w[0], of(3).w[0]);
                let no = all(of(2).no[0] | of(3).no[0] != 0);
                let (r, c) = if op == 149 { x.overflowing_add(y) } else { x.overflowing_sub(y) };
                Ok(V { w: [r, c as u32, 0, 0], no: [no, no, 0, 0] })
            }
            154 | 155 => {
                let (x, m) = (of(2), self.lanes_of_value(a[2]));
                let bits = (0..m).map(|k| x.w[k] & 1);
                Ok(V { w: [if op == 154 { bits.fold(0, |a, b| a | b) } else { bits.fold(1, |a, b| a & b) }, 0, 0, 0], no: [all(x.no[..m].iter().any(|k| *k != 0)), 0, 0, 0] })
            }
            156 => one(&|x| Ok(real(x).is_nan() as u32)),
            157 => one(&|x| Ok(real(x).is_infinite() as u32)),
            164 => asks(&|x, y| x & 1 == y & 1),
            165 => asks(&|x, y| x & 1 != y & 1),
            166 | 197 => {
                let (x, y) = (of(2), of(3));
                lane(&|k| Ok((x.w[k] | y.w[k], (x.no[k] | y.no[k]) & !(x.w[k] & !x.no[k]) & !(y.w[k] & !y.no[k]))))
            }
            167 | 199 => {
                let (x, y) = (of(2), of(3));
                lane(&|k| Ok((x.w[k] & y.w[k], (x.no[k] | y.no[k]) & (x.w[k] | x.no[k]) & (y.w[k] | y.no[k]))))
            }
            168 => one(&|x| Ok(x & 1 ^ 1)),
            169 => {
                let (c, x, y) = (of(2), of(3), of(4));
                let wide = self.lanes_of_value(a[2]) > 1;
                lane(&|k| {
                    let c = if wide { (c.w[k], c.no[k]) } else { (c.w[0], c.no[0]) };
                    if c.1 & 1 != 0 {
                        return Ok(if x.w[k] == y.w[k] && x.no[k] | y.no[k] == 0 { (x.w[k], 0) } else { (x.w[k], u32::MAX) });
                    }
                    Ok(if c.0 & 1 != 0 { (x.w[k], x.no[k]) } else { (y.w[k], y.no[k]) })
                })
            }
            170 => asks(&|x, y| x == y),
            171 => asks(&|x, y| x != y),
            172 => asks(&|x, y| x > y),
            173 => asks(&|x, y| x as i32 > y as i32),
            174 => asks(&|x, y| x >= y),
            175 => asks(&|x, y| x as i32 >= y as i32),
            176 => asks(&|x, y| x < y),
            177 => asks(&|x, y| (x as i32) < y as i32),
            178 => asks(&|x, y| x <= y),
            179 => asks(&|x, y| x as i32 <= y as i32),
            180 => asks_floats(&|x, y| x == y),
            181 => asks_floats(&|x, y| x == y || x.is_nan() || y.is_nan()),
            182 => asks_floats(&|x, y| x < y || x > y),
            183 => asks_floats(&|x, y| x != y),
            184 => asks_floats(&|x, y| x < y),
            185 => asks_floats(&|x, y| !(x >= y)),
            186 => asks_floats(&|x, y| x > y),
            187 => asks_floats(&|x, y| !(x <= y)),
            188 => asks_floats(&|x, y| x <= y),
            189 => asks_floats(&|x, y| !(x > y)),
            190 => asks_floats(&|x, y| x >= y),
            191 => asks_floats(&|x, y| !(x < y)),
            194 => shift(&|x, y| x >> y),
            195 => shift(&|x, y| (x as i32 >> y) as u32),
            196 => shift(&|x, y| x << y),
            198 => {
                let (x, y) = (of(2), of(3));
                lane(&|k| Ok((x.w[k] ^ y.w[k], x.no[k] | y.no[k])))
            }
            200 => {
                let x = of(2);
                lane(&|k| Ok((!x.w[k], x.no[k])))
            }
            201 => {
                let (x, y, at, many) = (of(2), of(3), of(4).w[0], of(5).w[0]);
                let mask = field(at, many)?;
                lane(&|k| Ok((x.w[k] & !mask | y.w[k].checked_shl(at).unwrap_or(0) & mask, x.no[k] & !mask | y.no[k].checked_shl(at).unwrap_or(0) & mask)))
            }
            202 | 203 => {
                let (x, at, many) = (of(2), of(3).w[0], of(4).w[0]);
                let mask = field(at, many)?;
                lane(&|k| {
                    let part = |x: u32| {
                        let part = (x & mask).checked_shr(at).unwrap_or(0);
                        if op == 202 && many > 0 { ((part << (32 - many)) as i32 >> (32 - many)) as u32 } else { part }
                    };
                    Ok((part(x.w[k]), part(x.no[k])))
                })
            }
            204 => {
                let x = of(2);
                lane(&|k| Ok((x.w[k].reverse_bits(), x.no[k].reverse_bits())))
            }
            205 => one(&|x| Ok(x.count_ones())),
            12 => self.by_name(a, vals, n),
            1 => Ok(V { w: [0x5a5a_5a5a; 4], no: [u32::MAX; 4] }),
            _ => Err(format!("an unknown order {op}")),
        }
    }
    fn lanes_of_value(&self, id: u32) -> usize {
        self.lanes(self.ty_of[id as usize])
    }
    fn by_name(&self, a: &[u32], vals: &[V], n: usize) -> Result<V, String> {
        let which = a[3];
        let of = |k: usize| vals[a[4 + k] as usize];
        let mut v = V::default();
        for k in 0..n {
            let count = a.len() - 4;
            let x = of(0).w[k];
            let y = if count > 1 { of(1).w[k] } else { 0 };
            let z = if count > 2 { of(2).w[k] } else { 0 };
            let (r, s, t) = (f32::from_bits(x), f32::from_bits(y), f32::from_bits(z));
            let mut no = (0..count).any(|j| of(j).no[k] != 0);
            v.w[k] = match which {
                2 => r.round_ties_even().to_bits(),
                3 => r.trunc().to_bits(),
                4 => x & 0x7fff_ffff,
                5 => (x as i32).wrapping_abs() as u32,
                8 => r.floor().to_bits(),
                9 => r.ceil().to_bits(),
                13 => plain(r.sin()),
                14 => plain(r.cos()),
                15 => plain(r.tan()),
                16 => plain(r.asin()),
                17 => plain(r.acos()),
                18 => plain(r.atan()),
                19 => plain(r.sinh()),
                20 => plain(r.cosh()),
                21 => plain(r.tanh()),
                22 => plain(r.asinh()),
                23 => plain(r.acosh()),
                24 => plain(r.atanh()),
                25 => {
                    no |= r == 0.0 && s == 0.0;
                    plain(r.atan2(s))
                }
                26 => {
                    no |= r < 0.0 || r == 0.0 && s <= 0.0;
                    plain(r.powf(s))
                }
                27 => plain(r.exp()),
                28 => plain(r.ln()),
                29 => plain(r.exp2()),
                30 => plain(r.log2()),
                31 => plain(r.sqrt()),
                38 => x.min(y),
                39 => (x as i32).min(y as i32) as u32,
                41 => x.max(y),
                42 => (x as i32).max(y as i32) as u32,
                44 => {
                    no |= y > z;
                    x.max(y).min(z)
                }
                45 => {
                    no |= y as i32 > z as i32;
                    (x as i32).max(y as i32).min(z as i32) as u32
                }
                50 => plain(r.mul_add(s, t)),
                73 => {
                    let open = of(0).no[k];
                    no &= (x & !open).trailing_zeros() > open.trailing_zeros();
                    if x == 0 { u32::MAX } else { x.trailing_zeros() }
                }
                75 => {
                    let open = of(0).no[k];
                    no &= (x & !open).leading_zeros() > open.leading_zeros();
                    if x == 0 { u32::MAX } else { 31 - x.leading_zeros() }
                }
                79 => plain(least(r, s)),
                80 => plain(most(r, s)),
                81 => {
                    no |= !(s <= t);
                    plain(least(most(r, s), t))
                }
                k => return Err(format!("an unknown function {k}")),
            };
            v.no[k] = if no { u32::MAX } else { 0 };
        }
        Ok(v)
    }
}

fn plain(x: f32) -> u32 {
    if x.is_nan() { 0x7fc0_0000 } else { x.to_bits() }
}
fn field(at: u32, many: u32) -> Result<u32, String> {
    if at as u64 + many as u64 > 32 {
        return Err(format!("{many} bits from {at} on"));
    }
    Ok(if many == 0 { 0 } else { (u32::MAX >> (32 - many)) << at })
}
fn least(x: f32, y: f32) -> f32 {
    if x.is_nan() { y } else if y.is_nan() || x < y || x == y && x.is_sign_negative() { x } else { y }
}
fn most(x: f32, y: f32) -> f32 {
    if x.is_nan() { y } else if y.is_nan() || x > y || x == y && x.is_sign_positive() { x } else { y }
}
