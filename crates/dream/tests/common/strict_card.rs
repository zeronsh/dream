#[path = "../../../gpu/tests/common/strict.rs"]
mod strict;

use std::collections::HashMap;
use std::ffi::{CStr, c_char, c_int, c_void};
use std::sync::Mutex;

type Place = *const u8;

unsafe extern "C" {
    fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
}

const STORAGE_BUFFER: u32 = 7;
const UNIFORM_BUFFER: u32 = 6;
const COMPUTE: u32 = 1;
const PUSHED: usize = 128;
const TROUBLE: u32 = 7;
const HIDDEN: [(&str, &str); 2] = [("STRICT_CARD_WITHOUT_PUSHES", "VK_KHR_push_descriptor"), ("STRICT_CARD_WITHOUT_ZEROS", "VK_EXT_robustness2")];
const ZEROS: &str = HIDDEN[1].1;
const ZEROS_WANTED: u32 = 1000286000;
const ASKS_FOR_TEXELS: u32 = 0;
const POISON: u32 = 0x9d3b_a6c5;

#[derive(Clone, Copy, PartialEq)]
enum Side {
    Work,
    Copy,
    Counts,
    Host,
}
struct Rule {
    side: Side,
    stages: u64,
    reads: u64,
    writes: u64,
}
const ALL: u64 = 0x1_0000;
const MEMORY_READ: u64 = 0x8000;
const MEMORY_WRITE: u64 = 0x1_0000;
const RULES: [Rule; 4] = [
    Rule { side: Side::Work, stages: ALL | 0x800, reads: MEMORY_READ | 0x20 | 0x2_0000_0000, writes: MEMORY_WRITE | 0x40 | 0x4_0000_0000 },
    Rule { side: Side::Copy, stages: ALL | 0x1000, reads: MEMORY_READ | 0x800, writes: MEMORY_WRITE | 0x1000 },
    Rule { side: Side::Counts, stages: ALL | 0x2, reads: MEMORY_READ | 0x1, writes: 0 },
    Rule { side: Side::Host, stages: 0x4000, reads: MEMORY_READ | 0x2000, writes: MEMORY_WRITE | 0x4000 },
];

fn bit(side: Side, writes: bool) -> u32 {
    1 << (side as u32 * 2 + writes as u32)
}

#[derive(Clone, Copy, Default)]
struct Range {
    buffer: u64,
    from: u64,
    bytes: u64,
}

enum Groups {
    Known([u32; 3]),
    At(u64, u64),
}
enum Step {
    Works { code: u64, set: u64, bound: HashMap<u32, Range>, pushed: [u8; PUSHED], groups: Groups },
    Orders([u64; 4]),
    Copies { from: Range, to: Range },
    Fills { to: Range, with: u32 },
}

type Pool = (u32, HashMap<u32, u32>);

#[derive(Default)]
struct List {
    code: u64,
    set: u64,
    bound: HashMap<u32, Range>,
    pushed: Option<[u8; PUSHED]>,
    steps: Vec<Step>,
}

#[derive(Clone, Copy)]
struct Spot {
    at: u64,
    bytes: u64,
    memory: u64,
}
struct Use {
    place: Spot,
    side: Side,
    writes: bool,
    unready: u32,
    kept: Vec<u8>,
}

#[derive(Default)]
struct State {
    real: HashMap<String, usize>,
    codes: HashMap<u64, Vec<u32>>,
    kernels: Vec<Vec<u32>>,
    sets: HashMap<u64, HashMap<u32, Range>>,
    layouts: HashMap<u64, HashMap<u32, u32>>,
    pools: HashMap<u64, Pool>,
    fresh_pools: HashMap<u64, Pool>,
    buffers: HashMap<u64, (u64, u64, u64)>,
    mapped: HashMap<u64, u64>,
    lists: HashMap<u64, List>,
    uses: Vec<Use>,
    has_zeros: bool,
}

static STATE: Mutex<Option<State>> = Mutex::new(None);

fn with<R>(f: impl FnOnce(&mut State) -> R) -> R {
    f(STATE.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_default())
}
fn wrong(what: &str) -> ! {
    eprintln!("the strict card: {what}");
    std::process::abort()
}
fn wrong_if(is: bool, what: &str) {
    if is {
        wrong(what)
    }
}
fn real(name: &str) -> usize {
    with(|s| s.real[name])
}
unsafe fn word(p: Place, at: usize) -> u32 {
    unsafe { p.add(at).cast::<u32>().read_unaligned() }
}
unsafe fn long(p: Place, at: usize) -> u64 {
    unsafe { p.add(at).cast::<u64>().read_unaligned() }
}

macro_rules! passed_on {
    ($name:literal, ($($a:expr),*) : ($($t:ty),*) -> $r:ty) => {
        unsafe { std::mem::transmute::<usize, unsafe extern "C" fn($($t),*) -> $r>(real($name))($($a),*) }
    };
}

unsafe extern "C" fn create_shader(device: u64, plan: Place, own: u64, out: *mut u64) -> i32 {
    let done = passed_on!("vkCreateShaderModule", (device, plan, own, out) : (u64, Place, u64, *mut u64) -> i32);
    if done == 0 {
        let (size, code) = unsafe { (long(plan, 24) as usize / 4, long(plan, 32) as *const u32) };
        let words = unsafe { std::slice::from_raw_parts(code, size) }.to_vec();
        with(|s| s.codes.insert(unsafe { *out }, words));
    }
    done
}
unsafe fn special_in(all: Place) -> Vec<(u32, u32)> {
    let (count, entries, bytes, data) = unsafe { (word(all, 0), long(all, 8) as Place, long(all, 16), long(all, 24) as Place) };
    let mut given: Vec<(u32, u32)> = vec![];
    for k in 0..count as usize {
        let (number, at, size) = unsafe { (word(entries, k * 16), word(entries, k * 16 + 4), long(entries, k * 16 + 8)) };
        wrong_if(size != 4 || at as u64 + size > bytes, "a special constant lies outside of what is given");
        wrong_if(given.iter().any(|g| g.0 == number), "a special constant is given twice");
        given.push((number, unsafe { word(data, at as usize) }));
    }
    given
}
unsafe extern "C" fn create_device(card: u64, plan: Place, own: u64, out: *mut u64) -> i32 {
    let done = passed_on!("vkCreateDevice", (card, plan, own, out) : (u64, Place, u64, *mut u64) -> i32);
    if done == 0 {
        let (count, names) = unsafe { (word(plan, 48) as usize, long(plan, 56) as Place) };
        let is_named = (0..count).any(|k| unsafe { CStr::from_ptr(long(names, k * 8) as *const c_char) }.to_bytes() == ZEROS.as_bytes());
        let (mut wish, mut is_wanted) = (unsafe { long(plan, 8) } as Place, false);
        while !wish.is_null() {
            is_wanted |= unsafe { word(wish, 0) == ZEROS_WANTED && word(wish, 20) != 0 };
            wish = unsafe { long(wish, 8) } as Place;
        }
        with(|s| s.has_zeros = is_named && is_wanted);
    }
    done
}
unsafe extern "C" fn create_kernels(_: u64, _: u64, count: u32, plans: Place, _: u64, out: *mut u64) -> i32 {
    for k in 0..count as usize {
        let (code, special) = unsafe { (long(plans, k * 96 + 48), long(plans, k * 96 + 64)) };
        let given = if special == 0 { vec![] } else { unsafe { special_in(special as Place) } };
        with(|s| {
            for (number, value) in &given {
                wrong_if(*number != ASKS_FOR_TEXELS, "a special constant that nobody knows");
                wrong_if(*value > 1, "a switch is 0 or 1");
                wrong_if(*value == 0 && !s.has_zeros, "a kernel rests on zeros beyond a picture, and the card was not asked for them");
            }
            s.kernels.push(strict::settled(&s.codes[&code], &given).unwrap_or_else(|e| wrong(&e)));
            unsafe { *out.add(k) = s.kernels.len() as u64 };
        });
    }
    0
}
unsafe extern "C" fn destroy_pipeline(device: u64, what: u64, own: u64) {
    if with(|s| what as usize > s.kernels.len()) {
        passed_on!("vkDestroyPipeline", (device, what, own) : (u64, u64, u64) -> ())
    }
}
unsafe extern "C" fn bind_memory(device: u64, buffer: u64, memory: u64, at: u64) -> i32 {
    with(|s| {
        let b = s.buffers.get_mut(&buffer).unwrap();
        (b.0, b.1) = (memory, at);
    });
    passed_on!("vkBindBufferMemory", (device, buffer, memory, at) : (u64, u64, u64, u64) -> i32)
}
unsafe extern "C" fn map_memory(device: u64, memory: u64, at: u64, size: u64, flags: u32, out: *mut u64) -> i32 {
    let done = passed_on!("vkMapMemory", (device, memory, at, size, flags, out) : (u64, u64, u64, u64, u32, *mut u64) -> i32);
    if done == 0 {
        with(|s| s.mapped.insert(memory, unsafe { *out } - at));
    }
    done
}
unsafe extern "C" fn free_memory(device: u64, memory: u64, own: u64) {
    with(|s| {
        s.uses.retain(|u| u.place.memory != memory);
        s.mapped.remove(&memory);
    });
    passed_on!("vkFreeMemory", (device, memory, own) : (u64, u64, u64) -> ())
}
unsafe extern "C" fn create_buffer(device: u64, plan: Place, own: u64, out: *mut u64) -> i32 {
    let done = passed_on!("vkCreateBuffer", (device, plan, own, out) : (u64, Place, u64, *mut u64) -> i32);
    if done == 0 {
        with(|s| s.buffers.insert(unsafe { *out }, (0, 0, unsafe { long(plan, 24) })));
    }
    done
}
unsafe extern "C" fn list_extensions(card: u64, layer: u64, count: *mut u32, out: *mut u8) -> i32 {
    let done = passed_on!("vkEnumerateDeviceExtensionProperties", (card, layer, count, out) : (u64, u64, *mut u32, *mut u8) -> i32);
    for (_, hidden) in HIDDEN.iter().filter(|h| !out.is_null() && std::env::var(h.0).is_ok()) {
        for k in 0..unsafe { *count } as usize {
            let name = unsafe { out.add(k * 260) };
            if unsafe { CStr::from_ptr(name.cast()) }.to_bytes() == hidden.as_bytes() {
                unsafe { *name = b'-' };
            }
        }
    }
    done
}
unsafe extern "C" fn create_layout(device: u64, plan: Place, own: u64, out: *mut u64) -> i32 {
    let done = passed_on!("vkCreateDescriptorSetLayout", (device, plan, own, out) : (u64, Place, u64, *mut u64) -> i32);
    if done == 0 {
        let (count, all) = unsafe { (word(plan, 20), long(plan, 24) as Place) };
        let mut kinds: HashMap<u32, u32> = HashMap::new();
        for k in 0..count as usize {
            let b = unsafe { all.add(k * 24) };
            *kinds.entry(unsafe { word(b, 4) }).or_default() += unsafe { word(b, 8) };
        }
        with(|s| s.layouts.insert(unsafe { *out }, kinds));
    }
    done
}
unsafe extern "C" fn create_pool(device: u64, plan: Place, own: u64, out: *mut u64) -> i32 {
    let done = passed_on!("vkCreateDescriptorPool", (device, plan, own, out) : (u64, Place, u64, *mut u64) -> i32);
    if done == 0 {
        let room = unsafe { room_in(plan) };
        with(|s| s.fresh_pools.insert(unsafe { *out }, room.clone()));
        with(|s| s.pools.insert(unsafe { *out }, room));
    }
    done
}
unsafe extern "C" fn reset_pool(device: u64, pool: u64, flags: u32) -> i32 {
    with(|s| s.pools.insert(pool, s.fresh_pools[&pool].clone()));
    passed_on!("vkResetDescriptorPool", (device, pool, flags) : (u64, u64, u32) -> i32)
}
unsafe fn room_in(plan: Place) -> Pool {
    let (sets, count, all) = unsafe { (word(plan, 20), word(plan, 24), long(plan, 32) as Place) };
    let mut kinds: HashMap<u32, u32> = HashMap::new();
    for k in 0..count as usize {
        *kinds.entry(unsafe { word(all, k * 8) }).or_default() += unsafe { word(all, k * 8 + 4) };
    }
    (sets, kinds)
}
unsafe extern "C" fn allocate_sets(device: u64, plan: Place, out: *mut u64) -> i32 {
    let (pool, count, all) = unsafe { (long(plan, 16), word(plan, 24), long(plan, 32) as Place) };
    let is_enough = with(|s| {
        let State { pools, layouts, .. } = s;
        let (sets, room) = pools.get_mut(&pool).unwrap();
        (0..count as usize).all(|k| {
            let kinds = &layouts[&unsafe { long(all, k * 8) }];
            let is_enough = *sets > 0 && kinds.iter().all(|(kind, n)| room.get(kind).is_some_and(|r| r >= n));
            if is_enough {
                *sets -= 1;
                kinds.iter().for_each(|(kind, n)| *room.get_mut(kind).unwrap() -= n);
            }
            is_enough
        })
    });
    wrong_if(!is_enough, "a pool of descriptors has no room for a set");
    passed_on!("vkAllocateDescriptorSets", (device, plan, out) : (u64, Place, *mut u64) -> i32)
}
unsafe fn named(count: u32, all: Place, mut to: impl FnMut(u64, u32, Range)) {
    for k in 0..count as usize {
        let w = unsafe { all.add(k * 64) };
        unsafe {
            if !matches!(word(w, 36), STORAGE_BUFFER | UNIFORM_BUFFER) {
                continue;
            }
            let infos = long(w, 48) as Place;
            for n in 0..word(w, 32) {
                let i = infos.add(n as usize * 24);
                to(long(w, 16), word(w, 24) + n, Range { buffer: long(i, 0), from: long(i, 8), bytes: long(i, 16) });
            }
        }
    }
}
unsafe extern "C" fn update_sets(device: u64, count: u32, all: Place, copies: u32, from: u64) {
    wrong_if(copies != 0, "copies of descriptors");
    with(|s| unsafe { named(count, all, |set, place, r| _ = s.sets.entry(set).or_default().insert(place, r)) });
    passed_on!("vkUpdateDescriptorSets", (device, count, all, copies, from) : (u64, u32, Place, u32, u64) -> ())
}
unsafe extern "C" fn push_set(list: u64, point: u32, layout: u64, set: u32, count: u32, all: Place) {
    if point == COMPUTE {
        with(|s| {
            let bound = &mut s.lists.get_mut(&list).unwrap().bound;
            unsafe { named(count, all, |_, place, r| _ = bound.insert(place, r)) }
        });
    }
    passed_on!("vkCmdPushDescriptorSetKHR", (list, point, layout, set, count, all) : (u64, u32, u64, u32, u32, Place) -> ())
}
unsafe extern "C" fn begin(list: u64, plan: Place) -> i32 {
    with(|s| s.lists.insert(list, List::default()));
    passed_on!("vkBeginCommandBuffer", (list, plan) : (u64, Place) -> i32)
}
unsafe extern "C" fn bind_pipeline(list: u64, point: u32, what: u64) {
    if point == COMPUTE {
        return with(|s| s.lists.get_mut(&list).unwrap().code = what);
    }
    passed_on!("vkCmdBindPipeline", (list, point, what) : (u64, u32, u64) -> ())
}
unsafe extern "C" fn bind_sets(list: u64, point: u32, layout: u64, first: u32, count: u32, sets: *const u64, moved: u32, by: u64) {
    if point == COMPUTE {
        if first != 0 || count != 1 || moved != 0 {
            wrong("more than one set of descriptors");
        }
        with(|s| s.lists.get_mut(&list).unwrap().set = unsafe { *sets });
    }
    passed_on!("vkCmdBindDescriptorSets", (list, point, layout, first, count, sets, moved, by) : (u64, u32, u64, u32, u32, *const u64, u32, u64) -> ())
}
unsafe extern "C" fn push(list: u64, layout: u64, stages: u32, at: u32, size: u32, from: Place) {
    with(|s| {
        let to = s.lists.get_mut(&list).unwrap().pushed.get_or_insert([0xab; PUSHED]);
        to[at as usize..][..size as usize].copy_from_slice(unsafe { std::slice::from_raw_parts(from, size as usize) });
    });
    passed_on!("vkCmdPushConstants", (list, layout, stages, at, size, from) : (u64, u64, u32, u32, u32, Place) -> ())
}
fn works(list: u64, groups: Groups) {
    with(|s| {
        let l = s.lists.get_mut(&list).unwrap();
        let step = Step::Works { code: l.code, set: l.set, bound: l.bound.clone(), pushed: l.pushed.unwrap_or([0xab; PUSHED]), groups };
        l.steps.push(step);
    });
}
unsafe extern "C" fn dispatch(list: u64, x: u32, y: u32, z: u32) {
    works(list, Groups::Known([x, y, z]))
}
unsafe extern "C" fn dispatch_counted(list: u64, buffer: u64, at: u64) {
    works(list, Groups::At(buffer, at))
}
unsafe extern "C" fn copy(list: u64, from: u64, to: u64, count: u32, parts: Place) {
    for k in 0..count as usize {
        let [a, b, bytes] = [0, 8, 16].map(|at| unsafe { long(parts, k * 24 + at) });
        let step = Step::Copies { from: Range { buffer: from, from: a, bytes }, to: Range { buffer: to, from: b, bytes } };
        with(|s| s.lists.get_mut(&list).unwrap().steps.push(step));
    }
}
unsafe extern "C" fn fill(list: u64, buffer: u64, from: u64, bytes: u64, with_what: u32) {
    with(|s| {
        let bytes = if bytes == u64::MAX { s.buffers[&buffer].2 - from & !3 } else { bytes };
        s.lists.get_mut(&list).unwrap().steps.push(Step::Fills { to: Range { buffer, from, bytes }, with: with_what });
    });
}
unsafe extern "C" fn order(list: u64, what: Place) {
    let (count, all) = unsafe { (word(what, 20), long(what, 24) as Place) };
    for k in 0..count as usize {
        let b = unsafe { all.add(k * 48) };
        let step = Step::Orders([16, 24, 32, 40].map(|at| unsafe { long(b, at) }));
        with(|s| s.lists.get_mut(&list).unwrap().steps.push(step));
    }
    passed_on!("vkCmdPipelineBarrier2", (list, what) : (u64, Place) -> ())
}
unsafe extern "C" fn submit(queue: u64, count: u32, plans: Place, fence: u64) -> i32 {
    with(give_back);
    for k in 0..count as usize {
        let p = unsafe { plans.add(k * 64) };
        let (n, lists) = unsafe { (word(p, 32), long(p, 40) as Place) };
        for i in 0..n as usize {
            let list = unsafe { long(lists.add(i * 32), 16) };
            let steps = with(|s| std::mem::take(&mut s.lists.get_mut(&list).unwrap().steps));
            steps.into_iter().for_each(done);
        }
    }
    let done = passed_on!("vkQueueSubmit2", (queue, count, plans, fence) : (u64, u32, Place, u64) -> i32);
    let idle = passed_on!("vkQueueWaitIdle", (queue) : (u64) -> i32);
    wrong_if(done != 0 || idle != 0, "the card does not end");
    with(take_away);
    done
}

unsafe fn seen(p: Spot) -> &'static mut [u8] {
    unsafe { std::slice::from_raw_parts_mut(p.at as *mut u8, p.bytes as usize) }
}
fn poison(at: u64) -> u8 {
    POISON.wrapping_mul(at as u32 >> 2 | 1).to_le_bytes()[at as usize & 3]
}

fn take_away(s: &mut State) {
    for u in s.uses.iter_mut().filter(|u| u.writes && u.unready & bit(Side::Host, false) != 0) {
        let now = unsafe { seen(u.place) };
        u.kept = now.to_vec();
        now.iter_mut().zip(u.place.at..).for_each(|(b, at)| *b = poison(at));
    }
}

fn give_back(s: &mut State) {
    for u in s.uses.iter_mut().rev().filter(|u| !u.kept.is_empty()) {
        let now = unsafe { seen(u.place) };
        let kept = std::mem::take(&mut u.kept);
        for ((now, kept), k) in now.chunks_mut(4).zip(kept.chunks(4)).zip(0u64..) {
            let at = u.place.at + k * 4;
            if now.iter().zip(at..).all(|(b, at)| *b == poison(at)) {
                now.copy_from_slice(kept);
            }
        }
    }
}

fn spot(s: &State, r: Range) -> Spot {
    let (memory, at, size) = s.buffers[&r.buffer];
    wrong_if(r.from + r.bytes > size, "a place outside of its buffer");
    Spot { at: s.mapped[&memory] + at + r.from, bytes: r.bytes, memory }
}

fn meet(a: Spot, b: Spot) -> bool {
    a.at < b.at + b.bytes && b.at < a.at + a.bytes
}

fn used(s: &mut State, place: Spot, side: Side, reads: bool, writes: bool, what: &str) {
    for u in s.uses.iter().filter(|u| meet(u.place, place)) {
        let asks = if reads && u.writes { bit(side, false) } else { 0 } | if writes { bit(side, true) } else { 0 };
        wrong_if(u.unready & asks != 0, &format!("no barrier stands between two uses of {what}"));
    }
    if writes {
        s.uses.retain(|u| u.place.at < place.at || u.place.at + u.place.bytes > place.at + place.bytes);
    }
}
fn note(s: &mut State, place: Spot, side: Side, writes: bool) {
    let all = [Side::Work, Side::Copy, Side::Counts, Side::Host];
    let unready = all.iter().map(|o| bit(*o, true) | if writes { bit(*o, false) } else { 0 }).fold(0, |a, b| a | b);
    if writes || !s.uses.iter().any(|u| !u.writes && u.side == side && u.unready == unready && (u.place.at, u.place.bytes) == (place.at, place.bytes)) {
        s.uses.push(Use { place, side, writes, unready, kept: vec![] });
    }
}

fn ordered(s: &mut State, [from, wrote, to, sees]: [u64; 4]) {
    for u in &mut s.uses {
        let own = RULES.iter().find(|r| r.side == u.side).unwrap();
        let is_own = own.stages & from != 0 && (!u.writes || own.writes & wrote != 0);
        let is_after = |r: &Rule| r.stages & from != 0 && r.side != Side::Host && u.unready & bit(r.side, !u.writes) == 0;
        if !is_own && !RULES.iter().any(is_after) {
            continue;
        }
        for r in RULES.iter().filter(|r| r.stages & to != 0) {
            if r.reads & sees != 0 {
                u.unready &= !bit(r.side, false);
            }
            u.unready &= !bit(r.side, true);
        }
    }
    let host = bit(Side::Host, false);
    s.uses.retain(|u| u.unready & if u.writes { !bit(Side::Host, true) } else { !(host | bit(Side::Host, true)) } != 0);
}

fn done(step: Step) {
    with(|s| match step {
        Step::Orders(all) => ordered(s, all),
        Step::Copies { from, to } => {
            let (from, to) = (spot(s, from), spot(s, to));
            wrong_if(meet(from, to), "a copy into itself");
            used(s, from, Side::Copy, true, false, "what is copied");
            used(s, to, Side::Copy, false, true, "where a copy goes");
            unsafe { seen(to).copy_from_slice(seen(from)) };
            note(s, from, Side::Copy, false);
            note(s, to, Side::Copy, true);
        }
        Step::Fills { to, with } => {
            let to = spot(s, to);
            used(s, to, Side::Copy, false, true, "what is filled");
            unsafe { seen(to) }.chunks_mut(4).for_each(|c| c.copy_from_slice(&with.to_le_bytes()));
            note(s, to, Side::Copy, true);
        }
        Step::Works { code, set, bound, pushed, groups } => {
            let groups = match groups {
                Groups::Known(all) => all,
                Groups::At(buffer, from) => {
                    let at = spot(s, Range { buffer, from, bytes: 12 });
                    used(s, at, Side::Counts, true, false, "a count of groups");
                    note(s, at, Side::Counts, false);
                    [0, 4, 8].map(|k| unsafe { word(at.at as Place, k) })
                }
            };
            let words = s.kernels[code as usize - 1].clone();
            let places = strict::places(&words);
            let set = if set == 0 { bound } else { s.sets.get(&set).cloned().unwrap_or_default() };
            let mut all: Vec<(Spot, bool)> = vec![];
            let mut buffers = vec![];
            for (place, writes) in &places {
                let Some(r) = set.get(place) else { wrong(&format!("nothing is bound at {place}")) };
                let at = spot(s, *r);
                if all.iter().any(|o| (o.1 || *writes) && meet(o.0, at)) {
                    wrong(&format!("the buffer at {place} is a part of another one, and one of them is changed"));
                }
                if *place != TROUBLE {
                    used(s, at, Side::Work, true, *writes, &format!("the buffer at {place}"));
                }
                all.push((at, *writes));
                buffers.push(strict::Buffer { place: *place, bytes: unsafe { seen(at) }.to_vec() });
            }
            wrong_if(groups[2] != 1, "groups in three directions");
            let width = std::env::var("LP_NATIVE_VECTOR_WIDTH").map_or(8, |bits| bits.parse::<u32>().unwrap() / 32);
            if let Err(e) = strict::run_near(&words, &pushed, &mut buffers, [groups[0], groups[1]], width) {
                if let Ok(to) = std::env::var("DREAM_KEEP_SHADERS") {
                    _ = std::fs::write(std::path::Path::new(&to).join("strict.spv"), words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>());
                }
                wrong(&e);
            }
            for ((at, writes), b) in all.into_iter().zip(buffers) {
                if b.place == TROUBLE && *unsafe { seen(at) } == b.bytes[..] {
                    continue;
                }
                if writes {
                    unsafe { seen(at) }.copy_from_slice(&b.bytes);
                }
                note(s, at, Side::Work, writes);
            }
        }
    });
}

#[unsafe(no_mangle)]
unsafe extern "C" fn vkGetInstanceProcAddr(instance: u64, name: *const c_char) -> usize {
    let called = unsafe { CStr::from_ptr(name) }.to_str().unwrap().to_string();
    let find = with(|s| {
        *s.real.entry("vkGetInstanceProcAddr".into()).or_insert_with(|| {
            let path = c"/usr/lib/x86_64-linux-gnu/libvulkan.so.1";
            let library = unsafe { dlopen(path.as_ptr(), 2) };
            if library.is_null() { 0 } else { unsafe { dlsym(library, c"vkGetInstanceProcAddr".as_ptr()) as usize } }
        })
    });
    if find == 0 {
        return 0;
    }
    let at = unsafe { std::mem::transmute::<usize, unsafe extern "C" fn(u64, *const c_char) -> usize>(find)(instance, name) };
    let own = match &called[..] {
        "vkCreateDevice" => create_device as *const () as usize,
        "vkCreateShaderModule" => create_shader as *const () as usize,
        "vkCreateComputePipelines" => create_kernels as *const () as usize,
        "vkDestroyPipeline" => destroy_pipeline as *const () as usize,
        "vkBindBufferMemory" => bind_memory as *const () as usize,
        "vkMapMemory" => map_memory as *const () as usize,
        "vkFreeMemory" => free_memory as *const () as usize,
        "vkCreateBuffer" => create_buffer as *const () as usize,
        "vkEnumerateDeviceExtensionProperties" => list_extensions as *const () as usize,
        "vkCreateDescriptorSetLayout" => create_layout as *const () as usize,
        "vkCreateDescriptorPool" => create_pool as *const () as usize,
        "vkResetDescriptorPool" => reset_pool as *const () as usize,
        "vkAllocateDescriptorSets" => allocate_sets as *const () as usize,
        "vkCmdPushDescriptorSetKHR" => push_set as *const () as usize,
        "vkCmdDispatchIndirect" => dispatch_counted as *const () as usize,
        "vkCmdCopyBuffer" => copy as *const () as usize,
        "vkCmdFillBuffer" => fill as *const () as usize,
        "vkUpdateDescriptorSets" => update_sets as *const () as usize,
        "vkBeginCommandBuffer" => begin as *const () as usize,
        "vkCmdBindPipeline" => bind_pipeline as *const () as usize,
        "vkCmdBindDescriptorSets" => bind_sets as *const () as usize,
        "vkCmdPushConstants" => push as *const () as usize,
        "vkCmdDispatch" => dispatch as *const () as usize,
        "vkCmdPipelineBarrier2" => order as *const () as usize,
        "vkQueueSubmit2" => submit as *const () as usize,
        _ => return at,
    };
    if at == 0 {
        return 0;
    }
    let idle = unsafe { std::mem::transmute::<usize, unsafe extern "C" fn(u64, *const c_char) -> usize>(find)(instance, c"vkQueueWaitIdle".as_ptr()) };
    with(|s| {
        s.real.insert(called, at);
        s.real.insert("vkQueueWaitIdle".into(), idle);
    });
    own
}
