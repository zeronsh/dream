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
const COMPUTE: u32 = 1;
const PUSHED: usize = 128;
const WRITES: u64 = 0x1_0000;
const READS: u64 = 0x8000;
const HOST: u64 = 0x4000;
const HOST_READS: u64 = 0x2000;
const ALL: u64 = 0x1_0000;

#[derive(Clone, Copy, Default)]
struct Range {
    buffer: u64,
    from: u64,
    bytes: u64,
}

enum Step {
    Works { code: u64, set: u64, pushed: [u8; PUSHED], groups: [u32; 3] },
    Orders { before: bool, host: bool },
}

#[derive(Default)]
struct List {
    code: u64,
    set: u64,
    pushed: Option<[u8; PUSHED]>,
    steps: Vec<Step>,
}

#[derive(Default)]
struct State {
    real: HashMap<String, usize>,
    codes: HashMap<u64, Vec<u32>>,
    kernels: Vec<Vec<u32>>,
    sets: HashMap<u64, HashMap<u32, Range>>,
    buffers: HashMap<u64, (u64, u64)>,
    mapped: HashMap<u64, u64>,
    lists: HashMap<u64, List>,
    written: Vec<(u64, u64)>,
    read: Vec<(u64, u64)>,
    unseen: Vec<(u64, u64)>,
}

static STATE: Mutex<Option<State>> = Mutex::new(None);

fn with<R>(f: impl FnOnce(&mut State) -> R) -> R {
    f(STATE.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert_default())
}
fn wrong(what: &str) -> ! {
    eprintln!("the strict card: {what}");
    std::process::abort()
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
unsafe extern "C" fn create_kernels(_: u64, _: u64, count: u32, plans: Place, _: u64, out: *mut u64) -> i32 {
    for k in 0..count as usize {
        let (code, special) = unsafe { (long(plans, k * 96 + 48), long(plans, k * 96 + 64)) };
        if special != 0 {
            wrong("a kernel with special constants");
        }
        with(|s| {
            s.kernels.push(s.codes[&code].clone());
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
    with(|s| s.buffers.insert(buffer, (memory, at)));
    passed_on!("vkBindBufferMemory", (device, buffer, memory, at) : (u64, u64, u64, u64) -> i32)
}
unsafe extern "C" fn map_memory(device: u64, memory: u64, at: u64, size: u64, flags: u32, out: *mut u64) -> i32 {
    let done = passed_on!("vkMapMemory", (device, memory, at, size, flags, out) : (u64, u64, u64, u64, u32, *mut u64) -> i32);
    if done == 0 {
        with(|s| s.mapped.insert(memory, unsafe { *out } - at));
    }
    done
}
unsafe extern "C" fn update_sets(device: u64, count: u32, all: Place, copies: u32, from: u64) {
    if copies != 0 {
        wrong("copies of descriptors");
    }
    for k in 0..count as usize {
        let w = unsafe { all.add(k * 64) };
        unsafe {
            if word(w, 36) != STORAGE_BUFFER {
                continue;
            }
            let infos = long(w, 48) as Place;
            for n in 0..word(w, 32) {
                let i = infos.add(n as usize * 24);
                let range = Range { buffer: long(i, 0), from: long(i, 8), bytes: long(i, 16) };
                with(|s| s.sets.entry(long(w, 16)).or_default().insert(word(w, 24) + n, range));
            }
        }
    }
    passed_on!("vkUpdateDescriptorSets", (device, count, all, copies, from) : (u64, u32, Place, u32, u64) -> ())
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
unsafe extern "C" fn dispatch(list: u64, x: u32, y: u32, z: u32) {
    with(|s| {
        let l = s.lists.get_mut(&list).unwrap();
        let step = Step::Works { code: l.code, set: l.set, pushed: l.pushed.unwrap_or([0xab; PUSHED]), groups: [x, y, z] };
        l.steps.push(step);
    });
}
unsafe extern "C" fn order(list: u64, what: Place) {
    let (count, all) = unsafe { (word(what, 20), long(what, 24) as Place) };
    for k in 0..count as usize {
        let b = unsafe { all.add(k * 48) };
        let [from, wrote, to, sees] = [16, 24, 32, 40].map(|at| unsafe { long(b, at) });
        if from & ALL != 0 && wrote & WRITES != 0 {
            let step = Step::Orders { before: to & ALL != 0 && sees & WRITES != 0 && sees & READS != 0, host: to & HOST != 0 && sees & HOST_READS != 0 };
            with(|s| s.lists.get_mut(&list).unwrap().steps.push(step));
        }
    }
    passed_on!("vkCmdPipelineBarrier2", (list, what) : (u64, Place) -> ())
}
unsafe extern "C" fn submit(queue: u64, count: u32, plans: Place, fence: u64) -> i32 {
    for k in 0..count as usize {
        let p = unsafe { plans.add(k * 64) };
        let (n, lists) = unsafe { (word(p, 32), long(p, 40) as Place) };
        for i in 0..n as usize {
            let list = unsafe { long(lists.add(i * 32), 16) };
            let steps = with(|s| std::mem::take(&mut s.lists.get_mut(&list).unwrap().steps));
            steps.into_iter().for_each(done);
        }
    }
    if with(|s| !s.unseen.is_empty()) {
        wrong("what a shader wrote is never made visible to the processor");
    }
    passed_on!("vkQueueSubmit2", (queue, count, plans, fence) : (u64, u32, Place, u64) -> i32)
}

fn meet(a: &[(u64, u64)], b: (u64, u64)) -> bool {
    a.iter().any(|r| r.0 < b.0 + b.1 && b.0 < r.0 + r.1)
}

fn done(step: Step) {
    with(|s| match step {
        Step::Orders { before, host } => {
            if before {
                s.written.clear();
                s.read.clear();
            }
            if host {
                s.unseen.clear();
            }
        }
        Step::Works { code, set, pushed, groups } => {
            let words = &s.kernels[code as usize - 1];
            let places = strict::places(words);
            let none = HashMap::new();
            let set = s.sets.get(&set).unwrap_or(&none);
            let mut all: Vec<(u64, u64, bool)> = vec![];
            let mut buffers = vec![];
            for (place, writes) in &places {
                let Some(r) = set.get(place) else { wrong(&format!("nothing is bound at {place}")) };
                let (memory, at) = s.buffers[&r.buffer];
                let at = s.mapped[&memory] + at + r.from;
                if all.iter().any(|o| (o.2 || *writes) && meet(&[(o.0, o.1)], (at, r.bytes))) {
                    wrong(&format!("the buffer at {place} is a part of another one, and one of them is changed"));
                }
                if meet(&s.written, (at, r.bytes)) || *writes && meet(&s.read, (at, r.bytes)) {
                    wrong(&format!("no barrier stands between two kernels that use the buffer at {place}"));
                }
                all.push((at, r.bytes, *writes));
                buffers.push(strict::Buffer { place: *place, bytes: unsafe { std::slice::from_raw_parts(at as Place, r.bytes as usize) }.to_vec() });
            }
            if groups[2] != 1 {
                wrong("groups in three directions");
            }
            if let Err(e) = strict::run(words, &pushed, &mut buffers, [groups[0], groups[1]]) {
                if let Ok(to) = std::env::var("DREAM_KEEP_SHADERS") {
                    _ = std::fs::write(std::path::Path::new(&to).join("strict.spv"), words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>());
                }
                wrong(&e);
            }
            for ((at, bytes, writes), b) in all.into_iter().zip(buffers) {
                if writes {
                    unsafe { std::ptr::copy_nonoverlapping(b.bytes.as_ptr(), at as *mut u8, bytes as usize) };
                    s.written.push((at, bytes));
                    s.unseen.push((at, bytes));
                } else {
                    s.read.push((at, bytes));
                }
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
        "vkCreateShaderModule" => create_shader as *const () as usize,
        "vkCreateComputePipelines" => create_kernels as *const () as usize,
        "vkDestroyPipeline" => destroy_pipeline as *const () as usize,
        "vkBindBufferMemory" => bind_memory as *const () as usize,
        "vkMapMemory" => map_memory as *const () as usize,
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
    with(|s| s.real.insert(called, at));
    own
}
