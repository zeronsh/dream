#[path = "../../tests/common/mod.rs"]
mod common;

use dream_cpu::Cpu;
use dream_fast::jit::Jit;
use dream_interp::rng::Rng;
use dream_ir::parse::parse_module;
use std::ffi::{CString, c_char, c_int, c_void};
use std::hint::black_box;
use std::mem::transmute;
use std::time::{Duration, Instant};

unsafe extern "C" {
    fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
}

type P = *const u8;
type Run = Box<dyn Fn(usize, bool) -> (f64, u64)>;

fn digest<T>(v: &[T]) -> u64 {
    let bytes = unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, size_of_val(v)) };
    bytes.iter().fold(7, |h, b| (h ^ *b as u64).wrapping_mul(0x100000001b3))
}
fn at<T>(v: &[T]) -> P {
    v.as_ptr() as P
}

macro_rules! call {
    ($f:expr, ($($t:ty),*) -> $r:ty, $($a:expr),*) => { unsafe { transmute::<usize, extern "C" fn($($t),*) -> $r>($f)($($a),*) } };
}

struct Kernel {
    name: &'static str,
    run: Run,
}

fn kernel(name: &'static str, run: impl Fn(usize) -> u64 + 'static) -> Kernel {
    changing(name, vec![0u8], move |f, _| run(f))
}
fn changing<T: Clone + 'static>(name: &'static str, original: Vec<T>, run: impl Fn(usize, &mut [T]) -> u64 + 'static) -> Kernel {
    let run = move |f, check| {
        let mut v = original.clone();
        let t = Instant::now();
        let r = black_box(run(f, &mut v));
        let ns = t.elapsed().as_nanos() as f64;
        (ns, if check { digest(&v) ^ r } else { 0 })
    };
    Kernel { name, run: Box::new(run) }
}

fn kernels() -> Vec<Kernel> {
    let mut r = Rng::new(5);
    const N: usize = 4096;
    const MANY: usize = 1 << 17;
    let ints: Vec<i32> = (0..N).map(|_| r.below(2000) as i32 - 1000).collect();
    let longs: Vec<i64> = (0..N).map(|_| r.next() as i64 >> 8).collect();
    let doubles: Vec<f64> = (0..N).map(|_| r.below(1000) as f64 / 64.0).collect();
    let floats: Vec<f32> = (0..N).map(|_| r.below(1000) as f32 / 64.0).collect();
    let text: Vec<u8> = (0..N).map(|_| if r.chance(3) { b'\n' } else { 32 + r.below(90) as u8 }).collect();
    let sorted: Vec<i64> = {
        let mut v = longs.clone();
        v.sort();
        v
    };
    let bodies: Vec<f64> = (0..35).map(|_| r.below(1000) as f64 / 100.0 + 0.5).collect();
    let words: Vec<u32> = (0..N).map(|_| r.next() as u32).collect();
    let utf8: Vec<u8> = {
        let mut s = String::new();
        while s.len() < MANY {
            s.push(r.pick(&['a', 'b', 'é', '漢', '🦀', 'z']));
        }
        s.into_bytes()
    };
    let json: Vec<u8> = {
        let mut s = String::new();
        while s.len() < MANY {
            s += r.pick(&["{\"name\": \"value\", ", "[1, 2.5, -300],\n  ", "\"es\\\"caped\": true, ", "\"k\": 123456}, "]);
        }
        s.into_bytes()
    };
    let mask = 1023usize;
    let (mut keys, mut values) = (vec![0u64; mask + 1], vec![0u64; mask + 1]);
    let queries: Vec<u64> = (0..MANY).map(|_| r.below(1000) as u64 + 1).collect();
    for k in (1..=1000u64).step_by(2) {
        let mut h = k.wrapping_mul(0x9E3779B97F4A7C15) as usize >> 32 & mask;
        while keys[h] != 0 {
            h = (h + 1) & mask;
        }
        (keys[h], values[h]) = (k, k * 3);
    }
    let mut order: Vec<usize> = (0..N).collect();
    for i in (1..N).rev() {
        order.swap(i, r.below(i + 1));
    }
    let mut next = vec![-1i64; N];
    order.windows(2).for_each(|w| next[w[0]] = w[1] as i64);
    let head = order[0] as i64;
    let program: Vec<u8> = vec![0, 0, 2, 7, 4, 5, 3, 9, 6, 6, 0, 1, 5, 7, 9];
    let n = N as i64;
    let many: Vec<i64> = (0..MANY).map(|_| r.next() as i64 >> 8).collect();
    let letters: Vec<u8> = (0..1000).map(|_| r.below(4) as u8).collect();
    let small = 2000;
    let (l1, l2, l3, l4) = (many[..small].to_vec(), longs.clone(), longs.clone(), many.clone());
    let (d1, i1, t1, t2, t3) = (doubles.clone(), ints.clone(), text.clone(), text.clone(), text.clone());
    let (f1, f2, w1, w2, w3, t4) = (floats.clone(), floats.clone(), words.clone(), words.clone(), words.clone(), text.clone());
    let (m1, s1, u1) = (doubles.clone(), sorted.clone(), many.iter().map(|x| *x as u64 >> 20 | 1).collect::<Vec<u64>>());
    vec![
        kernel("dot_i32", move |f| call!(f, (P, P, i64) -> u64, at(&i1), at(&i1[1..]), n - 1)),
        kernel("dot_f64", move |f| call!(f, (P, P, i64) -> f64, at(&d1), at(&d1[1..]), n - 1).to_bits()),
        changing("saxpy", floats, move |f, y| call!(f, (P, P, i64, f32) -> u8, at(y), at(&f1), n, 0.5) as u64 & 0),
        changing("prefix_sum", longs.clone(), move |f, y| call!(f, (P, P, i64) -> u8, at(y), at(&l2), n) as u64 & 0),
        kernel("find_byte", move |f| call!(f, (P, i64, u8) -> u64, at(&t1), n, 200)),
        kernel("count_lines", move |f| call!(f, (P, i64) -> u64, at(&t2), n)),
        kernel("fnv1a", move |f| call!(f, (P, i64) -> u64, at(&t3), n)),
        kernel("xxhash", move |f| call!(f, (P, i64) -> u64, at(&l3), n)),
        changing("nbody", bodies, |f, b| call!(f, (P, i64, i64) -> u8, at(b), 5, 200) as u64 & 0),
        kernel("mandelbrot", |f| call!(f, (i64, i64, i64) -> u64, 40, 30, 200)),
        changing("insertion_sort", l1, move |f, a| call!(f, (P, i64) -> u8, at(a), small as i64) as u64 & 0),
        changing("partition", many.clone(), move |f, a| call!(f, (P, i64, i64) -> u64, at(a), MANY as i64, 0)),
        changing("heap_sort", many[..1 << 14].to_vec(), move |f, a| call!(f, (P, i64) -> u8, at(a), 1 << 14) as u64 & 0),
        changing("matmul", vec![0f64; 1024], move |f, c| call!(f, (P, P, P, i64) -> u8, at(c), at(&m1), at(&m1[1024..]), 32) as u64 & 0),
        kernel("binary_search", move |f| call!(f, (P, i64, P, i64) -> u64, at(&s1), n, at(&l4), 50000)),
        kernel("collatz", |f| call!(f, (i64) -> u64, 1000)),
        kernel("gcd_sum", move |f| call!(f, (P, i64) -> u64, at(&u1), 5000)),
        kernel("fib", |f| call!(f, (i64) -> u64, 22)),
        kernel("crc32", move |f| call!(f, (P, P, i64) -> u64, at(&w1), at(&t4), n) & 0xffff_ffff),
        changing("chacha", vec![0u32; 1024], move |f, o| call!(f, (P, P, i64) -> u8, at(o), at(&w2), 64) as u64 & 0),
        changing("sha256", vec![1u32; 8], move |f, s| call!(f, (P, P, P, i64) -> u8, at(s), at(&w3), at(&w3[1000..]), 60) as u64 & 0),
        kernel("utf8_length", move |f| call!(f, (P, i64) -> u64, at(&utf8), utf8.len() as i64)),
        kernel("interpret", move |f| call!(f, (P, P, i64) -> u64, at(&program), at(&vec![0i64; 64]), 400)),
        kernel("hash_lookup", move |f| call!(f, (P, P, u64, P, i64) -> u64, at(&keys), at(&values), mask as u64, at(&queries), MANY as i64)),
        kernel("list_sum", move |f| call!(f, (P, P, i64) -> u64, at(&next), at(&longs), head)),
        kernel("levenshtein", move |f| call!(f, (P, i64, P, i64, P) -> u64, at(&letters), 500, at(&letters[500..]), 500, at(&vec![0i32; 600]))),
        changing("sieve", vec![0u8; 20000], |f, a| call!(f, (P, i64) -> u64, at(a), 20000)),
        changing("blur", vec![0f32; N], move |f, o| call!(f, (P, P, i64, i64) -> u8, at(o), at(&f2), 64, 64) as u64 & 0),
        kernel("json_tokens", move |f| call!(f, (P, i64) -> u64, at(&json), json.len() as i64)),
    ]
}

fn fastest(run: &Run, functions: &[usize], budget: Duration) -> Vec<f64> {
    let mut best = vec![f64::MAX; functions.len()];
    let start = Instant::now();
    while start.elapsed() < budget {
        for (f, b) in functions.iter().zip(&mut best) {
            for _ in 0..4 {
                *b = b.min(run(*f, false).0);
            }
        }
    }
    best
}

pub fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let cpu = Cpu::named(&std::env::var("DREAM_CPU").unwrap_or("native".into())).expect("DREAM_CPU names a known CPU");
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/kernels");
    let mut m = parse_module(&std::fs::read_to_string(format!("{dir}/kernels.ir")).unwrap()).unwrap();
    dream_opt::optimize(&mut m, &dream_opt::Opts::default());
    dream_ir::verify::module(&m).unwrap();
    let code = common::compile_all(&m, cpu, 0);
    let jit = Jit::link(&m, &code);
    let library = std::env::temp_dir().join(format!("dream-kernels-{}.so", std::process::id()));
    let ok = std::process::Command::new("clang").args(["-O3", "-shared", "-fPIC", "-fno-math-errno"]).arg(format!("-march={}", cpu.name)).arg("-o").arg(&library).arg(format!("{dir}/kernels.c")).status().unwrap();
    assert!(ok.success());
    let handle = unsafe { dlopen(CString::new(library.to_str().unwrap()).unwrap().as_ptr(), 2) };
    assert!(!handle.is_null());
    std::fs::remove_file(&library).unwrap();
    println!("{:16} {:>9} {:>9} {:>6}  bytes", "kernel", "clang ns", "dream ns", "ratio");
    let (mut product, mut n) = (1.0, 0);
    for k in kernels() {
        if !args.is_empty() && !args.iter().any(|a| k.name.contains(a.as_str())) {
            continue;
        }
        let id = m.find(k.name).unwrap();
        let theirs = unsafe { dlsym(handle, CString::new(k.name).unwrap().as_ptr()) } as usize;
        let ours = jit.address(id) as usize;
        let (a, b) = ((k.run)(theirs, true).1, (k.run)(ours, true).1);
        assert_eq!(a, b, "{} computes something else", k.name);
        let t = fastest(&k.run, &[theirs, ours], Duration::from_millis(500));
        product *= t[1] / t[0];
        n += 1;
        println!("{:16} {:9.0} {:9.0} {:6.2}  {}", k.name, t[0], t[1], t[1] / t[0], code[id.0 as usize].as_ref().unwrap().bytes.len());
    }
    println!("geometric mean {:.3}", f64::powf(product, 1.0 / n as f64));
}
