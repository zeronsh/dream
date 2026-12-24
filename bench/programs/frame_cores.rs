use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicPtr, AtomicU32, AtomicUsize, Ordering::*};
use std::thread::Thread;
use std::time::Instant;

const AGENTS: usize = 1 << 17;
const CHUNK: usize = 512;
const CHUNKS: usize = AGENTS / CHUNK;
const SIDE: usize = 256;
const CELLS: usize = SIDE * SIDE;
const EDGE: f32 = 255.99;
const FINE: f32 = 4096.0;
const SPINS: usize = 2000;

#[repr(align(128))]
struct Apart<T>(T);

struct Pool {
    work: AtomicPtr<&'static (dyn Fn(usize) + Sync)>,
    round: Apart<AtomicU32>,
    next: Apart<AtomicUsize>,
    busy: Apart<AtomicUsize>,
    helpers: Vec<Thread>,
    main: Thread,
}

fn wait_while(still: impl Fn() -> bool) {
    for _ in 0..SPINS {
        if !still() {
            return;
        }
        std::hint::spin_loop();
    }
    while still() {
        std::thread::park();
    }
}

impl Pool {
    fn start() -> &'static mut Pool {
        let others = std::thread::available_parallelism().map_or(1, |n| n.get()) - 1;
        let pool = Box::leak(Box::new(Pool {
            work: AtomicPtr::new(std::ptr::null_mut()),
            round: Apart(AtomicU32::new(0)),
            next: Apart(AtomicUsize::new(0)),
            busy: Apart(AtomicUsize::new(0)),
            helpers: Vec::with_capacity(others),
            main: std::thread::current(),
        }));
        let address = pool as *const Pool as usize;
        for _ in 0..others {
            let helper = std::thread::spawn(move || {
                let mut seen = 0;
                loop {
                    let round = unsafe { &(*(address as *const Pool)).round.0 };
                    wait_while(|| round.load(Acquire) == seen);
                    seen += 1;
                    let pool = unsafe { &*(address as *const Pool) };
                    pool.take_part();
                    let main = pool.main.clone();
                    if pool.busy.0.fetch_sub(1, AcqRel) == 1 {
                        main.unpark();
                    }
                }
            });
            pool.helpers.push(helper.thread().clone());
        }
        pool
    }

    fn take_part(&self) {
        let work = unsafe { *self.work.load(Relaxed) };
        loop {
            let k = self.next.0.fetch_add(1, Relaxed);
            if k >= CHUNKS {
                return;
            }
            work(k);
        }
    }

    fn everywhere(&self, work: &(dyn Fn(usize) + Sync)) {
        let mut held: &'static (dyn Fn(usize) + Sync) = unsafe { std::mem::transmute(work) };
        self.work.store(&mut held, Relaxed);
        self.next.0.store(0, Relaxed);
        self.busy.0.store(self.helpers.len(), Relaxed);
        self.round.0.fetch_add(1, Release);
        for helper in &self.helpers {
            helper.unpark();
        }
        self.take_part();
        wait_while(|| self.busy.0.load(Acquire) != 0);
    }
}

struct Shared<T>(UnsafeCell<Vec<T>>);

unsafe impl<T: Sync + Send> Sync for Shared<T> {}

impl<T: Clone> Shared<T> {
    fn new(len: usize, value: T) -> Self {
        Shared(UnsafeCell::new(vec![value; len]))
    }
    unsafe fn at(&self, i: usize) -> &mut T {
        unsafe { &mut *(*self.0.get()).as_mut_ptr().add(i) }
    }
    unsafe fn all(&self) -> &[T] {
        unsafe { &*self.0.get() }
    }
}

#[derive(Clone)]
struct Chunk {
    x: [f32; CHUNK],
    y: [f32; CHUNK],
    vx: [f32; CHUNK],
    vy: [f32; CHUNK],
    cell: [u32; CHUNK],
    list: [u32; CHUNK],
    seen: usize,
    out: usize,
}

#[derive(Clone, Copy)]
struct Camera {
    left: f32,
    right: f32,
    low: f32,
    high: f32,
}

struct World {
    chunks: Shared<Chunk>,
    counts: Vec<AtomicU32>,
    starts: Vec<u32>,
    grid_x: Shared<f32>,
    grid_y: Shared<f32>,
    drawn: Shared<u32>,
    count: usize,
}

fn setup() -> World {
    let mut seed = 12345u32;
    let mut next = || {
        seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
        (seed >> 8) as f32 / 16777216.0
    };
    let empty = Chunk { x: [0.0; CHUNK], y: [0.0; CHUNK], vx: [0.0; CHUNK], vy: [0.0; CHUNK], cell: [0; CHUNK], list: [0; CHUNK], seen: 0, out: 0 };
    let mut chunks = vec![empty; CHUNKS];
    for c in &mut chunks {
        for i in 0..CHUNK {
            c.x[i] = next() * EDGE;
            c.y[i] = next() * EDGE;
            c.vx[i] = next() * 2.0 - 1.0;
            c.vy[i] = next() * 2.0 - 1.0;
        }
    }
    World {
        chunks: Shared(UnsafeCell::new(chunks)),
        counts: (0..CELLS).map(|_| AtomicU32::new(0)).collect(),
        starts: vec![0; CELLS + 1],
        grid_x: Shared::new(AGENTS, 0.0),
        grid_y: Shared::new(AGENTS, 0.0),
        drawn: Shared::new(AGENTS, 0),
        count: 0,
    }
}

fn count_cells(c: &mut Chunk, counts: &[AtomicU32]) {
    for i in 0..CHUNK {
        c.cell[i] = c.y[i] as u32 * SIDE as u32 + c.x[i] as u32;
    }
    for cell in &c.cell {
        counts[*cell as usize].fetch_add(1, Relaxed);
    }
}

fn lay_out(counts: &mut [AtomicU32], starts: &mut [u32]) {
    let mut sum = 0;
    for (count, start) in counts.iter_mut().zip(starts.iter_mut()) {
        let n = *count.get_mut();
        *start = sum;
        *count.get_mut() = sum;
        sum += n;
    }
    starts[CELLS] = sum;
}

fn push_from(starts: &[u32], gx: &[f32], gy: &[f32], x: f32, y: f32, cell: usize) -> (f32, f32) {
    let (row, column) = (cell / SIDE, cell % SIDE);
    let (left, right) = (column.max(1) - 1, (column + 1).min(SIDE - 1));
    let (mut fx, mut fy) = (0i32, 0i32);
    for r in row.max(1) - 1..=(row + 1).min(SIDE - 1) {
        let (from, to) = (starts[r * SIDE + left] as usize, starts[r * SIDE + right + 1] as usize);
        for (px, py) in gx[from..to].iter().zip(&gy[from..to]) {
            let (dx, dy) = (x - px, y - py);
            let d2 = dx * dx + dy * dy;
            if d2 < 1.0 {
                let w = (1.0 - d2) * FINE;
                unsafe {
                    fx = fx.wrapping_add((dx * w).to_int_unchecked::<i32>());
                    fy = fy.wrapping_add((dy * w).to_int_unchecked::<i32>());
                }
            }
        }
    }
    (fx as f32 / FINE, fy as f32 / FINE)
}

fn think(c: &mut Chunk, first: usize, starts: &[u32], gx: &[f32], gy: &[f32], camera: Camera, dt: f32) {
    let mut seen = 0;
    for i in 0..CHUNK {
        let (x, y) = (c.x[i], c.y[i]);
        let (fx, fy) = push_from(starts, gx, gy, x, y, c.cell[i] as usize);
        let vx = c.vx[i] * 0.99 + (fx * 8.0 + (128.0 - x) * 0.01) * dt;
        let vy = c.vy[i] * 0.99 + (fy * 8.0 + (128.0 - y) * 0.01) * dt;
        let nx = (x + vx * dt).max(0.0).min(EDGE);
        let ny = (y + vy * dt).max(0.0).min(EDGE);
        c.vx[i] = vx;
        c.vy[i] = vy;
        c.x[i] = nx;
        c.y[i] = ny;
        if nx > camera.left && nx < camera.right && ny > camera.low && ny < camera.high {
            c.list[seen] = (first + i) as u32;
            seen += 1;
        }
    }
    c.seen = seen;
}

fn frame(w: &mut World, pool: &Pool, number: usize) {
    for count in &mut w.counts {
        *count.get_mut() = 0;
    }
    pool.everywhere(&|k| count_cells(unsafe { w.chunks.at(k) }, &w.counts));
    lay_out(&mut w.counts, &mut w.starts);
    pool.everywhere(&|k| {
        let c = &unsafe { w.chunks.all() }[k];
        for i in 0..CHUNK {
            let slot = w.counts[c.cell[i] as usize].fetch_add(1, Relaxed) as usize;
            unsafe {
                *w.grid_x.at(slot) = c.x[i];
                *w.grid_y.at(slot) = c.y[i];
            }
        }
    });
    let at = (number % 100) as f32;
    let camera = Camera { left: at, right: at + 160.0, low: 50.0, high: 140.0 };
    pool.everywhere(&|k| unsafe { think(w.chunks.at(k), k * CHUNK, &w.starts, w.grid_x.all(), w.grid_y.all(), camera, 0.016) });
    let mut out = 0;
    for c in w.chunks.0.get_mut() {
        c.out = out;
        out += c.seen;
    }
    w.count = out;
    pool.everywhere(&|k| unsafe {
        let c = &w.chunks.all()[k];
        std::ptr::copy_nonoverlapping(c.list.as_ptr(), w.drawn.at(c.out), c.seen);
    });
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).and_then(|a| a.parse().ok()).unwrap_or(10);
    let mut w = setup();
    let pool = Pool::start();
    let (mut total, mut worst) = (0, 0);
    for number in 0..frames {
        let start = Instant::now();
        frame(&mut w, pool, number);
        let spent = start.elapsed().as_nanos();
        if number > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let mut sum = 0u64;
    for c in w.chunks.0.get_mut() {
        for i in 0..CHUNK {
            sum = sum.wrapping_mul(31).wrapping_add(c.x[i].to_bits() as u64);
            sum = sum.wrapping_mul(31).wrapping_add(c.y[i].to_bits() as u64);
        }
    }
    for id in &w.drawn.0.get_mut()[..w.count] {
        sum = sum.wrapping_mul(31).wrapping_add(*id as u64);
    }
    println!("{} drawn\n{sum:016x}", w.count);
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", total / (frames as u128 - 1).max(1));
    }
}
