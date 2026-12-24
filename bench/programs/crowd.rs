use std::arch::x86_64::*;
use std::time::Instant;

const COUNT: usize = 20000;
const SIDE: usize = 80;
const STRIDE: usize = SIDE + 2;
const CELLS: usize = STRIDE * STRIDE;
const LANES: usize = 8;
const WORLD: f32 = 320.0;
const EDGE: f32 = 319.9;
const SIGHT: f32 = 4.0;
const SPACE: f32 = 1.5;
const BODY: f32 = 0.8;
const AHEAD: f32 = 1.5;

struct Agents {
    x: Vec<f32>,
    y: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    gx: Vec<f32>,
    gy: Vec<f32>,
    pace: Vec<f32>,
}

struct Grid {
    starts: Vec<u32>,
    cell_of: Vec<u32>,
}

struct Random(u64);

impl Random {
    fn draw(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn between(&mut self, low: f32, up: f32) -> f32 {
        low + (up - low) * ((self.draw() >> 40) as f32 / 16777216.0)
    }
}

impl Agents {
    fn new() -> Agents {
        let padded = || vec![0.0; COUNT + LANES];
        let exact = || vec![0.0; COUNT];
        Agents { x: padded(), y: padded(), vx: padded(), vy: padded(), gx: exact(), gy: exact(), pace: exact() }
    }
}

impl Grid {
    fn fill(&mut self, from: &Agents, to: &mut Agents) {
        self.starts.fill(0);
        for ((cell, &x), &y) in self.cell_of.iter_mut().zip(&from.x).zip(&from.y) {
            *cell = ((y * 0.25) as i32 + 1) as u32 * STRIDE as u32 + ((x * 0.25) as i32 + 1) as u32;
        }
        for &cell in &self.cell_of {
            self.starts[cell as usize + 2] += 1;
        }
        let mut sum = 0;
        for start in &mut self.starts {
            sum += *start;
            *start = sum;
        }
        for (i, &cell) in self.cell_of.iter().enumerate() {
            let start = &mut self.starts[cell as usize + 1];
            let k = *start as usize;
            *start += 1;
            to.x[k] = from.x[i];
            to.y[k] = from.y[i];
            to.vx[k] = from.vx[i];
            to.vy[k] = from.vy[i];
            to.gx[k] = from.gx[i];
            to.gy[k] = from.gy[i];
            to.pace[k] = from.pace[i];
        }
    }
}

#[inline(always)]
fn load(xs: &[f32], at: usize) -> __m256 {
    let xs = &xs[at..at + LANES];
    unsafe { _mm256_loadu_ps(xs.as_ptr()) }
}

#[inline(always)]
fn sum(v: __m256) -> f32 {
    unsafe {
        let half = _mm_add_ps(_mm256_castps256_ps128(v), _mm256_extractf128_ps(v, 1));
        let pair = _mm_add_ps(half, _mm_movehl_ps(half, half));
        _mm_cvtss_f32(_mm_add_ss(pair, _mm_movehdup_ps(pair)))
    }
}

#[inline(always)]
fn steer(a: &Agents, starts: &[u32], i: usize, cell: usize) -> (f32, f32) {
    let (px, py, vx, vy) = (a.x[i], a.y[i], a.vx[i], a.vy[i]);
    unsafe {
        let zero = _mm256_setzero_ps();
        let (sight, space) = (_mm256_set1_ps(SIGHT * SIGHT), _mm256_set1_ps(SPACE * SPACE));
        let (touch, ahead, little) = (_mm256_set1_ps(BODY * BODY), _mm256_set1_ps(AHEAD), _mm256_set1_ps(0.01));
        let steps = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);
        let (x, y, u, v) = (_mm256_set1_ps(px), _mm256_set1_ps(py), _mm256_set1_ps(vx), _mm256_set1_ps(vy));
        let (mut apart_x, mut apart_y, mut along_x, mut along_y) = (zero, zero, zero, zero);
        let (mut seen, mut avoid_x, mut avoid_y) = (zero, zero, zero);
        for row in [cell - STRIDE, cell, cell + STRIDE] {
            let (mut k, end) = (starts[row - 1] as usize, starts[row + 2] as usize);
            while k < end {
                let live = _mm256_castsi256_ps(_mm256_cmpgt_epi32(_mm256_set1_epi32((end - k) as i32), steps));
                let (dx, dy) = (_mm256_sub_ps(load(&a.x, k), x), _mm256_sub_ps(load(&a.y, k), y));
                let (du, dv) = (_mm256_sub_ps(load(&a.vx, k), u), _mm256_sub_ps(load(&a.vy, k), v));
                let d2 = _mm256_add_ps(_mm256_mul_ps(dx, dx), _mm256_mul_ps(dy, dy));
                let near = _mm256_and_ps(live, _mm256_and_ps(_mm256_cmp_ps::<_CMP_LT_OQ>(d2, sight), _mm256_cmp_ps::<_CMP_GT_OQ>(d2, zero)));
                let close = _mm256_and_ps(near, _mm256_cmp_ps::<_CMP_LT_OQ>(d2, space));
                let repel = _mm256_and_ps(close, _mm256_div_ps(_mm256_sub_ps(space, d2), _mm256_add_ps(d2, little)));
                apart_x = _mm256_add_ps(apart_x, _mm256_mul_ps(dx, repel));
                apart_y = _mm256_add_ps(apart_y, _mm256_mul_ps(dy, repel));
                along_x = _mm256_add_ps(along_x, _mm256_and_ps(near, du));
                along_y = _mm256_add_ps(along_y, _mm256_and_ps(near, dv));
                seen = _mm256_add_ps(seen, _mm256_and_ps(near, _mm256_set1_ps(1.0)));
                let closing = _mm256_sub_ps(zero, _mm256_add_ps(_mm256_mul_ps(dx, du), _mm256_mul_ps(dy, dv)));
                let speed2 = _mm256_add_ps(_mm256_mul_ps(du, du), _mm256_mul_ps(dv, dv));
                let when = _mm256_min_ps(_mm256_div_ps(closing, _mm256_add_ps(speed2, little)), ahead);
                let (cx, cy) = (_mm256_add_ps(dx, _mm256_mul_ps(du, when)), _mm256_add_ps(dy, _mm256_mul_ps(dv, when)));
                let c2 = _mm256_add_ps(_mm256_mul_ps(cx, cx), _mm256_mul_ps(cy, cy));
                let hits = _mm256_and_ps(near, _mm256_and_ps(_mm256_cmp_ps::<_CMP_GT_OQ>(closing, zero), _mm256_cmp_ps::<_CMP_LT_OQ>(c2, touch)));
                let urge = _mm256_and_ps(hits, _mm256_sub_ps(ahead, when));
                avoid_x = _mm256_add_ps(avoid_x, _mm256_mul_ps(cx, urge));
                avoid_y = _mm256_add_ps(avoid_y, _mm256_mul_ps(cy, urge));
                k += LANES;
            }
        }
        let (gx, gy) = (a.gx[i] - px, a.gy[i] - py);
        let want = a.pace[i] / (gx * gx + gy * gy + 0.01).sqrt();
        let share = 0.8 / (sum(seen) + 1.0);
        (
            (gx * want - vx) * 2.0 + sum(along_x) * share - sum(apart_x) * 3.0 - sum(avoid_x) * 4.0,
            (gy * want - vy) * 2.0 + sum(along_y) * share - sum(apart_y) * 3.0 - sum(avoid_y) * 4.0,
        )
    }
}

fn steer_all(a: &Agents, starts: &[u32], ax: &mut [f32], ay: &mut [f32]) {
    for row in 1..=SIDE {
        for c in row * STRIDE + 1..=row * STRIDE + SIDE {
            for i in starts[c] as usize..starts[c + 1] as usize {
                (ax[i], ay[i]) = steer(a, starts, i, c);
            }
        }
    }
}

fn within(v: f32, low: f32, up: f32) -> f32 {
    let v = if v > low { v } else { low };
    if v < up { v } else { up }
}

fn advance(a: &mut Agents, ax: &[f32], ay: &[f32], dt: f32) {
    let n = ax.len();
    let (px, py, pvx, pvy) = (&mut a.x[..n], &mut a.y[..n], &mut a.vx[..n], &mut a.vy[..n]);
    let (gx, gy, pace, ay) = (&mut a.gx[..n], &mut a.gy[..n], &a.pace[..n], &ay[..n]);
    for i in 0..n {
        let (vx, vy) = (pvx[i] + ax[i] * dt, pvy[i] + ay[i] * dt);
        let (speed, most) = ((vx * vx + vy * vy).sqrt(), pace[i] * 1.5);
        let scale = if speed > most { most / speed } else { 1.0 };
        let (vx, vy) = (vx * scale, vy * scale);
        let (x, y) = (within(px[i] + vx * dt, 0.0, EDGE), within(py[i] + vy * dt, 0.0, EDGE));
        pvx[i] = vx;
        pvy[i] = vy;
        px[i] = x;
        py[i] = y;
        let (dx, dy) = (gx[i] - x, gy[i] - y);
        let there = dx * dx + dy * dy < 9.0;
        gx[i] = if there { WORLD - gx[i] } else { gx[i] };
        gy[i] = if there { WORLD - gy[i] } else { gy[i] };
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(60, |a| a.parse().unwrap());
    let mut random = Random(88172645463325252);
    let (mut a, mut b) = (Agents::new(), Agents::new());
    let (mut ax, mut ay) = (vec![0.0; COUNT], vec![0.0; COUNT]);
    let mut grid = Grid { starts: vec![0; CELLS + 2], cell_of: vec![0; COUNT] };
    for i in 0..COUNT {
        a.x[i] = random.between(1.0, WORLD - 1.0);
        a.y[i] = random.between(1.0, WORLD - 1.0);
        a.gx[i] = random.between(5.0, WORLD - 5.0);
        a.gy[i] = random.between(5.0, WORLD - 5.0);
        a.pace[i] = random.between(2.0, 5.0);
    }
    let (mut total, mut worst) = (0, 0);
    for frame in 0..frames {
        let start = Instant::now();
        grid.fill(&a, &mut b);
        std::mem::swap(&mut a, &mut b);
        steer_all(&a, &grid.starts, &mut ax, &mut ay);
        advance(&mut a, &ax, &ay, 1.0 / 30.0);
        let spent = start.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let (mut sum, mut moving) = (0u64, 0.0f64);
    for i in 0..COUNT {
        sum = (sum ^ ((a.x[i].to_bits() as u64) << 32 | a.y[i].to_bits() as u64)).wrapping_mul(0x100000001b3);
        sum = (sum ^ ((a.vx[i].to_bits() as u64) << 32 | a.vy[i].to_bits() as u64)).wrapping_mul(0x100000001b3);
        moving += (a.vx[i] * a.vx[i] + a.vy[i] * a.vy[i]) as f64;
    }
    println!("energy {:.3} places {sum:016x}", moving / COUNT as f64);
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", total / (frames.max(2) as u64 - 1));
    }
}
