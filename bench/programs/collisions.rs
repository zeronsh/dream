use std::time::Instant;

const COUNT: usize = 50000;
const COLUMNS: usize = 1280;
const ROWS: usize = 80;
const STRIDE: usize = COLUMNS + 2;
const CELLS: usize = STRIDE * (ROWS + 2);
const MOST_PAIRS: usize = 200000;
const WIDTH: f32 = 12800.0;
const HEIGHT: f32 = 800.0;
const STEP: f32 = 1.0 / 60.0;

#[derive(Clone, Copy, Default)]
struct Bounds {
    left: f32,
    right: f32,
    bottom: f32,
    top: f32,
}

#[derive(Clone, Copy)]
struct Key {
    at: f32,
    id: u32,
}

#[derive(Clone, Copy)]
struct Pair {
    a: u32,
    b: u32,
}

struct Bodies {
    x: Vec<f32>,
    y: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    wide: Vec<f32>,
    high: Vec<f32>,
    round: Vec<bool>,
    bounds: Vec<Bounds>,
}

struct Grid {
    starts: Vec<u32>,
    cell_of: Vec<u32>,
    ids: Vec<u32>,
    bounds: Vec<Bounds>,
}

struct Axis {
    keys: Vec<Key>,
    bounds: Vec<Bounds>,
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

fn move_axis(at: &mut [f32], speed: &mut [f32], half: &[f32], end: f32, dt: f32) {
    for ((at, speed), &half) in at.iter_mut().zip(speed).zip(half) {
        let next = *at + *speed * dt;
        let (low, up) = (half, end - half);
        let (below, above) = (next < low, next > up);
        *at = if below { low } else if above { up } else { next };
        *speed = if below | above { -*speed } else { *speed };
    }
}

impl Bodies {
    fn enclose(&mut self) {
        let n = self.bounds.len();
        let (x, y, wide, high) = (&self.x[..n], &self.y[..n], &self.wide[..n], &self.high[..n]);
        for (i, bounds) in self.bounds.iter_mut().enumerate() {
            *bounds = Bounds { left: x[i] - wide[i], right: x[i] + wide[i], bottom: y[i] - high[i], top: y[i] + high[i] };
        }
    }
    fn circle_meets_box(&self, circle: usize, other: usize) -> bool {
        let dx = (self.x[circle] - self.x[other]).abs() - self.wide[other];
        let dy = (self.y[circle] - self.y[other]).abs() - self.high[other];
        let dx = if dx > 0.0 { dx } else { 0.0 };
        let dy = if dy > 0.0 { dy } else { 0.0 };
        dx * dx + dy * dy <= self.wide[circle] * self.wide[circle]
    }
    fn shapes_meet(&self, a: usize, b: usize) -> bool {
        match (self.round[a], self.round[b]) {
            (true, true) => {
                let (dx, dy, reach) = (self.x[a] - self.x[b], self.y[a] - self.y[b], self.wide[a] + self.wide[b]);
                dx * dx + dy * dy <= reach * reach
            }
            (true, false) => self.circle_meets_box(a, b),
            (false, true) => self.circle_meets_box(b, a),
            (false, false) => true,
        }
    }
    fn add_pair(&self, pairs: &mut Vec<Pair>, a: u32, b: u32) {
        if self.shapes_meet(a as usize, b as usize) {
            pairs.push(if a < b { Pair { a, b } } else { Pair { a: b, b: a } });
        }
    }
}

impl Grid {
    fn fill(&mut self, bodies: &Bodies) {
        self.starts.fill(0);
        for ((cell, &x), &y) in self.cell_of.iter_mut().zip(&bodies.x).zip(&bodies.y) {
            *cell = ((y * 0.1) as i32 + 1) as u32 * STRIDE as u32 + ((x * 0.1) as i32 + 1) as u32;
        }
        for &cell in &self.cell_of {
            self.starts[cell as usize + 2] += 1;
        }
        let mut sum = 0;
        for start in &mut self.starts {
            sum += *start;
            *start = sum;
        }
        for (i, (&cell, &bounds)) in self.cell_of.iter().zip(&bodies.bounds).enumerate() {
            let start = &mut self.starts[cell as usize + 1];
            let to = *start as usize;
            *start += 1;
            self.ids[to] = i as u32;
            self.bounds[to] = bounds;
        }
    }
    fn compare_range(&self, bodies: &Bodies, pairs: &mut Vec<Pair>, a: Bounds, id: u32, from: usize, to: usize) {
        for (b, &other) in self.bounds[from..to].iter().zip(&self.ids[from..to]) {
            if a.left <= b.right && b.left <= a.right && a.bottom <= b.top && b.bottom <= a.top {
                bodies.add_pair(pairs, id, other);
            }
        }
    }
    fn pairs(&self, bodies: &Bodies, pairs: &mut Vec<Pair>) {
        pairs.clear();
        for row in 1..=ROWS {
            for c in row * STRIDE + 1..=row * STRIDE + COLUMNS {
                let (first, end, beside) = (self.starts[c] as usize, self.starts[c + 1] as usize, self.starts[c + 2] as usize);
                let (above, above_end) = (self.starts[c + STRIDE - 1] as usize, self.starts[c + STRIDE + 2] as usize);
                for k in first..end {
                    let (a, id) = (self.bounds[k], self.ids[k]);
                    self.compare_range(bodies, pairs, a, id, k + 1, beside);
                    self.compare_range(bodies, pairs, a, id, above, above_end);
                }
            }
        }
    }
}

impl Axis {
    fn sort(&mut self, bodies: &Bodies) {
        for key in &mut self.keys {
            key.at = bodies.bounds[key.id as usize].left;
        }
        for i in 1..self.keys.len() {
            let key = self.keys[i];
            let mut to = i;
            while to > 0 && self.keys[to - 1].at > key.at {
                self.keys[to] = self.keys[to - 1];
                to -= 1;
            }
            self.keys[to] = key;
        }
    }
    fn pairs(&mut self, bodies: &Bodies, pairs: &mut Vec<Pair>) {
        pairs.clear();
        for (bounds, key) in self.bounds.iter_mut().zip(&self.keys) {
            *bounds = bodies.bounds[key.id as usize];
        }
        for (i, a) in self.bounds.iter().enumerate() {
            let id = self.keys[i].id;
            for (b, key) in self.bounds[i + 1..].iter().zip(&self.keys[i + 1..]) {
                if b.left > a.right {
                    break;
                }
                if a.bottom <= b.top && b.bottom <= a.top {
                    bodies.add_pair(pairs, id, key.id);
                }
            }
        }
    }
}

fn digest(pairs: &[Pair]) -> u64 {
    pairs.iter().fold(0u64, |sum, p| {
        let h = ((p.a as u64) << 32 | p.b as u64).wrapping_mul(0x9e3779b97f4a7c15);
        sum.wrapping_add((h ^ h >> 29).wrapping_mul(0xbf58476d1ce4e5b9))
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(10, |a| a.parse().unwrap());
    let mut random = Random(88172645463325252);
    let empty = || vec![0.0f32; COUNT];
    let mut b = Bodies {
        x: empty(),
        y: empty(),
        vx: empty(),
        vy: empty(),
        wide: empty(),
        high: empty(),
        round: vec![false; COUNT],
        bounds: vec![Bounds::default(); COUNT],
    };
    for i in 0..COUNT {
        b.round[i] = random.draw() >> 63 == 1;
        b.wide[i] = random.between(1.5, 4.9);
        b.high[i] = random.between(1.5, 4.9);
        if b.round[i] {
            b.high[i] = b.wide[i];
        }
        b.x[i] = random.between(5.0, WIDTH - 5.0);
        b.y[i] = random.between(5.0, HEIGHT - 5.0);
        b.vx[i] = random.between(-60.0, 60.0);
        b.vy[i] = random.between(-60.0, 60.0);
    }
    b.enclose();
    let mut axis = Axis {
        keys: b.bounds.iter().enumerate().map(|(i, bounds)| Key { at: bounds.left, id: i as u32 }).collect(),
        bounds: vec![Bounds::default(); COUNT],
    };
    axis.keys.sort_by(|p, q| p.at.total_cmp(&q.at).then(p.id.cmp(&q.id)));
    let mut grid = Grid { starts: vec![0; CELLS + 2], cell_of: vec![0; COUNT], ids: vec![0; COUNT], bounds: vec![Bounds::default(); COUNT] };
    let (mut of_grid, mut of_sweep) = (Vec::with_capacity(MOST_PAIRS), Vec::with_capacity(MOST_PAIRS));
    let (mut found, mut sum, mut total, mut worst) = (0, 0u64, 0, 0);
    for frame in 0..frames {
        let start = Instant::now();
        move_axis(&mut b.x, &mut b.vx, &b.wide, WIDTH, STEP);
        move_axis(&mut b.y, &mut b.vy, &b.high, HEIGHT, STEP);
        b.enclose();
        grid.fill(&b);
        grid.pairs(&b, &mut of_grid);
        axis.sort(&b);
        axis.pairs(&b, &mut of_sweep);
        let (one, other) = (digest(&of_grid), digest(&of_sweep));
        if of_grid.len() != of_sweep.len() || one != other {
            println!("frame {frame}: the grid found {} pairs, the sweep {}", of_grid.len(), of_sweep.len());
            std::process::exit(1);
        }
        found += of_grid.len();
        sum = sum.wrapping_mul(31).wrapping_add(one);
        let spent = start.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let places = b.x.iter().zip(&b.y).fold(0u64, |h, (x, y)| (h ^ ((x.to_bits() as u64) << 32 | y.to_bits() as u64)).wrapping_mul(0x100000001b3));
    println!("{found} pairs {sum:016x} places {places:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", total / (frames.max(2) as u64 - 1));
    }
}
